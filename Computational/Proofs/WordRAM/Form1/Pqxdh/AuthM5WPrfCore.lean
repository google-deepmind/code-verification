/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.StatefulChal  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge

/-!
# Polymorphic 1-Stage Word-RAM Closing Engine for Audit-M5 PRF Arms (`AuthM5WPrfCore`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Packages ALL single-stage Word-RAM closing boilerplate ONCE for all 4 Audit-M5 PRF arms:
- **`M5CkArmPack S`**: polymorphic bundle for `Auth.ckSend` & `Auth.ckRecv` (`pqAuthPrimIface`,
  `ckWire`, `pbPairLay 32 32`, `CkInHonest`, `PrimAnsHonest`, `pqPrimAnsBudget`, `primChalPreds`),
  closing `Res1ForAbstract (2 ^ 38)`, `PrfChainKey` advantage equality, `AuthM5CkSendCert`, and
  `AuthM5CkRecvCert`.
- **`M5MkArmPack S`**: polymorphic bundle for `Auth.mkSend` & `Auth.mkRecv` (`pqPrfMkIface`,
  `mkWire`, `unitLay`, `UnitInHonest`, `MkAnsHonest`, `pqChalAnsBudget`, `mkChalPreds`),
  closing `Res1ForAbstract (2 ^ 38)`, `PrfMsgKeys` advantage equality, `AuthM5MkSendCert`, and
  `AuthM5MkRecvCert`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMCfg RAMKindBudget
  RAMMacros RAMSnapshot ShortAnsAt TargetWireBridge TransducerWireSpec WireCodec nativeWire
  ramRunPhase restrictAnsAt specAnsAt stepFuel wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env PB Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  PrfChainKey PrfMsgKeys Primitives QueryBudget Setup authSpec isPrimQuery isPrimQuery₀
  prfMsgKeysSpec primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQT authRT pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight authQueryKind
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckAdvOf ckWire mkAdvOf mkWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primElim0 primElimL)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG compQFit
  compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (m5PrfKs)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (au_ck_wireRedR_queryCaps
  ckInHonest_encode_le_authNIO primAnsHonest_shortAnsAt wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (HonestPrimAns
  guardedQueriesWithin_of_compQFit_le supportWhere_sub_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0 ParamAuthSide
  UnboundedAuthSide.toParam)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore (AuCkShortDom auCkAns
  auCk_compXB_exactX authGame_kind_Zero_or_One authQLay_ndesSlopeTD_le boolLay_ndesSlopeTD_le
  compQFit_mono_ans_dom gsupp_mono_ans inOK_pqCanonHB_of_len_le pbPairLay_ndesSlopeTD_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0 (auCk_boolSer_tS_le
  auCk_cAOut_len_le auCk_stepFuel_off_arith auCk_stepFuel_on_arith auCk_tB_off_sum_le
  auCk_tB_on_sum_le auCk_tSF_max_le compQFit_true compilePhase_natHandlePC_indep_t
  phaseOKG_mono_rel stepFuel_pqCanonKindList_one stepFuel_pqCanonKindList_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_ck_adv_eq authM5_mk_adv_eq
  kernel_eq_phasesR_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5CkRecvCert AuthM5CkSendCert
  AuthM5MkRecvCert AuthM5MkSendCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuMkShortDom
  auMk_shortAnsAt_to_nativeAnsAG auShortPTag_budget_le_authAnsCap
  evalRAMPhase_honest_of_phaseOKG_short_wireIso guardedQueriesWithin_of_queries_zero
  isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short mkAnsHonest_shortAnsAt
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out
  unitInHonest_mk_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns auMkAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase (HonestMkAns
  supportWhere_mkHonest_sub_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange
  canonAuthPrimR canonPrfMkR pqAuthPrimWireSecW pqPrfMkWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim1Aux pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries
  shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 totalQueries_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (CanonArm1PhaseOK pqCanonQFix pqCanonQKind
  pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canon1_hp_le_hm
  canonSpace_lt_two_pow_w_of_ramWidthOK natFin_phaseOKG_and_touched_at
  natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon1Hp
  pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_of_shortAnsAt
  auPrfMkCapG nativeAnsAG pqECNatAuthPrimG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  CkInHonest MkAnsHonest PrimAnsHonest RAMHandleChainHaltsByKind RAMHandleChainHonestResp
  RAMHandleLoopHonestResp Res1ForAbstract SpqrOutBoundedLinear UnboundedAuthSide UnitInHonest
  authNIO isGameKind isQueryBoundP_mono_pred liftChalPred mkChalPreds pqChalAnsBudget
  pqPrimAnsBudget primChalPreds)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK pqAuthPrimAnsBridge
  pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authRSer_tS_le layW_authQ layW_bool
  layW_pbPair layW_unit natFinishPC natHandlePC natInitPC natRC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  boolLay boolSer bool_layEnc pbPairLay pbPair_layEnc pbPair_layOK unitLay unitSer unit_layEnc
  valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## §1. Shared Generic Helpers (`rem_step_counts`, `ShortAnsAt → Ans`, `hp2Kind`, `stepFuel`) -/

theorem pos64 {w : ℕ} (h : 64 ≤ w) : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) h
theorem ge6_of_ge64 {w : ℕ} (h : 64 ≤ w) : 6 ≤ w := Nat.le_trans (by decide) h

theorem advGameBounded_to_kindBounds {S : Setup} {b : QueryBudget} {q_cap : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) q_cap oa) :
    OracleComp.IsQueryBoundP oa (fun q => q.isRight = true) b.q_total ∧
    OracleComp.IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) ∧
    OracleComp.IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1) ∧
    Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ q_cap) oa := by
  refine ⟨hAdv.1, ?_, ?_, hAdv.2.2⟩
  · exact isQueryBoundP_mono_pred oa
      (fun q hq => by rcases q with _ | t <;> [cases hq; exact hq]) (hAdv.2.1 0)
  · refine isQueryBoundP_mono_pred oa (fun q hq => ?_) (hAdv.2.1 1)
    rcases q with _ | t
    · cases hq
    · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
      simp [isGameKind, ((authGame_kind_Zero_or_One S t).2.mp hq).1]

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
    rem' 0 ≤ authKindCounts b 0 ∧ rem' 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem' 0) + (authKindCounts b 1 - rem' 1) + k ≤ b.q_total ∧
    authKindCounts b 0 - rem' 0 = c0 + (if (authGame S).kind t = 0 then 1 else 0) ∧
    authKindCounts b 1 - rem' 1 = c1 + (if (authGame S).kind t = 0 then 0 else 1) := by
  fin_cases kk
  · simp only [Fin.zero_eta] at hkind hrem ⊢
    have hu0 := Function.update_self (0 : Fin 2) (rem 0 - 1) rem
    have hu1 := Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) (rem 0 - 1) rem
    rw [hu0, hu1]; have h0 : (authGame S).kind t = 0 := hkind; simp only [h0, ↓reduceIte]
    exact ⟨by omega, fun _ => by omega, fun h => absurd rfl h, by omega, hr1, by omega,
      by omega, by omega⟩
  · simp only [Fin.mk_one] at hkind hrem ⊢
    have hu1 := Function.update_self (1 : Fin 2) (rem 1 - 1) rem
    have hu0 := Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) (rem 1 - 1) rem
    rw [hu0, hu1]; have hne : (authGame S).kind t ≠ 0 := by
      have : (authGame S).kind t = 1 := hkind; omega
    simp only [hne, ↓reduceIte]
    exact ⟨by omega, False.elim, fun _ => by omega, hr0, by omega, by omega, by omega, by omega⟩

theorem ckInHonest_encode_and_len {S : Setup} {n : ℕ} {a0 c0 : Bytes}
    (hHon : CkInHonest (a0, c0)) :
    ((ckWire (authGame S)).cIn.encode (a0, c0)).length ≤ authNIO n ∧
      (a0.length ≤ 2 ^ 20 ∧ c0.length ≤ 2 ^ 20) := by
  have henc : (ckWire (authGame S)).cIn.encode (a0, c0) =
      BitCodec.encode a0 ++ BitCodec.encode c0 := rfl
  have h1 := bytes_encode_length a0
  have h2 := bytes_encode_length c0
  have ha0 : a0.length ≤ 32 := hHon.1
  have hc0 : c0.length ≤ 32 := hHon.2
  refine ⟨?_, by omega, by omega⟩
  rw [henc, List.length_append]; unfold authNIO; omega

set_option linter.style.haveILetI false in
theorem m5Ck_shortAnsAt_to_auCkAns (w : ℕ) (hw : 0 < w) :
    letI : BitCodec (wireSpec (kiPrJ w hw)).Domain := (kiPrWS w hw).domCodec
    letI : BitCodec (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote) := (kiPrWS w hw).domCodec
    letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw)).Domain, (wireSpec (kiPrJ w hw)).Range q) :=
      (kiPrWS w hw).pairCodec
    letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote),
        (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
    ∀ g x y, AuCkShortDom g x →
      ShortAnsAt (wireSpec (kiPrJ w hw)) (pqPrimAnsBudget ∘ (kiPrWS w hw).wireIso.toQ) ⟨g, x⟩ y →
      auCkAns w hw g x y :=
  letI : BitCodec (wireSpec (kiPrJ w hw)).Domain := (kiPrWS w hw).domCodec
  letI : BitCodec (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote) := (kiPrWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw)).Domain, (wireSpec (kiPrJ w hw)).Range q) :=
    (kiPrWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote),
      (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
  fun g x y hDom hShort =>
    auPTagCapG_of_shortAnsAt g x y hShort (auShortPTag_budget_le_authAnsCap g x hDom)

theorem m5Prf_tB_on_le_delta0 (b : QueryBudget) (n tB : ℕ) (sp : ArmSplitNums)
    (hb : tB ≤ 10725 * sp.cOn + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 0 := by
  dsimp only [pqCanonDelta]; omega

theorem m5Prf_tB_off_le_delta1 (b : QueryBudget) (n tB : ℕ) (sp : ArmSplitNums)
    (hb : tB ≤ 10835 * sp.cOff + 30 * (n + 1) + 400000000) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 1 := by
  dsimp only [pqCanonDelta]; omega

theorem m5Prf_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 cInit cFin : ℕ}
    (hs : UnboundedAuthSide S b w n) (sp : ArmSplitNums)
    (hFix : 35 * (cInit + cFin) ≤ 10850 * sp.cFix + 200000000)
    (hSplit : sp.cFix + authKindCounts b 0 * sp.cOn + authKindCounts b 1 * sp.cOff ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let nIO := authNIO n
    let mOn := authKindCounts b 0
    let xFin := 1000000000 + 500000000 * (mOn * (mOn + 1))
    hp2Kind (pqCanonHB w nIO)
      ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000))
      (pqCanonDelta 10850 mOn n 280 100 6800050000 sp 0)
      (pqCanonDelta 10850 mOn n 280 100 6800050000 sp 1) c0 c1 +
      ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin)) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n := by
  have hw0 : 0 < w := pos64 hs.1.1
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have h : pqCanon1Hp w (authNIO n) cInit cFin
      (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)))
      10850 (authKindCounts b 0) n 280 100 6800050000 sp c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n :=
    canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl
      hc0 hc1 (by decide) (by decide) (by decide) (by omega) sp hFix hSplit
  dsimp only [pqCanon1Hp, hp2Kind] at h ⊢
  omega

theorem m5Prf_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (n hCost : ℕ)
    (sp : ArmSplitNums) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let m0 := authKindCounts b 0
    let tStep := ((70 * (n + 1) + 30000) + 5) +
      (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * hCost + (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
      (10725 * sp.cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
    (tD + 5) + tB + (7 + (2 + 2 * 480005010)) + 1 ≤
      stepFuel w tStep (m5PrfKs b n sp) (authGame S) t := by
  dsimp only [m5PrfKs]
  rw [stepFuel_pqCanonKindList_zero w _ 10850 (authKindCounts b 0) n 280 100 6800050000 sp
    (authGame S) t hk0]
  exact auCk_stepFuel_on_arith hCost b.q_total sp.cOn (authKindCounts b 0) n _

theorem m5Prf_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (n hCost : ℕ)
    (sp : ArmSplitNums) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let tStep := ((70 * (n + 1) + 30000) + 5) +
      (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10835 * sp.cOff + 30 * (n + 1) + 400000000)
    (tD + 5) + tB + (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w tStep (m5PrfKs b n sp) (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp hk1).1
  dsimp only [m5PrfKs]
  rw [stepFuel_pqCanonKindList_one w _ 10850 (authKindCounts b 0) n 280 100 6800050000 sp
    (authGame S) t hk1_eq]
  exact auCk_stepFuel_off_arith hCost b.q_total sp.cOff n _

theorem canonDom1_of_eq_reSampR {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {T : OracleSpec.{0, 0} ιT} {I J : _root_.ReductionDsl.Iface pqAtomicSig T}
    (f : SampFn I) (hJ : J = reSampI I f)
    (Ans' : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (R : CostedReduction pqAtomicOps J G Cd rIn .unit .bool out)
    (hR : HEq R (reSampR f Rd))
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (AnsJ : AnsPred J) (hAJ : HEq AnsJ (Ans' : AnsPred (reSampI I f)))
    (QJ : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (hQJ : HEq QJ (Q_dom : ∀ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote → Prop))
    (hgw : GuardedQueriesWithin J AnsJ QJ (fun _ => 0) 0 (wireRedR R (fun _ => oa) x)) :
    CanonDom1 f Ans' Q_dom Rd oa x := by
  subst hJ; cases hR; cases hAJ; cases hQJ; exact ⟨hgw⟩

/-! ## §1b. Shared Polymorphic 1-Stage Phase, Kernel, & Chain Engine (`M5PrfCoreInst`) -/

@[expose] def m5PrfDeltaInit (n initCost : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * initCost + 1000000000)

@[expose] def m5PrfDelta0 (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 0

@[expose] def m5PrfDelta1 (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 1

structure M5PrfCoreInst {ιW ιT : Type} (W : OracleSpec.{0, 0} ιW) {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (I : _root_.ReductionDsl.Iface pqAtomicSig T)
    [BitCodec (wireSpec I).Domain]
    [BitCodec (Σ q : (wireSpec I).Domain, (wireSpec I).Range q)]
    (S : Setup) (b : QueryBudget) (w n : ℕ) (hs : UnboundedAuthSide S b w n)
    (rIn : Ty pqAtomicSig) where
  e : Computational.Proofs.WordRAM.Session.WireTransport.WireIso (wireSpec I) W
  cIn : WireCodec rIn.denote
  bridge : TargetWireBridge W T
  ansBud : W.Domain → ℕ
  InHon : rIn.denote → Prop
  AnsHon : (q : W.Domain) → W.Range q → Prop
  Ans : AnsPred I
  ShortDom : ∀ g : I.Tag, (I.dom g).denote → Prop
  EC : ExtCodeC pqAtomicOps I
  R : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool
  rc : RedCode
  sp : ArmSplitNums
  xFin : ℕ
  tSOn : ℕ
  respOnMax : ℕ
  tBOn : ℕ
  tBOff : ℕ
  LX : Lay rIn
  hLX : LayW w LX
  hnX : NoListLay LX = true
  Reach : ℕ → ℕ → R.σ.denote → Prop
  HonSt : R.σ.denote → Prop
  hRC : rc = _root_.Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC
    (pos64 hs.1.1) (pqAuthEMF w) EC R
    (wordsFor w (authNIO n) + 2) (wordsFor w (authNIO n) + 2 + 3 + 2000000)
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
    (70 * (authNIO n + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (authNIO n + 1) + 30000) (100 * (authNIO n + 1) + 40000000)
    LX hLX (unitSer w []) authQLay (layW_authQ hs.1.1) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3
  hGen : RedGenOK1HT (I := I) 35 w RAMMacros.none sEnc Ans (pqAuthEMF w) EC R
  hXBI : CompXB Ans (pqAuthEMF w) EC R.init (exactX Ans (pqAuthEMF w) EC R.init)
  hXBS : CompXB Ans (pqAuthEMF w) EC R.handle (exactX Ans (pqAuthEMF w) EC R.handle)
  hXBF : CompXB Ans (pqAuthEMF w) EC R.finish (exactX Ans (pqAuthEMF w) EC R.finish)
  hReq : compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000
  hHpFin : ∀ c0 c1, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    hp2Kind (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n R.init.cost)
      (m5PrfDelta0 b n sp) (m5PrfDelta1 b n sp) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) + (35 * R.finish.cost + xFin)) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n
  htSOn_max : tSOn ≤ pqCanonTSMax (authNIO n)
  hSerOn : ∀ t r, (authGame S).kind t = 0 → NoDhSecretsAuth r →
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ respOnMax →
    5 + (authRSer w []).time r + 5 ≤ tSOn
  hTBOn_delta : (70 * (n + 1) + 30000) + tBOn ≤ m5PrfDelta0 b n sp
  hTBOff_delta : (70 * (n + 1) + 30000) + tBOff ≤ m5PrfDelta1 b n sp
  hFuelOn : ∀ t, (authGame S).kind t = 0 →
    ((70 * (n + 1) + 30000) + 5) + tBOn + (7 + (2 + 2 * tSOn)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (m5PrfKs b n sp) (authGame S) t
  hFuelOff : ∀ t, (authGame S).kind t ≠ 0 →
    ((70 * (n + 1) + 30000) + 5) + tBOff + (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (m5PrfKs b n sp) (authGame S) t
  hInitIn : ∀ x, (cIn.encode x).length ≤ authNIO n →
    InOK w (pqCanonHB w (authNIO n)) (cIn.encode x) ∧
    cIn.encode x = layEnc sEnc LX x ∧ LayOK sEnc LX x ∧ ValFitsW w sEnc rIn x ∧
    ndesSlopeTD LX w (cIn.encode x).length ≤ 70 * (authNIO n + 1) + 30000 ∧
    exactX Ans (pqAuthEMF w) EC R.init (.cons x .nil) ≤ 1000000000 ∧
    compFitsW w sEnc Ans R.init (.cons x .nil)
  hStepFits : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    compFitsW w sEnc Ans R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))
  hStepOut : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    ∀ v ∈ gsupp I Ans (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1 ∧
      Reach (c0 + if (authGame S).kind t = 0 then 1 else 0)
            (c1 + if (authGame S).kind t = 0 then 0 else 1) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        (if (authGame S).kind t = 0 then respOnMax else 3000)
  hStepTB : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    35 * costAtS R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) +
      exactX Ans (pqAuthEMF w) EC R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then tBOn else tBOff
  hFinFits : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    compFitsW w sEnc Ans R.finish (.cons s (.cons bv .nil))
  hFinEx : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    exactX Ans (pqAuthEMF w) EC R.finish (.cons s (.cons bv .nil)) ≤ xFin
  hShortToAns : ∀ g x y, ShortDom g x → ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y →
    Ans g x y
  hAnsHonShort : ∀ q a, AnsHon q a → ShortAnsAt W ansBud q a
  hInHonLen : ∀ x, InHon x → (cIn.encode x).length ≤ authNIO n
  hInitQ0 : R.init.queries (fun _ => 1) (fun _ => 0) = 0
  hFinQ : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      ShortDom (fun _ => 1) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval R.finish (.cons s (.cons bv .nil)))
  hStepQ0 : ∀ c0 c1 s (t : AuthQuery S),
    c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      ShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
      (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  hStepQ1 : ∀ s (t : AuthQuery S), (authGame S).kind t = 1 →
    GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      ShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
      (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  hInitReach : ∀ x, (cIn.encode x).length ≤ authNIO n →
    ∀ v ∈ gsupp I Ans (wireEval R.init (.cons x .nil)), Reach 0 0 v.2
  hInitHon : ∀ x, InHon x →
    ∀ v ∈ supportWhere (fun q y => ∃ a, AnsHon (e.toQ q) a ∧ e.ansBack q a = y)
      (wireEval R.init (.cons x .nil)), HonSt v.2
  hStepHon : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s → HonSt s →
    ∀ v ∈ supportWhere (fun q y => ∃ a, AnsHon (e.toQ q) a ∧ e.ansBack q a = y)
      (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonSt v.2

namespace M5PrfCoreInst

variable {ιW ιT : Type} {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  [BitCodec (wireSpec I).Domain]
  [BitCodec (Σ q : (wireSpec I).Domain, (wireSpec I).Range q)]
  {S : Setup} {b : QueryBudget} {w n : ℕ} {hs : UnboundedAuthSide S b w n}
  {rIn : Ty pqAtomicSig}

abbrev wire (C : M5PrfCoreInst W I S b w n hs rIn) :
    TransducerWireSpec (authSpec S) W T rIn.denote Unit Bool Bool :=
  { cIn := C.cIn, cAIn := nativeWire (), cAOut := nativeWire false, cOut := nativeWire false,
    game := authGame S, bridge := C.bridge }

abbrev R0 (C : M5PrfCoreInst W I S b w n hs rIn) : OracleRAMTransducer :=
  compileRedB 35 w (pqAuthEMF w) C.EC C.R C.rc

private theorem init_core (C : M5PrfCoreInst W I S b w n hs rIn)
    (x : rIn.denote) (hx : (C.cIn.encode x).length ≤ authNIO n) :
    let nIO := authNIO n
    PhaseOKG w RAMMacros.none sEnc C.Ans C.R0.initP C.R0.tInit
      (RAMSnapshot.empty numRegs) (C.cIn.encode x) C.R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × C.R.σ.denote) =>
        (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
            (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) 0 0
            (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none C.R0.initP C.R0.tInit
          (RAMSnapshot.empty numRegs) (C.cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  have hw0 : 0 < w := pos64 hs.1.1
  let nIO := authNIO n
  let E := pqAuthEMF w
  obtain ⟨hinI, hxEnc, hxOK, hxFit, htDI, hExI, hFitsI⟩ := C.hInitIn x hx
  have hgI := C.hGen.init C.hXBI
  have hLayI : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.init) :=
    pqCanonLayoutOK C.hReq.1
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hs.2.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + m5PrfDeltaInit n C.R.init.cost ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n := by
    have h0 := C.hHpFin 0 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [hp2Kind_zero] at h0; exact Nat.le_of_add_right_le h0
  have hBoth := natInit_phaseOKG_and_touched_at (I := I)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc C.Ans E C.EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.init)
    (pqCanonHB w nIO + m5PrfDeltaInit n C.R.init.cost)
    (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) 1000000000
    (35 * C.R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 C.rc.init C.R.init)
    hB C.LX C.hLX C.hnX (unitSer w []) (unitSer_t w []) C.R.init hgI le_rfl
    (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut
    hWI hLayI le_rfl hHm0 (C.cIn.encode x) hinI hxEnc hxOK hxFit htDI (unitSer_tS_le w)
    (fun _ => rfl) (Nat.add_le_add_left hExI (35 * C.R.init.cost))
    (by rw [C.hRC]; exact le_rfl) hFitsI
  rw [C.hRC] at hBoth
  dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at hBoth
  refine ⟨?_, ?_⟩
  · dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer]
    rw [C.hRC]; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC]
    exact phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩
  · intro out c_end ho
    dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at ho
    exact hBoth.2 ho

private theorem step_core (C : M5PrfCoreInst W I S b w n hs rIn)
    {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : C.R.σ.denote)
    (t : AuthQuery S) (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ n)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1
      (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) C.R.σ snap s)
    (hR : C.Reach c0 c1 s) :
    let nIO := authNIO n
    let fuel := stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc C.Ans
      (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
      fuel snap ((authGame S).encQ t) C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × C.R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
            (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1'
            (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
          (ramRunPhase (spec := wireSpec I) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
          fuel snap ((authGame S).encQ t)) →
      out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := pos64 hw64
  let nIO := authNIO n
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0
    · exact Nat.succ_le_of_lt (hk0 h0)
    · exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0
    · exact hc1
    · exact Nat.succ_le_of_lt (hk1 h0)
  have hinS := inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (le_trans hlen (authNIO_ge_n n))
  have htDS := authQLay_ndesSlopeTD_le hw192 t hlen
  have hqFit : ValFitsW w sEnc authQT ((authCodec S).qenc t) :=
    authQ_valFitsW_of_fits hs.2.2.2.1 hw64 t hinS.1
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then C.tSOn else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then C.respOnMax else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    dsimp only [tS]; split_ifs
    · exact C.htSOn_max
    · unfold pqCanonTSMax; omega
  have hWS := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hs.2.2.2.2
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hnoDh, hrlen⟩; dsimp only [tS]
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen; exact C.hSerOn t r h0 hnoDh hrlen
    · simp only [h0, ↓reduceIte] at hrlen; have := authRSer_tS_le w t hnoDh hrlen; omega
  let E := pqAuthEMF w
  let ρ : Env [C.R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' : hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1' ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n :=
    Nat.le_of_add_right_le (C.hHpFin c0' c1' hc0' hc1')
  have hgS := C.hGen.handleAt C.hXBS
  have hLayS : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.handle) :=
    pqCanonLayoutOK C.hReq.2.1
  let tB := if (authGame S).kind t = 0 then C.tBOn else C.tBOff
  have hPG : ∀ v ∈ gsupp I C.Ans (wireEval C.R.handle ρ), Pser v.1 := fun v hv => by
    obtain ⟨hnoDh, -, hrlen⟩ := C.hStepOut c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR v hv
    exact ⟨hnoDh, hrlen⟩
  have htB_ok : 35 * costAtS C.R.handle ρ + exactX C.Ans E C.EC C.R.handle ρ ≤ tB :=
    C.hStepTB c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1' := by
    dsimp only [c0', c1', tB, tD]; by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left C.hTBOn_delta _
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left C.hTBOff_delta _
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t := by
    dsimp only [natHandlePC, tD, tB, tS]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; exact C.hFuelOn t h0
    · simp only [h0, ↓reduceIte]; exact C.hFuelOff t h0
  have hCodeEq : compilePhase w E C.EC C.rc.step C.R.handle =
      compilePhase w E C.EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) C.R.handle := by
    rw [C.hRC]
    exact compilePhase_natHandlePC_indep_t hw0 E C.EC (pqCanonFB w nIO) (compReq E C.EC C.R.handle) _
      (compLen E C.EC C.R.handle) _ _ tD tS authQLay (layW_authQ hw64) (authRSer w []) 3 C.R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := fun r ⟨hnoDh, _⟩ => by
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n + tS ≤ B_any :=
    le_trans hBS (Nat.le_max_left _ _)
  let pc := natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
    tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
  have mkStep : ∀ {B_t : ℕ}, pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n + tS ≤ B_t →
      (∀ a ∈ snap.touched, a < B_t) → ∀ {β : Type} (rd : authRT.denote → β) (dec : List Bool → β),
      (∀ r, Pser r → dec ((authRSer w []).bits r) = rd r) →
      PhaseOKG w RAMMacros.none sEnc C.Ans (compilePhase w E C.EC pc C.R.handle)
        (stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t)
        snap ((authGame S).encQ t) C.R.handle ρ id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : authRT.denote × C.R.σ.denote) =>
          dec p.1 = rd v.1 ∧
            NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
              (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1'
              (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.R.σ p.2 v.2) ∧
      (∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
          (ramRunPhase (spec := wireSpec I) w RAMMacros.none (compilePhase w E C.EC pc C.R.handle)
            (stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t)
            snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < B_t) := fun {B_t} hB_t hsnap_t {_} rd dec hOut_t =>
    natStep_phaseOKG_and_touched_at (I := I) (B := B_t)
      hw0 RAMMacros.none sEnc C.Ans E C.EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (compReq E C.EC C.R.handle)
      (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1)
      (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1')
      (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t)
      hB_t authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      C.R.handle hgS le_rfl rd dec Pser hPG
      hWS hLayS hΔ_ok hHm' htS_ok hOut_t snap hsnap_t hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok (C.hStepFits c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR)
  refine ⟨by rw [hCodeEq]; exact (mkStep hBS_any hsnap_any ((authCodec S).rdec t)
      ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch out c_end ho => by
      rw [hCodeEq] at ho
      exact (mkStep hBS hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho,
    fun {out c_end} ho => by
      rw [hCodeEq] at ho
      obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
        phaseOKG_q_where_halts_queries w RAMMacros.none sEnc C.Ans (fun _ _ => True) _ _
          snap ((authGame S).encQ t) C.R.handle ρ id _
          (mkStep hBS_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
          (compQFit_true _ _ _) (wireAnsPred C.Ans) (fun _ _ _ _ hy => hy) (some (out, c_end)) ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
      rw [hout_eq, authRSer_bits w [] t (C.hStepOut c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR v hvg).1,
        authGame_decR_encode]⟩

private theorem fin_core (C : M5PrfCoreInst W I S b w n hs rIn)
    {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : C.R.σ.denote) (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 ≤ b.q_total)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1
      (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) C.R.σ snap s)
    (hR : C.Reach c0 c1 s) :
    let nIO := authNIO n
    PhaseOKG w RAMMacros.none sEnc C.Ans C.R0.finishP C.R0.tFin snap
      (C.wire.cAOut.encode bv) C.R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        (C.wire.withBridge (wireBridgeT I)).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
          (ramRunPhase (spec := wireSpec I) w RAMMacros.none C.R0.finishP C.R0.tFin snap
            (C.wire.cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none C.R0.finishP C.R0.tFin snap
          (C.wire.cAOut.encode bv)) →
      ∃ o' tail, C.wire.cOut.decode out = some (o', tail)) := by
  have hw0 : 0 < w := pos64 hs.1.1
  let nIO := authNIO n
  have htSF_max := auCk_tSF_max_le nIO
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hs.2.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hinF := inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (auCk_cAOut_len_le (S := S) hs.2.1 bv)
  have htDF := boolLay_ndesSlopeTD_le (nIO := nIO) hs.1.2 bv
  have htSF := auCk_boolSer_tS_le w nIO
  let E := pqAuthEMF w
  have hgF := C.hGen.finish C.hXBF
  have hLayF : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.finish) :=
    pqCanonLayoutOK C.hReq.2.2
  have hΔF := C.hHpFin c0 c1 hc0 hc1
  have htBF := Nat.add_le_add_left (C.hFinEx c0 c1 s bv hc0 hc1 hsum hR) (35 * C.R.finish.cost)
  have hFitsF := C.hFinFits c0 c1 s bv hc0 hc1 hsum hR
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.finish) C.xFin
    (compLen E C.EC C.R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (boolSer w []) 3
  have hlBF : (compileComp w E C.EC C.R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E C.EC C.R.finish := hgF.toGenOKCF.1 _ _ _
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := C.Ans) (cm := C.R.finish)
    (natDesSerOK_finishVR_at (I := I) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.finish)
      (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1)
      (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.xFin (compLen E C.EC C.R.finish)
      (35 * C.R.finish.cost + C.xFin) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
      boolLay (layW_bool w) rfl (boolSer w [])
      (compileComp w E C.EC C.R.finish pc.offs pc.dst pc.pre.length) hlBF
      (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
      (fun v => v ∈ gsupp I C.Ans (wireEval C.R.finish (.cons s (.cons bv .nil))))
      (fun _ _ => trivial) hWF hLayF hΔF (fun o _ => htSF o) (fun _ _ => rfl) snap s hInv
      (C.wire.cAOut.encode bv) hinF (bool_layEnc bv).symm (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF (fuel := phaseFuel 35 pc C.R.finish) hgF.toGenOKCF pc le_rfl
    snap (C.wire.cAOut.encode bv) (.cons s (.cons bv .nil)) htBF le_rfl id
    (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = (boolSer w []).bits o)
    hdsBits hFitsF
  have hFinTouched := natFin_phaseOKG_and_touched_at (I := I)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc C.Ans E C.EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.finish)
    (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1)
    (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.xFin (35 * C.R.finish.cost + C.xFin)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    (phaseFuel 35 pc C.R.finish)
    hBF boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) C.R.finish hgF le_rfl
    (C.wire.withBridge (wireBridgeT I)).cOut.decodeOut
    (fun _ => True) (b := bv) (s := s) (fun _ _ => trivial) hWF hLayF hΔF (fun o _ => htSF o)
    (fun o _ => by cases o <;> rfl) snap
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer]
    rw [C.hRC]; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC]
    exact phaseOKG_mono_rel hPhaseBits fun p o heq => by rw [heq]; cases o <;> rfl
  · intro hsnap_tch out c_end ho
    dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at ho
    exact (hFinTouched hsnap_tch hInv (C.wire.cAOut.encode bv) hinF
      (bool_layEnc bv).symm (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho
  · intro out c_end ho
    dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at ho
    obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc C.Ans (fun _ _ => True) _ _
        snap (C.wire.cAOut.encode bv) C.R.finish (.cons s (.cons bv .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred C.Ans) (fun _ _ _ _ hy => hy)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨o, [], by dsimp only [id] at hout; rw [hout]; cases o <;> rfl⟩

theorem kernel_eq (C : M5PrfCoreInst W I S b w n hs rIn)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (x : rIn.denote) (hx : (C.cIn.encode x).length ≤ authNIO n) :
    let ws := C.wire.withBridge (wireBridgeT I)
    let R_red := withKindFuels C.R0 (m5PrfKs b n C.sp)
    simulateQ (implA I C.Ans) (R_red.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total) =
      simulateQ (implA I C.Ans) (wireRedR C.R (fun _ => oa) x) := by
  let ws := C.wire.withBridge (wireBridgeT I)
  have hK := kernel_eq_phasesR_reach2 C.R w RAMMacros.none sEnc C.Ans
    (fun t => ((authGame S).encQ t).length ≤ n)
    (compilePhase w (pqAuthEMF w) C.EC C.rc.init C.R.init)
    (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
    (compilePhase w (pqAuthEMF w) C.EC C.rc.fin C.R.finish)
    (phaseFuel 35 C.rc.init C.R.init) (phaseFuel 35 C.rc.step C.R.handle)
    (phaseFuel 35 C.rc.fin C.R.finish) (m5PrfKs b n C.sp) ws
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1
      (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) C.R.σ snap s)
    C.Reach x b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => C.hInitReach x hx v hv)
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv =>
      (C.hStepOut c0 c1 s t hc0 hc1 hklt hk0 hk1 ht hR v hv).2.1)
    (C.init_core x hx).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv hR =>
      (C.step_core snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR).1)
    (fun c0 c1 snap s bv hc0 hc1 hsum hInv hR => (C.fin_core snap s bv hc0 hc1 hsum hInv hR).1)
    (fun _ => oa) (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (implA I C.Ans) (answersIn_implA C.Ans)
  exact hK

theorem chain_halts_and_honestResp (C : M5PrfCoreInst W I S b w n hs rIn) :
    let q_off := b.q_ro + b.q_roRoot
    let nIO := authNIO n
    let R_red := withKindFuels C.R0 (m5PrfKs b n C.sp)
    RAMHandleChainHaltsByKind C.wire R_red w RAMMacros.none 2 b.q_total (authKindCounts b)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off)
      n nIO (canonSpace S b q_off nIO) C.ansBud ∧
    RAMHandleChainHonestResp C.wire R_red w RAMMacros.none 2 b.q_total (authKindCounts b)
      n C.InHon C.AnsHon := by
  let q_off := b.q_ro + b.q_roRoot; let nIO := authNIO n
  let Sp := canonSpace S b q_off nIO
  let R_red := withKindFuels C.R0 (m5PrfKs b n C.sp)
  let AnsS : AnsPred I := fun g x y =>
    ShortAnsAt (wireSpec I) (C.ansBud ∘ C.e.toQ) ⟨g, x⟩ y ∧ C.Ans g x y
  let Inv := fun (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : C.R.σ.denote) =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp)
      (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
      (pqCanonHm S b q_off nIO n) C.R.σ snap s
  let Rch := fun (k : ℕ) (rem : Fin 2 → ℕ) (s : C.R.σ.denote) =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    C.Reach (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) s
  have hGQ_step : ∀ k rem s (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
      Rch (k + 1) rem s →
      GuardedQueriesWithin I AnsS C.ShortDom (fun _ => 1)
        (pqCanonQKind S b q_off kk) (wireEval C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
    intro k rem s t kk hk hrem hlen ⟨hr0, hr1, hsum, hR2⟩
    fin_cases kk
    · obtain ⟨hlt, hk0, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
      exact C.hStepQ0 _ _ s t (hk0 hk) (Nat.sub_le _ _) hlt hk hlen hR2
    · exact C.hStepQ1 s t hk
  refine ⟨?_, ?_⟩
  · exact handleChainHaltsByKind_of_inv C.wire R_red w RAMMacros.none 2
      b.q_total (authKindCounts b) (pqCanonQFix S b q_off) (pqCanonQKind S b q_off)
      (pqCanonQFix S b q_off) n nIO Sp C.ansBud
      (fun k rem snap => (∀ a ∈ snap.touched, a < Sp) ∧ armGood Inv Rch k rem snap)
      (fun x hx => by
        have hC := C.init_core x hx
        refine ramPhaseHaltsAt_of_phaseOKG_short_wireIso C.e w RAMMacros.none
          sEnc C.Ans C.ShortDom _ _ (pqCanonQFix S b q_off) Sp C.ansBud _ _
          C.R.init (.cons x .nil) id _ _
          (phaseOKG_mono_rel (Rel₂ := fun p z =>
              (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut p.1 = z.1 ∧
                Inv b.q_total (authKindCounts b) p.2 z.2)
            hC.1 fun _ _ ⟨hd, hinv⟩ =>
              ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩)
          C.hShortToAns
          (guardedQueriesWithin_of_queries_zero AnsS C.ShortDom (pqCanonQFix S b q_off) _ _ C.hInitQ0)
          (fun ho => hC.2 ho)
          (fun out _ v ht _ hvg hrel =>
            ⟨ht, ⟨(), out, rfl⟩, ht, v.2, hrel.2, le_rfl, le_rfl, by simp,
              by simpa only [Nat.sub_self] using C.hInitReach x hx v hvg⟩))
      (fun k rem snap ⟨hT, s, hI, hRc⟩ bv _ => by
        have hC := C.fin_core snap s bv (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hI.2.2.2 hRc.2.2.2
        refine ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out C.e w RAMMacros.none
          sEnc C.Ans C.ShortDom _ _ (pqCanonQFix S b q_off) Sp C.ansBud snap _
          C.R.finish (.cons s (.cons bv .nil)) id _
          (fun out => ∃ o' tail, C.wire.cOut.decode out = some (o', tail)) _
          hC.1 C.hShortToAns (C.hFinQ _ _ s bv (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hRc.2.2.2)
          (fun ho => ⟨hC.2.1 hT ho, hC.2.2 ho⟩)
          (fun _ _ _ ht hDec _ _ _ => ⟨ht, hDec⟩))
      (fun k rem snap ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen => by
        obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
          rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
        have hC := C.step_core snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
          hI.2.2.2 hRc.2.2.2
        refine ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out C.e w RAMMacros.none
          sEnc C.Ans C.ShortDom _ _ (pqCanonQKind S b q_off kk) Sp C.ansBud snap _
          C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
          (phaseOKG_mono_rel (Rel₂ := fun p v =>
              (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
                Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
            hC.1 fun _ _ ⟨hd, hN'⟩ => ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩)
          C.hShortToAns (hGQ_step k rem s t kk hk hrem hlen hRc)
          (fun ho => ⟨hC.2.1 hT ho, hC.2.2 ho⟩)
          (fun _ _ v ht hCan _ hvg hrel =>
            ⟨ht, hCan, ht, v.2, hrel.2, hr0', hr1', hsum', by
              rw [he0, he1]
              exact (C.hStepOut _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hRc.2.2.2 v hvg).2.1⟩))
  · let Good_hon := fun k rem (snap : RAMSnapshot numRegs) =>
      ∃ s : C.R.σ.denote, Inv k rem snap s ∧ Rch k rem s ∧ C.HonSt s
    have hLoop : ∀ k rem snap, Good_hon k rem snap →
        RAMHandleLoopHonestResp C.wire R_red w RAMMacros.none 2 n C.AnsHon k rem snap := by
      intro k; induction k with
      | zero => intro _ _ _; trivial
      | succ k ih =>
          rintro rem snap ⟨s, hI, hRc, hSt⟩ t kk hk hrem hlen p hp
          obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
            rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
          have hC := C.step_core snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
            hI.2.2.2 hRc.2.2.2
          have hp' := evalRAMPhase_honest_of_phaseOKG_short_wireIso C.e w
            RAMMacros.none sEnc C.Ans C.ShortDom _ _ (pqCanonQKind S b q_off kk) C.ansBud
            C.AnsHon snap _ C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
            (fun out => out = BitCodec.encode ((authGame S).decR t out))
            (fun out snap' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
              Good_hon k (Function.update rem kk (rem kk - 1)) snap')
            (phaseOKG_mono_rel (Rel₂ := fun p v =>
                (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
                  Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
              hC.1 fun _ _ ⟨hd, hN'⟩ => ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩)
            C.hAnsHonShort C.hShortToAns (hGQ_step k rem s t kk hk hrem hlen hRc)
            (fun ho => hC.2.2 ho)
            (fun out _ v hCan hvW hvg hrel => by
              obtain ⟨hlenR, hSt'⟩ :=
                C.hStepHon _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hRc.2.2.2 hSt v hvW
              exact ⟨hCan, by have hd : (authGame S).decR t out = (authCodec S).rdec t v.1 := hrel.1
                              rw [hCan, hd]; exact hlenR,
                v.2, hrel.2, ⟨hr0', hr1', hsum', by
                  rw [he0, he1]
                  exact (C.hStepOut _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hRc.2.2.2 v hvg).2.1⟩, hSt'⟩) p hp
          exact ⟨hp'.1, hp'.2.1, ih _ _ hp'.2.2⟩
    intro x hx p₀ hp₀
    have hxFit := C.hInHonLen x hx
    have hC := C.init_core x hxFit
    have hG0 := evalRAMPhase_honest_of_phaseOKG_short_wireIso C.e w
      RAMMacros.none sEnc C.Ans C.ShortDom _ _ (pqCanonQFix S b q_off) C.ansBud
      C.AnsHon (RAMSnapshot.empty numRegs) (C.cIn.encode x)
      C.R.init (.cons x .nil) id _ (fun _ => True)
      (fun _ snap₀ => Good_hon b.q_total (authKindCounts b) snap₀)
      (phaseOKG_mono_rel (Rel₂ := fun p z =>
          (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut p.1 = z.1 ∧
            Inv b.q_total (authKindCounts b) p.2 z.2)
        hC.1 fun _ _ ⟨hd, hinv⟩ =>
          ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩)
      C.hAnsHonShort C.hShortToAns
      (guardedQueriesWithin_of_queries_zero AnsS C.ShortDom (pqCanonQFix S b q_off) _ _ C.hInitQ0)
      (fun _ => trivial)
      (fun _ _ v _ hvW hvg hrel =>
        ⟨v.2, hrel.2, ⟨le_rfl, le_rfl, by simp,
            by simpa only [Nat.sub_self] using C.hInitReach x hxFit v hvg⟩,
          C.hInitHon x hx v hvW⟩)
      p₀ hp₀
    exact hLoop b.q_total (authKindCounts b) p₀.2 hG0

end M5PrfCoreInst

/-! ## §2. Polymorphic `M5CkArmPack` (`ckSend` & `ckRecv`) -/

/-- Polymorphic Word-RAM closing bundle for an Audit-M5 `PrfChainKey` arm (`ckSend` or `ckRecv`). -/
structure M5CkArmPack (S : Setup) where
  P0 : QueryBudget → CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
    (.prod (PB 32) (PB 32)) .unit .bool .bool
  PH : QueryBudget → CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
    (.prod (PB 32) (PB 32)) .unit .bool .bool
  sp : QueryBudget → ArmSplitNums
  L1 : ℕ
  L2 : ℕ
  L3 : ℕ
  W_sum : ℕ
  Q_raw : ℕ
  H_raw : ℕ
  hL1 : L1 ≤ 2 ^ 22
  hL2 : L2 ≤ 2 ^ 22
  hL3 : L3 ≤ 2 ^ 22
  hDesc : 256 * (3 * (12 + 48) + (L1 + L2 + L3) * 73 + W_sum) ≤ 2 ^ 38
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  redOf : QueryBudget → {w : ℕ} → 64 ≤ w → ℕ → OracleRAMTransducer
  natRC : QueryBudget → {w : ℕ} → 64 ≤ w → ℕ → RedCode
  canonR : QueryBudget → (w : ℕ) → (hw : 0 < w) →
    CostedReduction pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool .bool
  canonR_eq : ∀ b w (hw : 0 < w),
    canonR b w hw = reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (PH b)))
  natRC_eq : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ),
    let nIO := authNIO n
    let mOn := authKindCounts b 0
    let FB := wordsFor w nIO + 2
    let HB := FB + 3 + 2000000
    natRC b hw n =
      _root_.Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC (pos64 hw) (pqAuthEMF w)
        (pqECNatAuthPrimG w (pos64 hw) authAnsCap) (canonR b w (pos64 hw))
        FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (1000000000 + 500000000 * (mOn * (mOn + 1)))
        (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
        (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
        (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
        authQLay (layW_authQ hw) (authRSer w [])
        boolLay (layW_bool w) (boolSer w []) 3
  redOf_eq : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ),
    redOf b hw n =
      withKindFuels
        (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
          (canonR b w (pos64 hw)) (natRC b hw n))
        (m5PrfKs b n (sp b))
  red_of_ge64 : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ), red b w n = redOf b hw n
  rawStats : ∀ {b w n} (hs : UnboundedAuthSide S b w n),
    RawStats1 (2 ^ 22) L1 L2 L3 W_sum Q_raw H_raw 0 (redOf b hs.1.1 n)
  tight : ∀ {b w n}, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  inRange : ∀ b, RedQueriesIn (AuthPTagInRange tightWidths) (PH b)
  q_prim : ∀ b,
    (PH b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b
  redGenOK : ∀ b {w n}, (hs : UnboundedAuthSide S b w n) →
    let hw0 := pos64 hs.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    RedGenOK1HT (I := kiPrJ w hw0) 35 w RAMMacros.none sEnc (auCkAns w hw0)
      (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) (canonR b w hw0)
  fuels_ok : ∀ b {w n}, (hs : UnboundedAuthSide S b w n) →
    let R := redOf b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n))
  hp_fix_le : ∀ b {w} (hw : 0 < w),
    35 * ((canonR b w hw).init.cost + (canonR b w hw).finish.cost) ≤ 10850 * (sp b).cFix + 200000000
  hp_split_le : ∀ b,
    (sp b).cFix + authKindCounts b 0 * (sp b).cOn + authKindCounts b 1 * (sp b).cOff ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)
  compReq_le : ∀ b {w}, (hw : 64 ≤ w) →
    let EC := pqECNatAuthPrimG w (pos64 hw) authAnsCap
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).finish ≤ 2000000
  costAtS_on_le : ∀ b w (hw : 0 < w) (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
    authQueryKind t = 0 →
    35 * costAtS (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (sp b).cOn
  costAtS_off_le : ∀ b w (hw : 0 < w) (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
    authQueryKind t = 1 →
    35 * costAtS (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (sp b).cOff
  init_queries_zero : ∀ b w (hw : 0 < w),
    (canonR b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0
  finish_queries_le : ∀ b w (hw : 0 < w),
    (canonR b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b (b.q_ro + b.q_roRoot)
  handle_queries_le : ∀ b w (hw : 0 < w),
    (canonR b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0
  handle_kind1_guarded : ∀ b w (hw : 0 < w),
    letI := (kiPrWS w hw).domCodec
    letI := (kiPrWS w hw).pairCodec
    ∀ s (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (kiPrJ w hw)
        (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw))
          (pqPrimAnsBudget ∘ (kiPrWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw g x y)
        AuCkShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  Reach : ∀ b {w} (hw : 0 < w), ℕ → ℕ → (canonR b w hw).σ.denote → Prop
  HonSt : ∀ b {w} (hw : 0 < w), (canonR b w hw).σ.denote → Prop
  init_ok : ∀ {b w n} (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes),
    ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n →
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (auCkAns w hw0) (canonR b w hw0).init (.cons x .nil) ∧
    (∀ (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop),
      compQFit A Q (canonR b w hw0).init (.cons x .nil)) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval (canonR b w hw0).init (.cons x .nil)),
      Reach b hw0 n 0 v.2)
  init_exactX : ∀ {b w n} (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes),
    x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20 →
    let hw0 := pos64 hs.1.1
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonR b w hw0).init (.cons x .nil) ≤ 1000000000
  handle_ok : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    (_hsum : c < b.q_total)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote}
    (_hR : Reach b (pos64 hs.1.1) n c s) (t : AuthQuery S)
    (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [(canonR b w hw0).σ, (authCodec S).Q] :=
      .cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW w sEnc (auCkAns w hw0) (canonR b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval (canonR b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧ Reach b hw0 n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonR b w hw0).handle ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom (canonR b w hw0).handle ρ
  handle_exactX_on : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s)
    (t : AuthQuery S) (_h0 : (authGame S).kind t = 0) (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * (sp b).cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  handle_exactX_off : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s)
    (t : AuthQuery S) (_h0 : (authGame S).kind t ≠ 0) (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * (sp b).cOff + 30 * (n + 1) + 400000000)
  finish_ok : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s) (bv : Bool),
    let hw0 := pos64 hs.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [(canonR b w hw0).σ, .bool] := .cons s (.cons bv .nil)
    compFitsW w sEnc (auCkAns w hw0) (canonR b w hw0).finish ρ ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonR b w hw0).finish ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom (canonR b w hw0).finish ρ
  finish_exactX : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s) (bv : Bool),
    let hw0 := pos64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonR b w hw0).finish (.cons s (.cons bv .nil)) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1))
  stHon_init : ∀ b {w} (hw : 0 < w) (x : Bytes × Bytes)
    (v : (Ty.unit.prod (canonR b w hw).σ).denote),
    v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval (canonR b w hw).init (.cons x .nil)) →
    HonSt b hw v.2
  stHon_step : ∀ b {w n} (hw : 0 < w), authWireMin ≤ n →
    ∀ (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
      ((authGame S).encQ t).length ≤ n → HonSt b hw s →
      ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
        (wireEval (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonSt b hw v.2
  elim_eq : ∀ b (P : Primitives) (A : BoundedAdv (AuthAdversary S) b) (a c : Bytes),
    simulateQ (primElim0 P) ((PH b).eval (fun _ => A.1.run) (a, c)) =
      simulateQ (primElim0 P) ((P0 b).eval (fun _ => A.1.run) (a, c))

namespace M5CkArmPack

variable {S : Setup} (P : M5CkArmPack S)

private theorem ckIn_len_le_of_encode {S : Setup} {n : ℕ} (hn20 : n ≤ 2 ^ 20) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20 := by
  have henc : (ckWire (authGame S)).cIn.encode x = BitCodec.encode x.1 ++ BitCodec.encode x.2 := rfl
  rw [henc, List.length_append] at hx
  have h1 := bytes_encode_length x.1
  have h2 := bytes_encode_length x.2
  unfold authNIO at hx
  omega

set_option linter.style.haveILetI false in
private def toInst {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    @M5PrfCoreInst _ _ primSpec _ inferInstance inferInstance (kiPrJ w (pos64 hs.1.1))
      (kiPrWS w (pos64 hs.1.1)).domCodec (kiPrWS w (pos64 hs.1.1)).pairCodec
      S b w n hs (.prod (PB 32) (PB 32)) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  exact
    { e := (kiPrWS w hw0).wireIso
      cIn := (ckWire (authGame S)).cIn
      bridge := (ckWire (authGame S)).bridge
      ansBud := pqPrimAnsBudget
      InHon := CkInHonest
      AnsHon := PrimAnsHonest
      Ans := auCkAns w hw0
      ShortDom := AuCkShortDom
      EC := pqECNatAuthPrimG w hw0 authAnsCap
      R := P.canonR b w hw0
      rc := P.natRC b hw64 n
      sp := P.sp b
      xFin := 1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1))
      tSOn := 480005010
      respOnMax := 20000000
      tBOn := min (35 * (P.canonR b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * (P.sp b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1))
      tBOff := min (35 * (P.canonR b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * (P.sp b).cOff + 30 * (n + 1) + 400000000)
      LX := pbPairLay 32 32
      hLX := layW_pbPair (by omega) 32 32
      hnX := rfl
      Reach := fun c0 c1 s => P.Reach b hw0 n (c0 + c1) s
      HonSt := P.HonSt b hw0
      hRC := P.natRC_eq b hw64 n
      hGen := P.redGenOK b hs
      hXBI := auCk_compXB_exactX w hw0 _
      hXBS := auCk_compXB_exactX w hw0 _
      hXBF := auCk_compXB_exactX w hw0 _
      hReq := P.compReq_le b hw64
      hHpFin := fun _ _ hc0 hc1 => m5Prf_hp2Kind_add_fin_le_hm hs (P.sp b) (P.hp_fix_le b hw0) (P.hp_split_le b) hc0 hc1
      htSOn_max := by unfold pqCanonTSMax; omega
      hSerOn := fun t r _ hnoDh hrlen => by have := authRSer_tS_le w t hnoDh hrlen; omega
      hTBOn_delta := m5Prf_tB_on_le_delta0 b n _ (P.sp b) (Nat.min_le_right _ _)
      hTBOff_delta := m5Prf_tB_off_le_delta1 b n _ (P.sp b) (Nat.min_le_right _ _)
      hFuelOn := fun t h0 => by
        rw [P.natRC_eq b hw64 n]; exact m5Prf_stepFuel_ge_on S b n (P.canonR b w hw0).handle.cost (P.sp b) t h0
      hFuelOff := fun t h0 => by
        rw [P.natRC_eq b hw64 n]; exact m5Prf_stepFuel_ge_off S b n (P.canonR b w hw0).handle.cost (P.sp b) t h0
      hInitIn := fun x hx =>
        let hinI := inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 hx
        let hxEnc : (ckWire (authGame S)).cIn.encode x = layEnc sEnc (pbPairLay 32 32) x :=
          (pbPair_layEnc 32 32 x).symm
        ⟨hinI, hxEnc, pbPair_layOK 32 32 x,
          valFitsW_of_noNatList sEnc (pbPairLay 32 32) rfl x (by rw [← hxEnc]; exact hinI.1),
          pbPairLay_ndesSlopeTD_le hs.1.2 hx,
          P.init_exactX hs x (ckIn_len_le_of_encode hs.2.2.1 x hx),
          (P.init_ok hs x hx).1⟩
      hStepFits := fun _ _ _ t _ _ hlt _ _ hlen hR => (P.handle_ok hs hlt hR t hlen).1
      hStepOut := fun c0 c1 _ t _ _ hlt _ _ hlen hR v hv => by
        obtain ⟨hnoDh, hR', h2e7, h3k⟩ := (P.handle_ok hs hlt hR t hlen).2.1 v hv
        refine ⟨hnoDh, ?_, ?_⟩
        · have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
              (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
          rwa [heq]
        · by_cases h0 : (authGame S).kind t = 0
          · simp only [h0, ↓reduceIte]; exact h2e7
          · simp only [h0, ↓reduceIte]; exact h3k ((authGame_kind_Zero_or_One S t).2.mp h0).2
      hStepTB := fun _ _ s t _ _ _ _ _ hlen hR => by
        have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost (P.canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
        by_cases h0 : (authGame S).kind t = 0
        · simp only [h0, ↓reduceIte]
          have hc_on := P.costAtS_on_le b w hw0 s t ((authGame_kind_Zero_or_One S t).1.mp h0)
          have hxS := P.handle_exactX_on hs hR t h0 hlen
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            (le_trans (Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _))) (auCk_tB_on_sum_le (P.sp b).cOn (authKindCounts b 0) n))
        · simp only [h0, ↓reduceIte]
          have hc_off := P.costAtS_off_le b w hw0 s t ((authGame_kind_Zero_or_One S t).2.mp h0).2
          have hxS := P.handle_exactX_off hs hR t h0 hlen
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            (le_trans (Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _))) (auCk_tB_off_sum_le (P.sp b).cOff n))
      hFinFits := fun _ _ _ bv _ _ _ hR => (P.finish_ok hs hR bv).1
      hFinEx := fun _ _ _ bv _ _ _ hR => P.finish_exactX hs hR bv
      hShortToAns := m5Ck_shortAnsAt_to_auCkAns w hw0
      hAnsHonShort := primAnsHonest_shortAnsAt
      hInHonLen := fun x hx => ckInHonest_encode_le_authNIO (S := S) n x hx
      hInitQ0 := P.init_queries_zero b w hw0
      hFinQ := fun _ _ _ bv _ _ _ hRc => guardedQueriesWithin_of_compQFit_le _ AuCkShortDom _ _
        (P.finish_queries_le b w hw0) (P.finish_ok hs hRc bv).2.2
      hStepQ0 := fun _ _ _ t _ _ hlt _ hlen hRc => guardedQueriesWithin_of_compQFit_le _ AuCkShortDom _ _
        (P.handle_queries_le b w hw0) (P.handle_ok hs hlt hRc t hlen).2.2.2
      hStepQ1 := P.handle_kind1_guarded b w hw0
      hInitReach := fun x hx v hvg => (P.init_ok hs x hx).2.2 v hvg
      hInitHon := fun x _ v hvW => P.stHon_init b hw0 x v
        (supportWhere_sub_gsupp (I₁ := reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
          HonestPrimAns _ hvW)
      hStepHon := fun _ _ s t _ _ _ _ _ hlen _ hSt v hvW => P.stHon_step b hw0 hs.2.1 s t hlen hSt v
        (supportWhere_sub_gsupp (I₁ := reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
          HonestPrimAns _ hvW) }

set_option linter.style.haveILetI false in
private theorem kernel_of {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (a0 c0 : Bytes) (hHon : CkInHonest (a0, c0)) :
    KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (pos64 hs.1.1))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (canonAuthPrimR tightWidths (clampIn1 (P.PH b)))
      (ckWire (authGame S)) (P.red b w n) w b.q_total oa (a0, c0) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  let B_ws := pqAuthPrimWireSecW tightWidths; let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec; letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  rw [P.red_of_ge64 b hw64 n, P.redOf_eq b hw64 n]
  unfold KernelSim1 KernelSim1Aux
  have hK := (P.toInst hs).kernel_eq hQ hQ0 hQ1 hFit (a0, c0)
    (ckInHonest_encode_and_len (S := S) (n := n) hHon).1
  have hA : auCkAns w hw0 = nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) :=
    nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap)
  rw [← hA]
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, toInst, kiPrJ] at hK
  simp only [P.canonR_eq] at hK ⊢
  exact hK

private theorem dom_2_17 {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (a0 c0 : Bytes) (hHon : CkInHonest (a0, c0)) :
    CanonDom1 (pqBaseSampFn w (pos64 hs.1.1))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR tightWidths (clampIn1 (P.PH b))) A.1.run (a0, c0) := by
  have hw0 : 0 < w := pos64 hs.1.1
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  have hx := (ckInHonest_encode_and_len (S := S) (n := n) hHon).1
  refine canonDom1_of_eq_reSampR (pqBaseSampFn w hw0) rfl
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuthPrimR tightWidths (clampIn1 (P.PH b)))
    (P.canonR b w hw0) (heq_of_eq (P.canonR_eq b w hw0)) A.1.run (a0, c0)
    (auCkAns w hw0)
    (heq_of_eq (nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap)))
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) HEq.rfl ?_
  exact wireRedR_queriesWithin_reach2 (I := kiPrJ w hw0) (auCkAns w hw0)
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (P.canonR b w hw0) (authGame S)
    (fun t => ((authGame S).encQ t).length ≤ n) (fun c0 c1 s => P.Reach b hw0 n (c0 + c1) s)
    (a0, c0) b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (P.init_ok hs (a0, c0) hx).2.2 v hv)
    (fun c0 c1 s t hklt _ _ _ _ ht hR v hv => by
      have h1 := ((P.handle_ok hs hklt hR t ht).2.1 v hv).2.1
      have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
          (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
      rwa [heq])
    ((P.init_ok hs (a0, c0) hx).2.1 (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)))
    (fun c0 c1 t s hklt _ _ _ _ ht hR => (P.handle_ok hs hklt hR t ht).2.2.1)
    (fun _ _ s bv _ _ _ hR => (P.finish_ok hs hR bv).2.1)
    A.1.run hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- Closes `Res1ForAbstract (2 ^ 38)` for any `M5CkArmPack S`. -/
theorem toRes1 {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) (P.red b w n) (AuthAdvOK S b) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  rw [P.red_of_ge64 b hw64 n]
  obtain ⟨hf1, hf2, hf3⟩ := P.fuels_ok b hs
  have hCH :
      let q_off := b.q_ro + b.q_roRoot
      RAMHandleChainHaltsByKind (ckWire (authGame S)) (P.redOf b hw64 n) w RAMMacros.none 2
        b.q_total (authKindCounts b) (pqCanonQFix S b q_off) (pqCanonQKind S b q_off)
        (pqCanonQFix S b q_off) n (authNIO n) (canonSpace S b q_off (authNIO n)) pqPrimAnsBudget ∧
      RAMHandleChainHonestResp (ckWire (authGame S)) (P.redOf b hw64 n) w RAMMacros.none 2
        b.q_total (authKindCounts b) n CkInHonest PrimAnsHonest := by
    rw [P.redOf_eq b hw64 n]
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    exact (P.toInst hs).chain_halts_and_honestResp
  refine authM5_res1_of_raw (P.rawStats hs) ⟨hf1, hf2, hf3, hCH.1, hCH.2, ?_⟩ P.hL1 P.hL2 P.hL3 P.hDesc
  · -- `queryCaps`
    intro x hHon _ oa hAdv _ j
    let B_ws := pqAuthPrimWireSecW tightWidths; let f : SampFn pqAuthPrimIface := pqBaseSampFn w hw0
    letI : BitCodec (wireSpec (kiPrJ w hw0)).Domain := (B_ws.reSamp f).domCodec
    letI : BitCodec (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote) := (B_ws.reSamp f).domCodec
    letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw0)).Domain, (wireSpec (kiPrJ w hw0)).Range q) :=
      (B_ws.reSamp f).pairCodec
    letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote),
        (wireSpec (kiPrJ w hw0)).Range q) := (B_ws.reSamp f).pairCodec
    obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
    have hSim := P.kernel_of hs hQ hQ0 hQ1 hFit x.1 x.2 hHon
    rw [P.red_of_ge64 b hw64 n] at hSim
    have hxFit := ckInHonest_encode_le_authNIO (S := S) n x hHon
    let AnsP : AnsPred pqAuthPrimIface := fun g x' y =>
      (∃ a : primSpec.Range (B_ws.toQ g x'),
        ShortAnsAt primSpec pqPrimAnsBudget (B_ws.toQ g x') a ∧ B_ws.ansBack g x' a = y) ∧
      nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) g x' y
    have hImp : ∀ g x' y, AnsP g x' y →
        ShortAnsAt (wireSpec (kiPrJ w hw0))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x'⟩ y ∧ auCkAns w hw0 g x' y := by
      rintro g x' y ⟨⟨a, ha, rfl⟩, hn⟩
      have heq := nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge f (auAuthPrimCapG authAnsCap)
      exact ⟨(shortAnsAt_wireIso_iff (kiPrWS w hw0).wireIso pqPrimAnsBudget ⟨g, x'⟩ a).mp ha,
        cast (congrFun (congrFun (congrFun heq.symm g) x') _) hn⟩
    have hDom : CanonDom1 f AnsP AuCkShortDom
        (canonAuthPrimR tightWidths (clampIn1 (P.PH b))) oa x := by
      refine canonDom1_of_eq_reSampR f rfl AnsP AuCkShortDom
        (canonAuthPrimR tightWidths (clampIn1 (P.PH b))) (P.canonR b w hw0)
        (heq_of_eq (P.canonR_eq b w hw0)) oa x AnsP HEq.rfl AuCkShortDom HEq.rfl ?_
      exact wireRedR_queriesWithin_reach2 (I := kiPrJ w hw0) AnsP AuCkShortDom
        (P.canonR b w hw0) (authGame S) (fun t => ((authGame S).encQ t).length ≤ n)
        (fun c0 c1 s => P.Reach b hw0 n (c0 + c1) s) x b.q_total
        (authKindCounts b 0) (authKindCounts b 1)
        (fun v hv => (P.init_ok hs x hxFit).2.2 v (gsupp_mono_ans (I := kiPrJ w hw0) (fun g x' y h => (hImp g x' y h).2) _ hv))
        (fun c0 c1 s t hklt _ _ _ _ ht hRc v hv => by
          have h1 := ((P.handle_ok hs hklt hRc t ht).2.1 v
            (gsupp_mono_ans (I := kiPrJ w hw0) (fun g x' y h => (hImp g x' y h).2) _ hv)).2.1
          have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
              (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
          rwa [heq])
        ((P.init_ok hs x hxFit).2.1 AnsP AuCkShortDom)
        (fun _ _ t s hklt _ _ _ _ ht hRc => compQFit_mono_ans_dom (I := kiPrJ w hw0) hImp
          (fun _ _ h => h) (P.canonR b w hw0).handle _ (P.handle_ok hs hklt hRc t ht).2.2.2)
        (fun _ _ s bv _ _ _ hRc => compQFit_mono_ans_dom (I := kiPrJ w hw0) hImp
          (fun _ _ h => h) (P.canonR b w hw0).finish _ (P.finish_ok hs hRc bv).2.2)
        oa hQ hQ0 hQ1 hFit
    exact isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short B_ws f
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) AuCkShortDom pqPrimAnsBudget
      (primChalPreds j) (canonAuthPrimR tightWidths (clampIn1 (P.PH b))) (ckWire (authGame S))
      (P.redOf b hw64 n) w b.q_total oa x
      (fun g x' a hq ha => by
        have h1 := m5Ck_shortAnsAt_to_auCkAns w hw0 g x' (B_ws.ansBack g x' a) hq
          ((shortAnsAt_wireIso_iff (kiPrWS w hw0).wireIso pqPrimAnsBudget ⟨g, x'⟩ a).mp ha)
        have heq := nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge f (auAuthPrimCapG authAnsCap)
        exact cast (congrFun (congrFun (congrFun heq g) x') _) h1)
      hSim hDom
      (au_ck_wireRedR_queryCaps hw0 (clampIn1 (P.PH b))
        ((totalQueries_clampIn1 _ _ (P.PH b) b.q_total).trans_le (P.q_prim b)) oa hAdv.1 x j)

/-- Closes `PrfChainKey` advantage equality for any `M5CkArmPack S`. -/
theorem toAdvEq {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (P' : Primitives) (hP : CryptoWellFormedPrimitivesδ P') (hSpqr : SpqrOutBoundedLinear P') :
    PrfChainKey P' (ckAdvOf w (P.red b w n) (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
      PrfChainKey P'
        { dist := fun mkSeed ck => (P.P0 b).eval (fun _ => A.1.run) (mkSeed, ck)
          q_prf := 1
          q_prim := primQueryBudget S b } := by
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact authM5_ck_adv_eq hs.1 (P.P0 b) (P.PH b) (P.inRange b) hP hSpqr
    (fun a c hac => P.kernel_of hs hQ hQ0 hQ1 hFit a c hac)
    (fun a c hac => P.dom_2_17 hs A hFit a c hac)
    (P.elim_eq b P' A)
    (fun a c => ((P.PH b).queryBound_eval (fun q => isPrimQuery₀ q = true)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight (fun _ _ _ => Nat.le_refl 1)
      (fun n => (OracleComp.isQueryBoundP_query_iff (spec := _root_.SignalPqxdh.PrimBaseSpec)
        (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h))
      (fun _ => A.1.run) b.q_total (fun _ => isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp [ReductionDsl.isGameQuery] at hq ⊢) hQ) (a, c)).mono (P.q_prim b))

/-- Builds `AuthM5CkSendCert S` when `P.P0` matches `(auth1KeyKindDslFamily S).R.eval.ckSend`. -/
def toCkSendCert
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { dist := fun mkSeed ck => (P.P0 b).eval (fun _ => A.1.run) (mkSeed, ck)
        q_prf := 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.ckSend b A) :
    AuthM5CkSendCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by rw [← hEval b A]; exact P.toAdvEq hs A hFit P' hP hSpqr

/-- Builds `AuthM5CkRecvCert S` when `P.P0` matches `(auth1KeyKindDslFamily S).R.eval.ckRecv`. -/
def toCkRecvCert
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { dist := fun mkSeed ck => (P.P0 b).eval (fun _ => A.1.run) (mkSeed, ck)
        q_prf := 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.ckRecv b A) :
    AuthM5CkRecvCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by rw [← hEval b A]; exact P.toAdvEq hs A hFit P' hP hSpqr

end M5CkArmPack

/-! ## §3. Polymorphic `M5MkArmPack` (`mkSend` & `mkRecv`) -/

/-- Polymorphic Word-RAM closing bundle for an Audit-M5 `PrfMsgKeys` arm (`mkSend` or `mkRecv`). -/
structure M5MkArmPack (S : Setup) where
  P0 : QueryBudget → CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
    .unit .unit .bool .bool
  PH : QueryBudget → CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
    .unit .unit .bool .bool
  sp : QueryBudget → ArmSplitNums
  L1 : ℕ
  L2 : ℕ
  L3 : ℕ
  W_sum : ℕ
  Q_raw : ℕ
  H_raw : ℕ
  hL1 : L1 ≤ 2 ^ 22
  hL2 : L2 ≤ 2 ^ 22
  hL3 : L3 ≤ 2 ^ 22
  hDesc : 256 * (3 * (12 + 48) + (L1 + L2 + L3) * 73 + W_sum) ≤ 2 ^ 38
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  redOf : QueryBudget → {w : ℕ} → 64 ≤ w → ℕ → OracleRAMTransducer
  natRC : QueryBudget → {w : ℕ} → 64 ≤ w → ℕ → RedCode
  canonR : QueryBudget → (w : ℕ) → (hw : 0 < w) →
    CostedReduction pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w hw))
      (authSpec S) (authCodec S) .unit .unit .bool .bool
  canonR_eq : ∀ b w (hw : 0 < w),
    canonR b w hw = reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths (PH b))
  natRC_eq : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ),
    let nIO := authNIO n
    let mOn := authKindCounts b 0
    let FB := wordsFor w nIO + 2
    let HB := FB + 3 + 2000000
    natRC b hw n =
      _root_.Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC (pos64 hw) (pqAuthEMF w)
        (pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap) (canonR b w (pos64 hw))
        FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (1000000000 + 500000000 * (mOn * (mOn + 1)))
        (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
        (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
        unitLay (layW_unit w) (unitSer w [])
        authQLay (layW_authQ hw) (authRSer w [])
        boolLay (layW_bool w) (boolSer w []) 3
  redOf_eq : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ),
    redOf b hw n =
      withKindFuels
        (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap)
          (canonR b w (pos64 hw)) (natRC b hw n))
        (m5PrfKs b n (sp b))
  red_of_ge64 : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ), red b w n = redOf b hw n
  rawStats : ∀ {b w n} (hs : UnboundedAuthSide S b w n),
    RawStats1 (2 ^ 22) L1 L2 L3 W_sum Q_raw H_raw 0 (redOf b hs.1.1 n)
  tight : ∀ {b w n}, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  inRange : ∀ b, RedQueriesIn (PrfMkTagInRange tightWidths) (PH b)
  q_prim : ∀ b,
    (PH b).totalQueries _root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b
  q_prf_P0 : ∀ b (A : BoundedAdv (AuthAdversary S) b),
    IsQueryBoundP ((P0 b).eval (fun _ => A.1.run) ()) (fun q => q.isRight = true) (S.N_recv_tot + 1)
  wireRedR_queryCaps : ∀ {b w n} (hs : UnboundedAuthSide S b w n)
    {oa : OracleComp (unifSpec + authSpec S) Bool},
    AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa →
    AuthAdvOK S b oa →
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonPrfMkR tightWidths (PH b)))
          (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j)
  redGenOK : ∀ b {w n}, (hs : UnboundedAuthSide S b w n) →
    let hw6 := ge6_of_ge64 hs.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    RedGenOK1HT (I := auMkJ w hw6) 35 w RAMMacros.none sEnc (auMkAns w (pos64 hs.1.1))
      (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) (canonR b w (pos64 hs.1.1))
  fuels_ok : ∀ b {w n}, (hs : UnboundedAuthSide S b w n) →
    let R := redOf b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n))
  hp_fix_le : ∀ b {w} (hw : 0 < w),
    35 * ((canonR b w hw).init.cost + (canonR b w hw).finish.cost) ≤ 10850 * (sp b).cFix + 200000000
  hp_split_le : ∀ b,
    (sp b).cFix + authKindCounts b 0 * (sp b).cOn + authKindCounts b 1 * (sp b).cOff ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)
  compReq_le : ∀ b {w}, (hw : 64 ≤ w) →
    let EC := pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).finish ≤ 2000000
  costAtS_on_le : ∀ b w (hw : 0 < w) (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
    authQueryKind t = 0 →
    35 * costAtS (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (sp b).cOn
  costAtS_off_le : ∀ b w (hw : 0 < w) (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
    authQueryKind t = 1 →
    35 * costAtS (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (sp b).cOff
  init_queries_zero : ∀ b w (hw : 0 < w),
    (canonR b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0
  finish_queries_le : ∀ b w (hw : 0 < w),
    (canonR b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b (b.q_ro + b.q_roRoot)
  handle_queries_le : ∀ b w (hw : 0 < w),
    (canonR b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0
  handle_kind1_guarded : ∀ b w (hw : 6 ≤ w),
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw
    letI := (auMkWS w hw).domCodec
    letI := (auMkWS w hw).pairCodec
    ∀ (s : (canonR b w hw0).σ.denote) (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (auMkJ w hw)
        (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw))
          (pqChalAnsBudget ∘ (auMkWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
        AuMkShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  Reach : ∀ b {w} (hw : 0 < w), ℕ → ℕ → (canonR b w hw).σ.denote → Prop
  HonSt : ∀ b {w} (hw : 0 < w), (canonR b w hw).σ.denote → Prop
  init_ok : ∀ {b w n} (hs : UnboundedAuthSide S b w n) (u : Unit),
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    compFitsW w sEnc (auMkAns w hw0) (canonR b w hw0).init (.cons u .nil) ∧
    (∀ (A : AnsPred (auMkJ w hw6)) (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop),
      compQFit A Q (canonR b w hw0).init (.cons u .nil)) ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval (canonR b w hw0).init (.cons u .nil)),
      Reach b hw0 n 0 v.2)
  init_exactX : ∀ {b w n} (hs : UnboundedAuthSide S b w n) (u : Unit),
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonR b w hw0).init (.cons u .nil) ≤ 1000000000
  handle_ok : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    (_hsum : c < b.q_total)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote}
    (_hR : Reach b (pos64 hs.1.1) n c s) (t : AuthQuery S)
    (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [(canonR b w hw0).σ, (authCodec S).Q] :=
      .cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW w sEnc (auMkAns w hw0) (canonR b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval (canonR b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧ Reach b hw0 n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonR b w hw0).handle ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom (canonR b w hw0).handle ρ
  handle_exactX_on : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s)
    (t : AuthQuery S) (_h0 : (authGame S).kind t = 0) (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * (sp b).cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  handle_exactX_off : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s)
    (t : AuthQuery S) (_h0 : (authGame S).kind t ≠ 0) (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * (sp b).cOff + 30 * (n + 1) + 400000000)
  finish_ok : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s) (bv : Bool),
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [(canonR b w hw0).σ, .bool] := .cons s (.cons bv .nil)
    compFitsW w sEnc (auMkAns w hw0) (canonR b w hw0).finish ρ ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonR b w hw0).finish ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom (canonR b w hw0).finish ρ
  finish_exactX : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote} (_hR : Reach b (pos64 hs.1.1) n c s) (bv : Bool),
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonR b w hw0).finish (.cons s (.cons bv .nil)) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1))
  stHon_init : ∀ b {w} (hw : 0 < w) (v : (Ty.unit.prod (canonR b w hw).σ).denote),
    v ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) HonestMkAns
      (wireEval (canonR b w hw).init (.cons () .nil)) →
    HonSt b hw v.2
  stHon_step : ∀ b {w n} (hw : 0 < w), authWireMin ≤ n →
    ∀ (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
      ((authGame S).encQ t).length ≤ n → HonSt b hw s →
      ∀ v ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) HonestMkAns
        (wireEval (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonSt b hw v.2
  elim_eq : ∀ b (P' : Primitives) (A : BoundedAdv (AuthAdversary S) b),
    simulateQ (primElimL prfMsgKeysSpec P') ((PH b).eval (fun _ => A.1.run) ()) =
      simulateQ (primElimL prfMsgKeysSpec P') ((P0 b).eval (fun _ => A.1.run) ())

namespace M5MkArmPack

variable {S : Setup} (P : M5MkArmPack S)

private theorem mkCompXB_exactX (w : ℕ) (hw6 : 6 ≤ w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (auMkJ w hw6) Γ t) :
    CompXB (auMkAns w (by omega))
      (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cm
      (exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cm) :=
  compXB_exactX _ _ _ (auMkAns_gsuppFiniteAll w (by omega)) cm

set_option linter.style.haveILetI false in
private def toInst {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    @M5PrfCoreInst _ _ (primSpec + prfMsgKeysSpec) _ inferInstance inferInstance
      (auMkJ w (ge6_of_ge64 hs.1.1))
      (auMkWS w (ge6_of_ge64 hs.1.1)).domCodec (auMkWS w (ge6_of_ge64 hs.1.1)).pairCodec
      S b w n hs .unit := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  have hw6 : 6 ≤ w := ge6_of_ge64 hw64
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  exact
    { e := (auMkWS w hw6).wireIso
      cIn := (mkWire (authGame S)).cIn
      bridge := (mkWire (authGame S)).bridge
      ansBud := pqChalAnsBudget
      InHon := UnitInHonest
      AnsHon := MkAnsHonest
      Ans := auMkAns w hw0
      ShortDom := AuMkShortDom
      EC := pqECNatPrfMkG w hw6 authAnsCap
      R := P.canonR b w hw0
      rc := P.natRC b hw64 n
      sp := P.sp b
      xFin := 1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1))
      tSOn := 480005010
      respOnMax := 20000000
      tBOn := min (35 * (P.canonR b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * (P.sp b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1))
      tBOff := min (35 * (P.canonR b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * (P.sp b).cOff + 30 * (n + 1) + 400000000)
      LX := unitLay
      hLX := layW_unit w
      hnX := rfl
      Reach := fun c0 c1 s => P.Reach b hw0 n (c0 + c1) s
      HonSt := P.HonSt b hw0
      hRC := P.natRC_eq b hw64 n
      hGen := P.redGenOK b hs
      hXBI := mkCompXB_exactX w hw6 _
      hXBS := mkCompXB_exactX w hw6 _
      hXBF := mkCompXB_exactX w hw6 _
      hReq := P.compReq_le b hw64
      hHpFin := fun _ _ hc0 hc1 => m5Prf_hp2Kind_add_fin_le_hm hs (P.sp b) (P.hp_fix_le b hw0) (P.hp_split_le b) hc0 hc1
      htSOn_max := by unfold pqCanonTSMax; omega
      hSerOn := fun t r _ hnoDh hrlen => by have := authRSer_tS_le w t hnoDh hrlen; omega
      hTBOn_delta := m5Prf_tB_on_le_delta0 b n _ (P.sp b) (Nat.min_le_right _ _)
      hTBOff_delta := m5Prf_tB_off_le_delta1 b n _ (P.sp b) (Nat.min_le_right _ _)
      hFuelOn := fun t h0 => by
        rw [P.natRC_eq b hw64 n]; exact m5Prf_stepFuel_ge_on S b n (P.canonR b w hw0).handle.cost (P.sp b) t h0
      hFuelOff := fun t h0 => by
        rw [P.natRC_eq b hw64 n]; exact m5Prf_stepFuel_ge_off S b n (P.canonR b w hw0).handle.cost (P.sp b) t h0
      hInitIn := fun u _ => by
        cases u
        have hbs : (mkWire (authGame S)).cIn.encode () = [] := rfl
        exact ⟨inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (by rw [hbs]; exact Nat.zero_le _),
          by rw [hbs, unit_layEnc]; rfl, by simp [unitLay, LayOK], trivial,
          by rw [hbs]; simp only [unitLay, ndesSlopeTD, laySlope, layConst, List.length_nil]
             have := hs.1.2; omega,
          P.init_exactX hs (), (P.init_ok hs ()).1⟩
      hStepFits := fun _ _ _ t _ _ hlt _ _ hlen hR => (P.handle_ok hs hlt hR t hlen).1
      hStepOut := fun c0 c1 _ t _ _ hlt _ _ hlen hR v hv => by
        obtain ⟨hnoDh, hR', h2e7, h3k⟩ := (P.handle_ok hs hlt hR t hlen).2.1 v hv
        refine ⟨hnoDh, ?_, ?_⟩
        · have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
              (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
          rwa [heq]
        · by_cases h0 : (authGame S).kind t = 0
          · simp only [h0, ↓reduceIte]; exact h2e7
          · simp only [h0, ↓reduceIte]; exact h3k ((authGame_kind_Zero_or_One S t).2.mp h0).2
      hStepTB := fun _ _ s t _ _ _ _ _ hlen hR => by
        have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost (P.canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
        by_cases h0 : (authGame S).kind t = 0
        · simp only [h0, ↓reduceIte]
          have hc_on := P.costAtS_on_le b w hw0 s t ((authGame_kind_Zero_or_One S t).1.mp h0)
          have hxS := P.handle_exactX_on hs hR t h0 hlen
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            (le_trans (Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _))) (auCk_tB_on_sum_le (P.sp b).cOn (authKindCounts b 0) n))
        · simp only [h0, ↓reduceIte]
          have hc_off := P.costAtS_off_le b w hw0 s t ((authGame_kind_Zero_or_One S t).2.mp h0).2
          have hxS := P.handle_exactX_off hs hR t h0 hlen
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            (le_trans (Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _))) (auCk_tB_off_sum_le (P.sp b).cOff n))
      hFinFits := fun _ _ _ bv _ _ _ hR => (P.finish_ok hs hR bv).1
      hFinEx := fun _ _ _ bv _ _ _ hR => P.finish_exactX hs hR bv
      hShortToAns := auMk_shortAnsAt_to_nativeAnsAG w hw6
      hAnsHonShort := mkAnsHonest_shortAnsAt
      hInHonLen := fun u _ => by cases u; exact Nat.zero_le _
      hInitQ0 := P.init_queries_zero b w hw0
      hFinQ := fun _ _ _ bv _ _ _ hRc => guardedQueriesWithin_of_compQFit_le (I₁ := auMkJ w hw6) _ AuMkShortDom _ _
        (P.finish_queries_le b w hw0) (P.finish_ok hs hRc bv).2.2
      hStepQ0 := fun _ _ _ t _ _ hlt _ hlen hRc => guardedQueriesWithin_of_compQFit_le (I₁ := auMkJ w hw6) _ AuMkShortDom _ _
        (P.handle_queries_le b w hw0) (P.handle_ok hs hlt hRc t hlen).2.2.2
      hStepQ1 := P.handle_kind1_guarded b w hw6
      hInitReach := fun u _ v hvg => (P.init_ok hs u).2.2 v hvg
      hInitHon := fun u _ v hvW => by
        cases u; exact P.stHon_init b hw0 v (supportWhere_mkHonest_sub_gsupp hw6 _ hvW)
      hStepHon := fun _ _ s t _ _ _ _ _ hlen _ hSt v hvW => P.stHon_step b hw0 hs.2.1 s t hlen hSt v
        (supportWhere_mkHonest_sub_gsupp hw6 _ hvW) }

set_option linter.style.haveILetI false in
private theorem kernel_of {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa) :
    KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w (pos64 hs.1.1))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (canonPrfMkR tightWidths (P.PH b))
      (mkWire (authGame S)) (P.red b w n) w b.q_total oa () := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  have hw6 : 6 ≤ w := ge6_of_ge64 hw64
  let B_ws := pqPrfMkWireSecW tightWidths; let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec; letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  rw [P.red_of_ge64 b hw64 n, P.redOf_eq b hw64 n]
  unfold KernelSim1 KernelSim1Aux
  have hK := (P.toInst hs).kernel_eq hQ hQ0 hQ1 hFit () (Nat.zero_le _)
  have hA : auMkAns w hw0 = nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap) :=
    nativeAnsAG_reSamp_eq pqPrfMkAnsBridge (pqBaseSampFn w hw0) (auPrfMkCapG authAnsCap)
  rw [← hA]
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, toInst, auMkJ] at hK
  simp only [P.canonR_eq] at hK ⊢
  exact hK

private theorem dom_gen {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (Ans' : AnsPred pqPrfMkIface) (AnsJ : AnsPred (auMkJ w (ge6_of_ge64 hs.1.1)))
    (hAJ : HEq AnsJ (Ans' : AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w (pos64 hs.1.1)))))
    (hToAns : ∀ g x y, AnsJ g x y → auMkAns w (pos64 hs.1.1) g x y)
    (Q_dom : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop)
    (hStepQ : ∀ c0 c1 s t, c0 + c1 < b.q_total → ((authGame S).encQ t).length ≤ n →
      P.Reach b (pos64 hs.1.1) n (c0 + c1) s →
      compQFit (I := auMkJ w (ge6_of_ge64 hs.1.1)) AnsJ Q_dom
        (P.canonR b w (pos64 hs.1.1)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFinQ : ∀ c0 c1 s bv, P.Reach b (pos64 hs.1.1) n (c0 + c1) s →
      compQFit (I := auMkJ w (ge6_of_ge64 hs.1.1)) AnsJ Q_dom
        (P.canonR b w (pos64 hs.1.1)).finish (.cons s (.cons bv .nil)))
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa) :
    CanonDom1 (pqBaseSampFn w (pos64 hs.1.1)) Ans' Q_dom (canonPrfMkR tightWidths (P.PH b)) oa () := by
  have hw0 : 0 < w := pos64 hs.1.1
  have hw6 : 6 ≤ w := ge6_of_ge64 hs.1.1
  have hJ : auMkJ w hw6 = reSampI pqPrfMkIface (pqBaseSampFn w hw0) := by
    change reSampI pqPrfMkIface (pqBaseSampFn w _) = _; congr 2
  refine canonDom1_of_eq_reSampR (pqBaseSampFn w hw0) hJ Ans' Q_dom
    (canonPrfMkR tightWidths (P.PH b)) (P.canonR b w hw0)
    (by cases hJ; rw [P.canonR_eq b w hw0]) oa () AnsJ hAJ Q_dom (by cases hJ; rfl) ?_
  exact wireRedR_queriesWithin_reach2 (I := auMkJ w hw6) AnsJ Q_dom
    (P.canonR b w hw0) (authGame S) (fun t => ((authGame S).encQ t).length ≤ n)
    (fun c0 c1 s => P.Reach b hw0 n (c0 + c1) s) () b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (P.init_ok hs ()).2.2 v (gsupp_mono_ans hToAns _ hv))
    (fun c0 c1 s t hklt _ _ _ _ ht hRc v hv => by
      have h1 := ((P.handle_ok hs hklt hRc t ht).2.1 v (gsupp_mono_ans hToAns _ hv)).2.1
      have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
          (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
      rwa [heq])
    ((P.init_ok hs ()).2.1 AnsJ Q_dom)
    (fun c0 c1 t s hklt _ _ _ _ ht hRc => hStepQ c0 c1 s t hklt ht hRc)
    (fun c0 c1 s bv _ _ _ hRc => hFinQ c0 c1 s bv hRc) oa hQ hQ0 hQ1 hFit

private theorem dom_2_17 {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    CanonDom1 (pqBaseSampFn w (pos64 hs.1.1))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfMkR tightWidths (P.PH b)) A.1.run () := by
  have hw0 : 0 < w := pos64 hs.1.1
  have hw6 : 6 ≤ w := ge6_of_ge64 hs.1.1
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  have hJ : auMkJ w hw6 = reSampI pqPrfMkIface (pqBaseSampFn w hw0) := by
    change reSampI pqPrfMkIface (pqBaseSampFn w _) = _; congr 2
  let A_prim : AnsPred pqPrfMkIface := nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap)
  have hAnsHeq : HEq (auMkAns w hw0)
      (A_prim : AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw0))) := by
    have h1 := nativeAnsAG_reSamp_eq pqPrfMkAnsBridge (pqBaseSampFn w hw0) (auPrfMkCapG authAnsCap)
    exact ((heq_of_eq h1).symm.trans (by cases hJ; rfl)).symm
  exact P.dom_gen hs A_prim (auMkAns w hw0) hAnsHeq (fun _ _ _ h => h)
    (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (fun _ _ _ t hklt ht hR => (P.handle_ok hs hklt hR t ht).2.2.1)
    (fun _ _ _ bv hR => (P.finish_ok hs hR bv).2.1) A.1.run hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- Closes `Res1ForAbstract (2 ^ 38)` for any `M5MkArmPack S`. -/
theorem toRes1 {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) (P.red b w n) (AuthAdvOK S b) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  have hw6 : 6 ≤ w := ge6_of_ge64 hw64
  rw [P.red_of_ge64 b hw64 n]
  obtain ⟨hf1, hf2, hf3⟩ := P.fuels_ok b hs
  have hCH :
      let q_off := b.q_ro + b.q_roRoot
      RAMHandleChainHaltsByKind (mkWire (authGame S)) (P.redOf b hw64 n) w RAMMacros.none 2
        b.q_total (authKindCounts b) (pqCanonQFix S b q_off) (pqCanonQKind S b q_off)
        (pqCanonQFix S b q_off) n (authNIO n) (canonSpace S b q_off (authNIO n)) pqChalAnsBudget ∧
      RAMHandleChainHonestResp (mkWire (authGame S)) (P.redOf b hw64 n) w RAMMacros.none 2
        b.q_total (authKindCounts b) n UnitInHonest MkAnsHonest := by
    rw [P.redOf_eq b hw64 n]
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    exact (P.toInst hs).chain_halts_and_honestResp
  refine authM5_res1_of_raw (P.rawStats hs) ⟨hf1, hf2, hf3, hCH.1, hCH.2, ?_⟩ P.hL1 P.hL2 P.hL3 P.hDesc
  · -- `queryCaps`
    intro u _ _ oa hAdv hOK j; cases u
    let B_ws := pqPrfMkWireSecW tightWidths; let f : SampFn pqPrfMkIface := pqBaseSampFn w hw0
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
    have hSim := P.kernel_of hs hQ hQ0 hQ1 hFit
    rw [P.red_of_ge64 b hw64 n] at hSim
    have hJ : auMkJ w hw6 = reSampI pqPrfMkIface f := by
      change reSampI pqPrfMkIface (pqBaseSampFn w _) = _; congr 2
    let AnsPrim : AnsPred pqPrfMkIface := fun g x' y =>
      (∃ a : (primSpec + prfMsgKeysSpec).Range (B_ws.toQ g x'),
        ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget (B_ws.toQ g x') a ∧
        B_ws.ansBack g x' a = y) ∧
      nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap) g x' y
    have hImp : ∀ g x y, AnsPrim g x y →
        ShortAnsAt (wireSpec (auMkJ w hw6))
          (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y := by
      rintro g x y ⟨⟨a, ha, rfl⟩, hn⟩
      have heq := nativeAnsAG_reSamp_eq pqPrfMkAnsBridge f (auPrfMkCapG authAnsCap)
      exact ⟨(shortAnsAt_wireIso_iff (auMkWS w hw6).wireIso pqChalAnsBudget ⟨g, x⟩ a).mp ha,
        cast (congrFun (congrFun (congrFun heq.symm g) x) _) hn⟩
    have hDom : CanonDom1 f AnsPrim AuMkShortDom (canonPrfMkR tightWidths (P.PH b)) oa () :=
      P.dom_gen hs AnsPrim AnsPrim (by cases hJ; rfl) (fun g x y h => (hImp g x y h).2)
        AuMkShortDom
        (fun _ _ _ t hklt ht hR => compQFit_mono_ans_dom (I := auMkJ w hw6) hImp (fun _ _ h => h)
          (P.canonR b w hw0).handle _ (P.handle_ok hs hklt hR t ht).2.2.2)
        (fun _ _ _ bv hR => compQFit_mono_ans_dom (I := auMkJ w hw6) hImp (fun _ _ h => h)
          (P.canonR b w hw0).finish _ (P.finish_ok hs hR bv).2.2) oa hQ hQ0 hQ1 hFit
    exact isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short B_ws f
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap)) AuMkShortDom pqChalAnsBudget
      (mkChalPreds j) (canonPrfMkR tightWidths (P.PH b)) (mkWire (authGame S))
      (P.redOf b hw64 n) w b.q_total oa ()
      (fun g x' a hq ha => by
        have h1 := auMk_shortAnsAt_to_nativeAnsAG w hw6 g x' (B_ws.ansBack g x' a) hq
          ((shortAnsAt_wireIso_iff (auMkWS w hw6).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha)
        have heq := nativeAnsAG_reSamp_eq pqPrfMkAnsBridge f (auPrfMkCapG authAnsCap)
        exact cast (congrFun (congrFun (congrFun heq g) x') _) h1)
      hSim hDom (P.wireRedR_queryCaps hs hAdv hOK j)

/-- Closes `PrfMsgKeys` advantage equality for any `M5MkArmPack S`. -/
theorem toAdvEq {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (P' : Primitives) (hP : CryptoWellFormedPrimitivesδ P') (hSpqr : SpqrOutBoundedLinear P') :
    PrfMsgKeys P' (mkAdvOf w (P.red b w n) (authGame S) A.1.run b.q_total
        (S.N_recv_tot + 1) (primQueryBudget S b)) =
      PrfMsgKeys P'
        { run := (P.P0 b).eval (fun _ => A.1.run) ()
          q_prf := S.N_recv_tot + 1
          q_prim := primQueryBudget S b } := by
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact authM5_mk_adv_eq hs.1 (P.P0 b) (P.PH b) (P.inRange b) hP hSpqr
    (P.kernel_of hs hQ hQ0 hQ1 hFit) (P.dom_2_17 hs A hFit) (P.elim_eq b P' A)
    (((P.PH b).queryBound_eval (fun q => isPrimQuery q = true)
      _root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight samplerZeroQueryWeight
      (fun g _ hx => by
        rcases g with _ | _
        · simp [_root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight]
        · simp [isPrimQuery] at hx)
      (fun n => by
        change IsQueryBoundP (liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + prfMsgKeysSpec)
          (.inl (.inl n))) : OracleComp (_root_.SignalPqxdh.PrimBaseSpec + prfMsgKeysSpec) _)
          (fun qr => isPrimQuery qr = true) 0
        rw [OracleComp.isQueryBoundP_query_iff]; simp [isPrimQuery])
      (fun _ => A.1.run) b.q_total (fun _ => isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp [ReductionDsl.isGameQuery] at hq ⊢) hQ) ()).mono (P.q_prim b))
    (P.q_prf_P0 b A)

/-- Builds `AuthM5MkSendCert S` when `P.P0` matches `(auth1KeyKindDslFamily S).R.eval.mkSend`. -/
def toMkSendCert
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { run := (P.P0 b).eval (fun _ => A.1.run) ()
        q_prf := S.N_recv_tot + 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.mkSend b A) :
    AuthM5MkSendCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by rw [← hEval b A]; exact P.toAdvEq hs A hFit P' hP hSpqr

/-- Builds `AuthM5MkRecvCert S` when `P.P0` matches `(auth1KeyKindDslFamily S).R.eval.mkRecv`. -/
def toMkRecvCert
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { run := (P.P0 b).eval (fun _ => A.1.run) ()
        q_prf := S.N_recv_tot + 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.mkRecv b A) :
    AuthM5MkRecvCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by rw [← hEval b A]; exact P.toAdvEq hs A hFit P' hP hSpqr

end M5MkArmPack

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
