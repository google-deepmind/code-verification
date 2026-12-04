/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXPhases
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK

/-!
# Strong Per-Phase Simulation & Touched-Memory Summaries for `#3` & `#13` (`PqCanonKiShcrResFinal`)

Untrusted proof module (`std3` axioms only). Assembles `KiShcrStrongPhasesQ` and exported
per-phase query, honest-step, and touched-memory / output-decodability summaries for
`PqCanonKiShcrHeadline` across **both** Regime A (`w = 64, n = 2 ^ 20`) and Exact Regime B
(`w = 192, n = 2 ^ 130`, with **zero `ramWireMax` in any exported signature**).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMSnapshot packBits ramRunPhase
  ramWireMax stepFuel wordsFor)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Costed (AuthPTag PB pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (keyIndGame shcrWire)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (shcrKindChDoneC shcrKindFinishC shcrKindStTy)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (canonKiShcrHNatRC2)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (keyIndRSer_t pbSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimC
  canonAuthPrimR2 mapQueryRed2 pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide (fits_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono preRel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (PreOut arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 clampTypeCost
  cost_clampPhase1_le cost_clampPhase3_le pqPrimToAuthR2_clampIn2 redQueriesIn2_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonKeyIndNatFuels
  canonKiAuthPrimC_cost_le keyIndNIO_ge_n pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (L_ki handlePost_hon_shp
  handlePre_hon_shp init_bShpOK kiHonPull kiShcr_cd_queries_zero kiShcr_finish_queries_le
  kiShcr_handlePost_queries_le_kind0 kiShcr_handlePre_queries_le_kind0
  kiShcr_handle_kind1_guardedQueries kiShcr_init_queries_zero kiShcr_resume_queries_le
  resume_hon_shp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (kiPauseShp stShpHon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (KiShcrStrongPhasesQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXPhases (kiShcrBodyTB
  kiShcr_exactX_and_tB_post kiShcr_exactX_and_tB_pre kiShcr_exactX_cd_headline_le
  kiShcr_exactX_fin_headline_le kiShcr_exactX_init_headline_le kiShcr_exactX_res_tight_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag
  compQFit_of_queriesIn kiShcrFB kiShcrHB kiShcr_hw0 kiShcr_layoutOK_cd kiShcr_layoutOK_fin
  kiShcr_layoutOK_init kiShcr_layoutOK_post kiShcr_layoutOK_pre kiShcr_layoutOK_res
  pqAuthPrim_gsuppFiniteAll queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps LNLe RespLeaf
  ShcrCap kiShcrNBase kiShcrNTop kiShcr_fitsW_and_reach_cd kiShcr_fitsW_and_reach_fin
  kiShcr_fitsW_and_reach_init kiShcr_fitsW_and_reach_post kiShcr_fitsW_and_reach_pre
  kiShcr_fitsW_and_reach_res lnLe_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (ShcrRespFit
  kiShcr_pbSer_time_le kiShcr_rSer_time_le kiShcr_respFit_post kiShcr_respFit_pre
  kiShcr_respFit_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels canonKiShcrHNatRC2Of
  keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canon2_hp_le_hm
  canonKiShcrH_redGenOK2HT natCD_phaseOKG_and_touched_at natFin2_phaseOKG_and_touched_at
  natInit_phaseOKG_and_touched_at natPost_phaseOKG_and_touched_at natPre_phaseOKG_and_touched_at
  natRes_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon2Hp pqCanon2HpRes pqCanonDelta
  pqCanonHB pqCanonHm pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest keyIndNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (keyIndQ_ndesSlopeTD_le layW_bool
  layW_fin2Pair layW_keyIndQ layW_pbPair natCdPC natFin2PC natHandlePC natInitPC natPrePC natRC2
  natResPC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay bool_layEnc bool_layOK fin2PairLay
  fin2Pair_layEnc fin2Pair_layOK keyIndGame_decR_encode keyIndQLay keyIndQLay_noList
  keyIndQ_layEnc keyIndQ_layOK keyIndQ_valFitsW_of_fits keyIndRSer keyIndRSer_bits
  nativeWire_bytes_decodeOut pbPairLay pbPair_layEnc pbPair_layOK pbSer pbSer_bits unitSer
  unitSer_bits valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)

/-! ## 1. Two-Path Heap & `LNLe` Schedule for `canonKiShcrHR2` -/

set_option allowUnsafeReducibility true in
attribute [local semireducible] shcrKindStTy clampIn2

attribute [local irreducible] shcr1KeyKindInitC shcr1KeyKindHandlePreCH shcrKindChDoneC
  shcr1KeyKindResumeCH shcr1KeyKindHandlePostCH shcrKindFinishC

section ScheduleAndInvariants

/-- Strengthened `pqCanon2Hp ≤ pqCanonHm` ceiling for `canonKiShcrHR2` absorbing the `800M * mOn`
term of `shcrXR` alongside `shcrXF` (`1000M * mOn ≤ 500M * mOn * (mOn + 1)` for all `mOn : ℕ`). -/
theorem kiShcr_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    pqCanon2Hp w (keyIndNIO n) (canonKiShcrHR2 S b w hw0).init.cost
      (canonKiShcrHR2 S b w hw0).chDone.cost (canonKiShcrHR2 S b w hw0).resume.cost
      (canonKiShcrHR2 S b w hw0).finish.cost
      ((canonKeyIndHeadlineFuels S b n).shcrXF + 800000000 * keyIndKindCounts b 0)
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).shcr c0 c1 ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have hT := shcrKH_toAuth_inRange S b; have hSp := (canonKeyIndSplitOK S b).shcr
  have hTc : Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (AuthPTagInRange tightWidths) (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))) := by
    rw [pqPrimToAuthR2_clampIn2]; exact redQueriesIn2_clampIn2 _ _ hT
  have hi0 := cost_clampPhase1_le (shcrKeyInd1KeyKindAtomicProgH S b).init
  have hr0 := cost_clampPhase3_le (shcrKeyInd1KeyKindAtomicProgH S b).resume
  have hf0' := cost_clampPhase3_le (shcrKeyInd1KeyKindAtomicProgH S b).finish
  have hct1 : clampTypeCost (.prod (_root_.SignalPqxdh.Costed.PB 1568) (_root_.SignalPqxdh.Costed.PB 3168)) ≤ 10000 := by decide
  have hct2 : clampTypeCost (.prod (_root_.SignalPqxdh.Costed.PB 32) (_root_.SignalPqxdh.Costed.PB 1568)) ≤ 10000 := by decide
  have hm_quad : 1000000000 * keyIndKindCounts b 0 ≤ 500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) := by
    cases keyIndKindCounts b 0 with
    | zero => decide
    | succ k =>
      have h2 : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (k + 1) (by omega)
      calc 1000000000 * (k + 1) = 500000000 * (2 * (k + 1)) := by ring
        _ ≤ 500000000 * ((k + 1) * (k + 1 + 1)) := Nat.mul_le_mul_left _ h2
  refine canon2_hp_le_hm S b hw0 (keyIndNIO_ge_n n) hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; omega)
    (canonKeyIndSplitNums S b).shcr ?_ hSp.split_le
  dsimp only [canonKiShcrHR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
  have h1 := canonKiAuthPrimC_cost_le _ hTc.init; have h2 := canonKiAuthPrimC_cost_le _ hT.chDone
  have h3 := canonKiAuthPrimC_cost_le _ hTc.resume; have h4 := canonKiAuthPrimC_cost_le _ hTc.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuthPrimR2, mapQueryRed2, canonAuthPrimC, pqPrimToAuthR2, clampIn2] at h1 h2 h3 h4 ⊢; omega

/-- Per-kind heap step increment `Δ_kk` for `canonKiShcrHR2`. -/
@[expose] def kiShcrDelta (S : Setup) (b : QueryBudget) (n : ℕ) : Fin 2 → ℕ :=
  pqCanonDelta 8120 (keyIndKindCounts b 0) n 280 100 240050000 (canonKeyIndSplitNums S b).shcr

/-- Post-`init` heap pointer (`HB + (tDI + (35 * cInit + shcrXI))`). -/
@[expose] def kiShcrHpInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  kiShcrHB w n + ((canonKeyIndHeadlineFuels S b n).shcrTDI +
    (35 * (canonKiShcrHR2 S b w hw0).init.cost + (canonKeyIndHeadlineFuels S b n).shcrXI))

/-- Stage-1 / paused heap pointer after `c0` kind-0 and `c1` kind-1 queries. -/
@[expose] def kiShcrHp₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  kiShcrHpInit S b hw0 n + c0 * kiShcrDelta S b n 0 + c1 * kiShcrDelta S b n 1

/-- Post-`chDone` heap pointer (Stage-1 completion without pause). -/
@[expose] def kiShcrHpD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0) (keyIndKindCounts b 1) +
    ((canonKeyIndHeadlineFuels S b n).shcrTDC +
      (35 * (canonKiShcrHR2 S b w hw0).chDone.cost + (canonKeyIndHeadlineFuels S b n).shcrXC))

/-- Stage-2 heap pointer after `resume` and cumulative `c0` kind-0 and `c1` kind-1 queries. -/
@[expose] def kiShcrHp₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  kiShcrHpInit S b hw0 n +
    ((canonKeyIndHeadlineFuels S b n).shcrTDR +
      (35 * (canonKiShcrHR2 S b w hw0).resume.cost + (canonKeyIndHeadlineFuels S b n).shcrXR)) +
    c0 * kiShcrDelta S b n 0 + c1 * kiShcrDelta S b n 1

private theorem kiShcrHpD_add_fin_le_hm (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) :
    kiShcrHpD S b hw0 n + ((canonKeyIndHeadlineFuels S b n).shcrTDF +
      (35 * (canonKiShcrHR2 S b w hw0).finish.cost + (canonKeyIndHeadlineFuels S b n).shcrXF)) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  refine le_trans ?_ (kiShcr_hp_le_hm S b (n := n) hw0 hq192 le_rfl le_rfl)
  dsimp only [kiShcrHpD, kiShcrHp₁, kiShcrHpInit, kiShcrDelta, pqCanon2Hp, pqCanon2HpRes,
    canonKeyIndHeadlineFuels, canonKeyIndNatFuels]
  rw [show kiShcrHB w n = pqCanonHB w (keyIndNIO n) from rfl]; omega

private theorem kiShcrHp₁_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    kiShcrHp₁ S b hw0 n c0 c1 ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have := Nat.mul_le_mul_right (kiShcrDelta S b n 0) hc0; have := Nat.mul_le_mul_right (kiShcrDelta S b n 1) hc1
  have hD := kiShcrHpD_add_fin_le_hm S b (n := n) hw0 hq192; dsimp only [kiShcrHpD, kiShcrHp₁] at hD ⊢; omega

private theorem kiShcrHp₂_add_fin_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    kiShcrHp₂ S b hw0 n c0 c1 + ((canonKeyIndHeadlineFuels S b n).shcrTDF +
      (35 * (canonKiShcrHR2 S b w hw0).finish.cost + (canonKeyIndHeadlineFuels S b n).shcrXF)) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  refine le_trans ?_ (kiShcr_hp_le_hm S b (n := n) hw0 hq192 hc0 hc1)
  dsimp only [kiShcrHp₂, kiShcrHpInit, kiShcrDelta, pqCanon2Hp, pqCanon2HpRes,
    canonKeyIndHeadlineFuels, canonKeyIndNatFuels]
  rw [show kiShcrHB w n = pqCanonHB w (keyIndNIO n) from rfl]; omega

/-- Stage-1 `NatInvAt` snapshot invariant for `canonKiShcrHR2`. -/
@[expose] def kiShcrInv₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n _k : ℕ)
    (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (kiShcrHB w n) (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) (canonKiShcrHR2 S b w hw0).σ snap s

/-- Stage-1 DSL reachability invariant for `canonKiShcrHR2`. -/
@[expose] def kiShcrReach₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  k ≤ b.q_total ∧ rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  LeafAll ShcrCap shcrKindStTy s ∧ LNLe (kiShcrNBase S b + 3000 * (b.q_total - k + 1)) shcrKindStTy s

/-- Post-`chDone` `NatInvAt` snapshot invariant for `canonKiShcrHR2`. -/
@[expose] def kiShcrInvD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (_c : Bool) (snap : RAMSnapshot numRegs) (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  NatInvAt w sEnc (kiShcrHB w n) (kiShcrHpD S b hw0 n)
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) (canonKiShcrHR2 S b w hw0).σ snap s

/-- Post-`chDone` DSL reachability invariant for `canonKiShcrHR2`. -/
@[expose] def kiShcrReachD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (_c : Bool) (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  LeafAll ShcrCap shcrKindStTy s ∧ LNLe (kiShcrNBase S b + 3000 * (b.q_total + 1)) shcrKindStTy s

/-- Paused `NatInvAt` snapshot invariant on `.prod π σ` for `canonKiShcrHR2`. -/
@[expose] def kiShcrInvP (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (rem : Fin 2 → ℕ) (_t : KeyIndQuery S) (snap : RAMSnapshot numRegs)
    (pv : (canonKiShcrHR2 S b w hw0).π.denote) (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (kiShcrHB w n) (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) (.prod (canonKiShcrHR2 S b w hw0).π (canonKiShcrHR2 S b w hw0).σ) snap (pv, s)

/-- Paused DSL reachability invariant for `canonKiShcrHR2` (carrying `1 ≤ keyIndKindCounts b 0`,
witnessed because `handlePre` only pauses on online kind `0`). -/
@[expose] def kiShcrReachP (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (rem : Fin 2 → ℕ) (_t : KeyIndQuery S)
    (pv : (canonKiShcrHR2 S b w hw0).π.denote) (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  1 ≤ keyIndKindCounts b 0 ∧ rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  LeafAll ShcrCap shcrKindStTy s ∧ LNLe (kiShcrNBase S b + 3000 * (b.q_total + 1)) shcrKindStTy s ∧
  LeafAll ShcrCap (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv ∧
  LNLe (kiShcrNBase S b + 3000 * (b.q_total + 1)) (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv

/-- Stage-2 `NatInvAt` snapshot invariant for `canonKiShcrHR2`. -/
@[expose] def kiShcrInv₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (x₂ : Bytes × Bytes) (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n ∧
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (kiShcrHB w n) (kiShcrHp₂ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) (canonKiShcrHR2 S b w hw0).σ snap s

/-- Stage-2 DSL reachability invariant for `canonKiShcrHR2`. -/
@[expose] def kiShcrReach₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (_x₂ : Bytes × Bytes) (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonKiShcrHR2 S b w hw0).σ.denote) : Prop :=
  k ≤ b.q_total ∧ rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  LeafAll ShcrCap shcrKindStTy s ∧ LNLe (kiShcrNBase S b + 3000 * (2 * b.q_total - k + 2)) shcrKindStTy s

end ScheduleAndInvariants

/-! ## 2. Native Input/Codec Helpers & All 7 Per-Phase `PhaseOKG ∧ (touched < B)` Closers -/

section PhaseClosers

private abbrev kiStepTD (n : ℕ) : ℕ := 70 * (n + 1) + 17600000
private abbrev kiStepTS : ℕ := 110000000

private def sentinelDecBytes (bs : List Bool) : Bytes :=
  match BitCodec.decode (α := Bytes) bs with | some (x, _) => x | none => List.replicate 116509 0

private theorem sentinelDecBytes_encode (x : Bytes) : sentinelDecBytes (BitCodec.encode x) = x := by
  unfold sentinelDecBytes; have h := lawful_bytes x []; rw [List.append_nil] at h; rw [h]

private theorem sentinelDecBytes_decode_some {bs : List Bool} {c : Bytes}
    (hdec : sentinelDecBytes bs = c) (hlen : c.length ≤ 116508) :
    ∃ c' tail, BitCodec.decode (α := Bytes) bs = some (c', tail) := by
  unfold sentinelDecBytes at hdec
  cases hd : BitCodec.decode (α := Bytes) bs with
  | none => rw [hd] at hdec; have := congrArg List.length hdec; rw [List.length_replicate] at this; omega
  | some p => exact ⟨p.1, p.2, rfl⟩

private theorem kiShcr_inOK_of_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (bs : List Bool) (hbs : bs.length ≤ keyIndNIO n + 1) :
    InOK w (kiShcrHB w n) bs := by
  have hw0 := kiShcr_hw0 h.hw64; have hw64 := h.hw64
  have hfitMax : Fits w (keyIndNIO n + 1) := fits_of_ramWidthOK h.widthOK (v := keyIndNIO n + 1) (by
    have hmul : 2 * (keyIndNIO n + 1) ≤ (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul (by omega) (by omega)
    omega)
  refine ⟨fits_mono hbs hfitMax, ?_⟩; rw [packBits_length hw0]
  have hwf : wordsFor w bs.length ≤ wordsFor w (keyIndNIO n) + 1 := by
    have hdiv : (bs.length + w - 1) / w ≤ ((keyIndNIO n + w - 1) + w) / w := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hw0] at hdiv; simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte]; exact hdiv
  dsimp only [kiShcrHB, kiShcrFB]; omega

private theorem kiShcr_lay_ndesSlopeTD_le {t : Ty pqAtomicSig} (L : Lay t) {w n len : ℕ}
    (hw192 : w ≤ 192) (hs : laySlope L + 2 ≤ 70) (hc : layConst L ≤ 5000) (hlen : len ≤ keyIndNIO n + 1) :
    ndesSlopeTD L w len ≤ 70 * (keyIndNIO n + 1) + 30000 := by
  have := Nat.mul_le_mul hs hlen; unfold ndesSlopeTD; omega

private theorem kiShcr_ndesSlopeTD_step_le (S : Setup) {w n : ℕ} (hw192 : w ≤ 192)
    (t : KeyIndQuery S) (hq_io : ((keyIndGame S).encQ t).length ≤ keyIndNIO n) :
    ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ kiStepTD n := by
  change ndesSlopeTD (keyIndQLay S) w (BitCodec.encode t).length ≤ kiStepTD n
  have hd := keyIndQ_ndesSlopeTD_le S (w := w) (n := keyIndNIO n) t hq_io; unfold keyIndNIO at hd; unfold kiStepTD; omega

private theorem kiShcr_compXB_phase {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ u) :
    CompXB (I := kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) cm
      (exactX (I := kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w hw0 keyIndAnsCap) cm) :=
  compXB_exactX (I := kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
    (pqECNatAuthPrim w hw0 keyIndAnsCap) (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) keyIndAnsCap) cm

private theorem natPrePC_compilePhase_eq {w : ℕ} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (kiPrJ w hw0))
    (FB room xMax tD₁ tS₁ tD₂ tS₂ : ℕ) {Qt Rt Ct π σ : Ty pqAtomicSig} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (rSer : NSerI w sEnc regLen Rt [true]) (chSer : NSerI w sEnc regLen Ct [true])
    (cm : Comp pqAtomicOps (kiPrJ w hw0) [σ, Qt] (.sum (.prod Rt σ) (.prod Ct (.prod π σ)))) :
    compilePhase w E EC (natPrePC hw0 FB room xMax (compLen E EC cm) tD₁ tS₁ LQ hLQ rSer chSer 3) cm =
      compilePhase w E EC (natPrePC hw0 FB room xMax (compLen E EC cm) tD₂ tS₂ LQ hLQ rSer chSer 3) cm := rfl

private theorem natHandlePC_compilePhase_eq {w : ℕ} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (kiPrJ w hw0))
    (FB room xMax tD₁ tS₁ tD₂ tS₂ : ℕ) {Qt Rt σ : Ty pqAtomicSig} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (SR : NSerI w sEnc regLen Rt []) (cm : Comp pqAtomicOps (kiPrJ w hw0) [σ, Qt] (.prod Rt σ)) :
    compilePhase w E EC (natHandlePC hw0 FB room xMax (compLen E EC cm) tD₁ tS₁ LQ hLQ SR 3) cm =
      compilePhase w E EC (natHandlePC hw0 FB room xMax (compLen E EC cm) tD₂ tS₂ LQ hLQ SR 3) cm := rfl

private theorem snap_touched_lt_max (C : ℕ) (snap : RAMSnapshot numRegs) :
    ∀ a ∈ snap.touched, a < max C (snap.touched.sup id + 1) :=
  fun _ ha => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)

private theorem kiShcr_delta_step_le (S : Setup) (b : QueryBudget) (n : ℕ) (kk : Fin 2) (tB : ℕ)
    (htB : tB ≤ kiShcrBodyTB S b kk) : kiStepTD n + tB + 2 ≤ kiShcrDelta S b n kk := by
  rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
  · simp only [kiShcrBodyTB, Fin.val_zero, ↓reduceIte] at htB; dsimp only [kiShcrDelta, pqCanonDelta, kiStepTD]
    generalize 8120 * (canonKeyIndSplitNums S b).shcr.cOn = K0 at htB ⊢; generalize keyIndKindCounts b 0 = m0 at htB ⊢; omega
  · simp only [kiShcrBodyTB, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at htB; dsimp only [kiShcrDelta, pqCanonDelta, kiStepTD]
    generalize 8120 * (canonKeyIndSplitNums S b).shcr.cOff = K1 at htB ⊢; omega

private theorem kiShcr_stepFuel_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n tB : ℕ) (t : KeyIndQuery S) (kk : Fin 2) (hkind : (keyIndGame S).kind t = kk.val) (isPre : Bool)
    (ht1 : tB ≤ 35 * (if isPre then (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).handlePre.cost
        else (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).handlePost.cost) +
      (if isPre then (canonKeyIndHeadlineFuels S b n).shcrXP else (canonKeyIndHeadlineFuels S b n).shcrXO))
    (ht2 : tB ≤ kiShcrBodyTB S b kk) :
    let F := canonKeyIndHeadlineFuels S b n; let rc := canonKiShcrHNatRC2Of S b hw n F
    let Rd := canonKiShcrHR2 S b w (kiShcr_hw0 hw)
    (kiStepTD n + 5) + tB + ((if isPre then 15 else 7) + (2 + 2 * kiStepTS)) + 1 ≤
      if isPre then stepFuel w (phaseFuel 35 rc.pre Rd.handlePre) F.shcrKsPre (keyIndGame S) t
      else stepFuel w (phaseFuel 35 rc.post Rd.handlePost) F.shcrKsPost (keyIndGame S) t := by
  cases isPre <;> (
    simp only [↓reduceIte, Bool.false_eq_true] at ht1 ⊢
    dsimp only [canonKeyIndHeadlineFuels, canonKeyIndNatFuels, pqCanonKindList]
    simp only [stepFuel, hkind]
    refine le_min ?_ ?_
    · dsimp only [phaseFuel, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, canonKiShcrHNatRC2Of,
        canonKiShcrHNatRC2, natRC2, natPrePC, natHandlePC, kiStepTD, kiStepTS] at ht1 ⊢; omega
    · rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
      · simp only [kiShcrBodyTB, Fin.val_zero, ↓reduceIte] at ht2
        simp only [Fin.val_zero, List.getD, List.getElem?_cons_zero, Option.getD_some]
        dsimp only [kiStepTD, kiStepTS]
        generalize 8120 * (canonKeyIndSplitNums S b).shcr.cOn = K0 at ht2 ⊢
        generalize keyIndKindCounts b 0 = m0 at ht2 ⊢; omega
      · simp only [kiShcrBodyTB, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at ht2
        simp only [Fin.val_one, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        dsimp only [kiStepTD, kiStepTS]
        generalize 8120 * (canonKeyIndSplitNums S b).shcr.cOff = K1 at ht2 ⊢; omega)

private theorem rem_update_props (b : QueryBudget) (rem : Fin 2 → ℕ) (kk : Fin 2)
    (hrem : 0 < rem kk) (hr0 : rem 0 ≤ keyIndKindCounts b 0) (hr1 : rem 1 ≤ keyIndKindCounts b 1) :
    let rem' := Function.update rem kk (rem kk - 1)
    rem' 0 ≤ keyIndKindCounts b 0 ∧ rem' 1 ≤ keyIndKindCounts b 1 ∧
    (∀ S {w : ℕ} (hw0 : 0 < w) n tB, tB ≤ kiShcrBodyTB S b kk →
      kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) + (kiStepTD n + tB + 2) ≤
      kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1)) ∧
    (∀ S {w : ℕ} (hw0 : 0 < w) n tB, tB ≤ kiShcrBodyTB S b kk →
      kiShcrHp₂ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) + (kiStepTD n + tB) ≤
      kiShcrHp₂ S b hw0 n (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1)) := by
  dsimp only
  rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
  · have hu0 := Function.update_self (0 : Fin 2) (rem 0 - 1) rem
    have hu1 := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) (rem 0 - 1) rem
    have hs0 : keyIndKindCounts b 0 - Function.update rem 0 (rem 0 - 1) 0 = (keyIndKindCounts b 0 - rem 0) + 1 := by rw [hu0]; omega
    refine ⟨by rw [hu0]; omega, by rw [hu1]; exact hr1, fun S w hw0 n tB htB => ?_, fun S w hw0 n tB htB => ?_⟩
    · have := kiShcr_delta_step_le S b n 0 tB htB; rw [hs0, hu1]; dsimp only [kiShcrHp₁]; rw [Nat.add_mul, Nat.one_mul]; omega
    · have := kiShcr_delta_step_le S b n 0 tB htB; rw [hs0, hu1]; dsimp only [kiShcrHp₂]
      generalize kiShcrHpInit S b hw0 n + ((canonKeyIndHeadlineFuels S b n).shcrTDR + (35 * (canonKiShcrHR2 S b w hw0).resume.cost + (canonKeyIndHeadlineFuels S b n).shcrXR)) = B0
      rw [Nat.add_mul, Nat.one_mul]; omega
  · have hu1 := Function.update_self (1 : Fin 2) (rem 1 - 1) rem
    have hu0 := Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) (rem 1 - 1) rem
    have hs1 : keyIndKindCounts b 1 - Function.update rem 1 (rem 1 - 1) 1 = (keyIndKindCounts b 1 - rem 1) + 1 := by rw [hu1]; omega
    refine ⟨by rw [hu0]; exact hr0, by rw [hu1]; omega, fun S w hw0 n tB htB => ?_, fun S w hw0 n tB htB => ?_⟩
    · have := kiShcr_delta_step_le S b n 1 tB htB; rw [hu0, hs1]; dsimp only [kiShcrHp₁]; rw [Nat.add_mul, Nat.one_mul]; omega
    · have := kiShcr_delta_step_le S b n 1 tB htB; rw [hu0, hs1]; dsimp only [kiShcrHp₂]
      generalize kiShcrHpInit S b hw0 n + ((canonKeyIndHeadlineFuels S b n).shcrTDR + (35 * (canonKiShcrHR2 S b w hw0).resume.cost + (canonKeyIndHeadlineFuels S b n).shcrXR)) = B0
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem redGenOK2HT_cast_hw0 (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) :
    @RedGenOK2HT _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      _ _ _ _ _ _ _ _ _ 35 w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) (canonKiShcrHR2 S b w hw0) := by
  have aux : ∀ (h1 h2 : 0 < w),
      @RedGenOK2HT _ _ _ _ (reSampI pqAuthPrimIface (pqBaseSampFn w h1))
        ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w h1)).domCodec
        ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w h1)).pairCodec
        _ _ _ _ _ _ _ _ _ 35 w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w h1 keyIndAnsCap) (canonKiShcrHR2 S b w h1) →
      @RedGenOK2HT _ _ _ _ (kiPrJ w h2) (kiPrWS w h2).domCodec (kiPrWS w h2).pairCodec
        _ _ _ _ _ _ _ _ _ 35 w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w h2 keyIndAnsCap) (canonKiShcrHR2 S b w h2) := by
    intro h1 h2 hg; cases Subsingleton.elim h1 h2; exact hg
  exact aux _ hw0 (canonKiShcrH_redGenOK2HT S b hw64 hw192)

section Arm2TSpec

private theorem canonKiShcrHNatRC2Of_eq (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (hw0 : 0 < w) (hw8 : 8 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    canonKiShcrHNatRC2Of S b hw n F =
      natRC2 hw0 (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) (canonKiShcrHR2 S b w hw0)
        (kiShcrFB w n) (kiShcrHB w n)
        F.shcrXI F.shcrXP F.shcrXC F.shcrXR F.shcrXO F.shcrXF
        F.shcrTDI F.shcrTSI F.shcrTDP F.shcrTSP F.shcrTDC F.shcrTSC
        F.shcrTDR F.shcrTSR F.shcrTDO F.shcrTSO F.shcrTDF F.shcrTSF
        (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168) (unitSer w [])
        (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [true]) (pbSer w 1568 [true])
        boolLay (layW_bool w) (pbSer w 1568 [])
        (pbPairLay 32 1568) (layW_pbPair hw8 32 1568) (keyIndRSer w [])
        (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair hw8 32 1568)) (pbSer w 1568 []) 3 := rfl

attribute [local irreducible] canonKiShcrHR2

private theorem kiShcr_arm2T_specs (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := kiShcr_hw0 hw; let hw8 : 8 ≤ w := by omega
    let F := canonKeyIndHeadlineFuels S b n; let Rd := canonKiShcrHR2 S b w hw0
    let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
    let T := arm2T 35 w (pqEMF w) EC Rd (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost
    let pcI := natInitPC hw0 (kiShcrFB w n) (kiShcrHB w n) (compReq (pqEMF w) EC Rd.init) F.shcrXI (compLen (pqEMF w) EC Rd.init) F.shcrTDI F.shcrTSI (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168) (unitSer w []) 3
    let pcC := natCdPC hw0 (kiShcrFB w n) (compReq (pqEMF w) EC Rd.chDone) F.shcrXC (compLen (pqEMF w) EC Rd.chDone) F.shcrTDC F.shcrTSC boolLay (layW_bool w) (pbSer w 1568 []) 3
    let pcF := natFin2PC hw0 (kiShcrFB w n) (compReq (pqEMF w) EC Rd.finish) F.shcrXF (compLen (pqEMF w) EC Rd.finish) F.shcrTDF F.shcrTSF (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair hw8 32 1568)) (pbSer w 1568 []) 3
    let pcR := natResPC hw0 (kiShcrFB w n) (compReq (pqEMF w) EC Rd.resume) F.shcrXR (compLen (pqEMF w) EC Rd.resume) F.shcrTDR F.shcrTSR (pbPairLay 32 1568) (layW_pbPair hw8 32 1568) (keyIndRSer w []) 3
    let pcP := natPrePC hw0 (kiShcrFB w n) (compReq (pqEMF w) EC Rd.handlePre) F.shcrXP (compLen (pqEMF w) EC Rd.handlePre) F.shcrTDP F.shcrTSP (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [true]) (pbSer w 1568 [true]) 3
    let pcO := natHandlePC hw0 (kiShcrFB w n) (compReq (pqEMF w) EC Rd.handlePost) F.shcrXO (compLen (pqEMF w) EC Rd.handlePost) F.shcrTDO F.shcrTSO (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w []) 3
    (T.initP = compilePhase w (pqEMF w) EC pcI Rd.init ∧ T.tInit = pcI.tPre + (35 * Rd.init.cost + F.shcrXI) + pcI.tSuf + 1) ∧
    (T.chDoneP = compilePhase w (pqEMF w) EC pcC Rd.chDone ∧ T.tCD = pcC.tPre + (35 * Rd.chDone.cost + F.shcrXC) + pcC.tSuf + 1) ∧
    (T.finishP = compilePhase w (pqEMF w) EC pcF Rd.finish ∧ T.tFin = pcF.tPre + (35 * Rd.finish.cost + F.shcrXF) + pcF.tSuf + 1) ∧
    (T.resumeP = compilePhase w (pqEMF w) EC pcR Rd.resume ∧ T.tRes = pcR.tPre + (35 * Rd.resume.cost + F.shcrXR) + pcR.tSuf + 1) ∧
    (T.handlePreP = compilePhase w (pqEMF w) EC pcP Rd.handlePre ∧ T.tPre = phaseFuel 35 pcP Rd.handlePre ∧ T.tPreK = F.shcrKsPre ∧ (canonKiShcrHNatRC2Of S b hw n F).pre = pcP) ∧
    (T.handlePostP = compilePhase w (pqEMF w) EC pcO Rd.handlePost ∧ T.tPost = phaseFuel 35 pcO Rd.handlePost ∧ T.tPostK = F.shcrKsPost ∧ (canonKiShcrHNatRC2Of S b hw n F).post = pcO) := by
  dsimp only; rw [canonKiShcrHNatRC2Of_eq S b hw (kiShcr_hw0 hw) (by omega) n (canonKeyIndHeadlineFuels S b n)]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

end Arm2TSpec

set_option linter.style.haveILetI false in
/-- **1/7 (`init`): `PhaseOKG ∧ (touched < canonSpace)`** for `canonKiShcrHR2`. -/
private theorem kiShcr_init_both {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (x : Bytes × Bytes)
    (hx : ((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ keyIndNIO n) :
    let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b h.hw64 n F) F.shcrKsPre F.shcrKsPost
    @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode x)
      _ _ (canonKiShcrHR2 S b w hw0).init (.cons x .nil) _ id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × (canonKiShcrHR2 S b w hw0).σ.denote) =>
        (shcrWire (keyIndGame S)).cAIn.decodeOut p.1 = q.1 ∧ kiShcrInv₁ S b hw0 n b.q_total (keyIndKindCounts b) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
          _ w RAMMacros.none T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b b.q_ro (keyIndNIO n)) := by
  let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
  let Rd := canonKiShcrHR2 S b w hw0; let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
  let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hT := (kiShcr_arm2T_specs S b h.hw64 n).1; dsimp only at hT ⊢; rw [hT.1, hT.2]
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK
  have hin := kiShcr_inOK_of_le h ((shcrWire (keyIndGame S)).cIn₁.encode x) (hx.trans (Nat.le_succ _))
  have htS_le : F.shcrTSI ≤ pqCanonTSMax (keyIndNIO n) := by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, pqCanonTSMax]; omega
  have hHp0 : kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - keyIndKindCounts b 0) (keyIndKindCounts b 1 - keyIndKindCounts b 1) = kiShcrHpInit S b hw0 n := by
    rw [Nat.sub_self, Nat.sub_self]; dsimp only [kiShcrHp₁]; omega
  have hHm := kiShcrHp₁_le_hm S b (n := n) hw0 hq192
    (Nat.sub_le (keyIndKindCounts b 0) (keyIndKindCounts b 0)) (Nat.sub_le (keyIndKindCounts b 1) (keyIndKindCounts b 1))
  rw [hHp0] at hHm
  have hboth := natInit_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := canonSpace S b b.q_ro (keyIndNIO n))
    hw0 RAMMacros.none sEnc Ans (pqEMF w) EC (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC Rd.init)
    (kiShcrHpInit S b hw0 n) (pqCanonHm S b b.q_ro (keyIndNIO n) n) F.shcrXI (35 * Rd.init.cost + F.shcrXI)
    F.shcrTDI F.shcrTSI _ (pqCanonHm_add_ts_le S b htS_le)
    (pbPairLay 1568 3168) (layW_pbPair (by have := h.hw64; omega) 1568 3168) rfl (unitSer w []) (unitSer_t w [])
    Rd.init ((redGenOK2HT_cast_hw0 S b h.hw64 h.hw192 hw0).init (kiShcr_compXB_phase hw0 Rd.init)) le_rfl
    (shcrWire (keyIndGame S)).cAIn.decodeOut (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.widthOK)
    (kiShcr_layoutOK_init S b h.hw64 n) le_rfl hHm ((shcrWire (keyIndGame S)).cIn₁.encode x) hin
    (pbPair_layEnc 1568 3168 x).symm (pbPair_layOK 1568 3168 x)
    (valFitsW_of_noNatList sEnc (pbPairLay 1568 3168) rfl x (by rw [pbPair_layEnc]; exact hin.1))
    (kiShcr_lay_ndesSlopeTD_le (pbPairLay 1568 3168) h.hw192 (by decide) (by decide) (hx.trans (Nat.le_succ _)))
    (fun a => unitSer_tS_le w a) (fun a => by rw [unitSer_bits])
    (Nat.add_le_add_left (kiShcr_exactX_init_headline_le h.hw64 hx) _) le_rfl (kiShcr_fitsW_and_reach_init h hw0 hx).1
  exact ⟨phaseOKG_rel_mono (fun _ _ ⟨hd, hN⟩ => ⟨hd, le_rfl, le_rfl, by rwa [hHp0]⟩) hboth.1, hboth.2⟩

set_option linter.style.haveILetI false in
/-- **2/7 (`chDone` generic decoder): `PhaseOKG ∧ (touched < B)`** for `canonKiShcrHR2`. -/
private theorem kiShcr_cd_gen {S : Setup} {b : QueryBudget} {w n B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (dec : List Bool → Bytes) (hOut : ∀ c', c'.length ≤ 116508 → dec ((pbSer w 1568 []).bits c') = c')
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).σ.denote)
    (hInv : kiShcrInv₁ S b (kiShcr_hw0 h.hw64) n k rem snap s) (hRch : kiShcrReach₁ S b (kiShcr_hw0 h.hw64) k rem s)
    (htch0 : ∀ a ∈ snap.touched, a < B) (c : Bool) :
    let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b h.hw64 n F) F.shcrKsPre F.shcrKsPost
    @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      T.chDoneP T.tCD snap ((shcrWire (keyIndGame S)).cAOut.encode c)
      _ _ (canonKiShcrHR2 S b w hw0).chDone (.cons s (.cons c .nil)) _ id
      (fun (p : List Bool × RAMSnapshot numRegs) (c' : Bytes) => dec p.1 = c' ∧ kiShcrInvD S b hw0 n c p.2 s) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
          _ w RAMMacros.none T.chDoneP T.tCD snap ((shcrWire (keyIndGame S)).cAOut.encode c)) →
      ∀ a ∈ c_end.touched, a < B) := by
  let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
  let Rd := canonKiShcrHR2 S b w hw0; let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
  let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hT := (kiShcr_arm2T_specs S b h.hw64 n).2.1; dsimp only at hT ⊢; rw [hT.1, hT.2]
  obtain ⟨_, _, hNInv⟩ := hInv; obtain ⟨hk, _, _, hsSc, hsLN⟩ := hRch
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK
  obtain ⟨hfits, hlen⟩ := kiShcr_fitsW_and_reach_cd h hw0 (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hsSc hsLN c
  have hcLen : ((shcrWire (keyIndGame S)).cAOut.encode c).length = 1 := by cases c <;> rfl
  have hin := kiShcr_inOK_of_le h ((shcrWire (keyIndGame S)).cAOut.encode c) (by rw [hcLen]; exact Nat.le_add_left 1 (keyIndNIO n))
  have htS_le : F.shcrTSC ≤ pqCanonTSMax (keyIndNIO n) := by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, pqCanonTSMax]; omega
  have hStepCD : kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
      (F.shcrTDC + (35 * Rd.chDone.cost + F.shcrXC)) ≤ kiShcrHpD S b hw0 n := by
    have := Nat.mul_le_mul_right (kiShcrDelta S b n 0) (Nat.sub_le (keyIndKindCounts b 0) (rem 0))
    have := Nat.mul_le_mul_right (kiShcrDelta S b n 1) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
    dsimp only [kiShcrHpD, kiShcrHp₁]; generalize F.shcrTDC + (35 * Rd.chDone.cost + F.shcrXC) = C; omega
  exact natCD_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B) hw0 RAMMacros.none sEnc Ans (pqEMF w) EC
    (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC Rd.chDone)
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1)) (kiShcrHpD S b hw0 n)
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) F.shcrXC (35 * Rd.chDone.cost + F.shcrXC) F.shcrTDC F.shcrTSC _
    ((pqCanonHm_add_ts_le S b htS_le).trans hB) boolLay (layW_bool w) rfl (pbSer w 1568 []) (pbSer_t w 1568 [])
    Rd.chDone ((redGenOK2HT_cast_hw0 S b h.hw64 h.hw192 hw0).chDone (kiShcr_compXB_phase hw0 Rd.chDone)) le_rfl
    dec (fun c' => c'.length ≤ 116508) hlen (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.widthOK)
    (kiShcr_layoutOK_cd S b h.hw64 n) hStepCD (le_trans (Nat.le_add_right _ _) (kiShcrHpD_add_fin_le_hm S b hw0 hq192))
    (fun _ hc' => (kiShcr_pbSer_time_le w hc').2.trans (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; omega))
    hOut snap htch0 hNInv ((shcrWire (keyIndGame S)).cAOut.encode c) hin (bool_layEnc c).symm (bool_layOK c)
    (valFitsW_of_noNatList sEnc boolLay rfl c (by rw [bool_layEnc]; exact hin.1))
    (by rw [hcLen]; have := h.hw192; have : laySlope boolLay + 2 ≤ 20 := (by decide); have : layConst boolLay ≤ 500 := (by decide)
        dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, ndesSlopeTD]; omega)
    (Nat.add_le_add_left (kiShcr_exactX_cd_headline_le h.hw64 s c) _) le_rfl hfits

set_option linter.style.haveILetI false in
/-- **3–4/7 (`finish` generic decoder): `PhaseOKG ∧ (touched < B)`** for `canonKiShcrHR2`. -/
private theorem kiShcr_fin_gen {S : Setup} {b : QueryBudget} {w n N hp_cur B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (dec : List Bool → Bytes) (hOut : ∀ o, o.length ≤ 116508 → dec ((pbSer w 1568 []).bits o) = o)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b)
    (hΔ : hp_cur + ((canonKeyIndHeadlineFuels S b n).shcrTDF +
      (35 * (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).finish.cost + (canonKeyIndHeadlineFuels S b n).shcrXF)) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n)
    (c : Bool) (snap : RAMSnapshot numRegs) (s : (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).σ.denote)
    (hNInv : NatInvAt w sEnc (kiShcrHB w n) hp_cur (pqCanonHm S b b.q_ro (keyIndNIO n) n) (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).σ snap s)
    (hsSc : LeafAll ShcrCap shcrKindStTy s) (hsLN : LNLe N shcrKindStTy s) (htch0 : ∀ a ∈ snap.touched, a < B)
    (x₂ : Bytes × Bytes) (hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n) :
    let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b h.hw64 n F) F.shcrKsPre F.shcrKsPost
    @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      T.finishP T.tFin snap ((shcrWire (keyIndGame S)).cAOut.encode c ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)
      _ _ (canonKiShcrHR2 S b w hw0).finish (.cons s (.cons c (.cons x₂ .nil))) _ id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) => dec p.1 = o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
          _ w RAMMacros.none T.finishP T.tFin snap ((shcrWire (keyIndGame S)).cAOut.encode c ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)) →
      ∀ a ∈ c_end.touched, a < B) := by
  let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
  let Rd := canonKiShcrHR2 S b w hw0; let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
  let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hT := (kiShcr_arm2T_specs S b h.hw64 n).2.2.1; dsimp only at hT ⊢; rw [hT.1, hT.2]
  obtain ⟨hfits, hlen⟩ := kiShcr_fitsW_and_reach_fin h hw0 hN0 hNT hsSc hsLN c hx₂
  let bs := (shcrWire (keyIndGame S)).cAOut.encode c ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂
  have hbsLen : bs.length ≤ keyIndNIO n + 1 := by
    dsimp only [bs]; rw [List.length_append, show ((shcrWire (keyIndGame S)).cAOut.encode c).length = 1 by cases c <;> rfl, Nat.add_comm]
    exact Nat.add_le_add_right hx₂ 1
  have hin := kiShcr_inOK_of_le h bs hbsLen
  have hbyEnc : bs = layEnc sEnc (fin2PairLay (pbPairLay 32 1568)) (c, x₂) := by rw [fin2Pair_layEnc, pbPair_layEnc]; rfl
  have htS_le : F.shcrTSF ≤ pqCanonTSMax (keyIndNIO n) := by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, pqCanonTSMax]; omega
  exact natFin2_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B) hw0 RAMMacros.none sEnc Ans (pqEMF w) EC
    (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC Rd.finish) hp_cur (pqCanonHm S b b.q_ro (keyIndNIO n) n)
    F.shcrXF (35 * Rd.finish.cost + F.shcrXF) F.shcrTDF F.shcrTSF _ ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair (by have := h.hw64; omega) 32 1568)) rfl
    (pbSer w 1568 []) (pbSer_t w 1568 []) Rd.finish
    ((redGenOK2HT_cast_hw0 S b h.hw64 h.hw192 hw0).finish (kiShcr_compXB_phase hw0 Rd.finish)) le_rfl
    dec (fun o => o.length ≤ 116508) hlen (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.widthOK)
    (kiShcr_layoutOK_fin S b h.hw64 n) (by decide) hΔ
    (fun _ ho => (kiShcr_pbSer_time_le w ho).2.trans (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; omega))
    hOut snap htch0 hNInv bs hin hbyEnc (fin2Pair_layOK (pbPairLay 32 1568) (pbPair_layOK 32 1568 x₂))
    (valFitsW_of_noNatList sEnc (fin2PairLay (pbPairLay 32 1568)) rfl (c, x₂) (by rw [← hbyEnc]; exact hin.1))
    (kiShcr_lay_ndesSlopeTD_le (fin2PairLay (pbPairLay 32 1568)) h.hw192 (by decide) (by decide) hbsLen)
    (Nat.add_le_add_left (kiShcr_exactX_fin_headline_le h hsSc c hx₂) _) le_rfl hfits

set_option linter.style.haveILetI false in
/-- **5/7 (`resume` generic decoder): `PhaseOKG ∧ (touched < B)`** for `canonKiShcrHR2`. -/
private theorem kiShcr_res_gen {S : Setup} {b : QueryBudget} {w n B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (rem : Fin 2 → ℕ) (t : KeyIndQuery S) {β : Type} (rd : ((pqKeyIndCodec S).R).denote → β) (dec : List Bool → β)
    (hOut : ∀ r, ShcrRespFit r → dec ((keyIndRSer w []).bits r) = rd r) (snap : RAMSnapshot numRegs)
    (pv : (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).π.denote) (s : (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).σ.denote)
    (hInv : kiShcrInvP S b (kiShcr_hw0 h.hw64) n rem t snap pv s) (hRch : kiShcrReachP S b (kiShcr_hw0 h.hw64) rem t pv s)
    (htch0 : ∀ a ∈ snap.touched, a < B) (x₂ : Bytes × Bytes) (hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n) :
    let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b h.hw64 n F) F.shcrKsPre F.shcrKsPost
    @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      T.resumeP T.tRes snap ((shcrWire (keyIndGame S)).cIn₂.encode x₂)
      _ _ (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) _ (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : β × (canonKiShcrHR2 S b w hw0).σ.denote) =>
        dec p.1 = q.1 ∧ kiShcrInv₂ S b hw0 n x₂ b.q_total rem p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
          _ w RAMMacros.none T.resumeP T.tRes snap ((shcrWire (keyIndGame S)).cIn₂.encode x₂)) →
      ∀ a ∈ c_end.touched, a < B) := by
  let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
  let Rd := canonKiShcrHR2 S b w hw0; let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
  let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hT := (kiShcr_arm2T_specs S b h.hw64 n).2.2.2.1; dsimp only at hT ⊢; rw [hT.1, hT.2]
  obtain ⟨hr0, hr1, hNInv⟩ := hInv; obtain ⟨hmOn1, _, _, hsSc, hsLN, hpSc, hpLN⟩ := hRch
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK
  have hfits := (kiShcr_fitsW_and_reach_res h hw0 (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hsSc hsLN hpSc hpLN hx₂).1
  have hin := kiShcr_inOK_of_le h ((shcrWire (keyIndGame S)).cIn₂.encode x₂) (hx₂.trans (Nat.le_succ _))
  have htS_le : F.shcrTSR ≤ pqCanonTSMax (keyIndNIO n) := by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, pqCanonTSMax]; omega
  have hxRes : exactX (I := kiPrJ w hw0) Ans (pqEMF w) EC Rd.resume (.cons s (.cons pv (.cons x₂ .nil))) ≤ F.shcrXR :=
    (kiShcr_exactX_res_tight_le h hsSc hpSc hx₂).trans (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; omega)
  have hStepRes : kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
      (F.shcrTDR + (35 * Rd.resume.cost + F.shcrXR)) ≤ kiShcrHp₂ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) := by
    dsimp only [kiShcrHp₁, kiShcrHp₂]; generalize F.shcrTDR + (35 * Rd.resume.cost + F.shcrXR) = R; omega
  have hboth := natRes_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B) hw0 RAMMacros.none sEnc Ans (pqEMF w) EC
    (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC Rd.resume)
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (kiShcrHp₂ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) F.shcrXR (35 * Rd.resume.cost + F.shcrXR) F.shcrTDR F.shcrTSR _
    ((pqCanonHm_add_ts_le S b htS_le).trans hB) (pbPairLay 32 1568) (layW_pbPair (by have := h.hw64; omega) 32 1568) rfl
    (keyIndRSer w []) (keyIndRSer_t w []) Rd.resume
    ((redGenOK2HT_cast_hw0 S b h.hw64 h.hw192 hw0).resume (kiShcr_compXB_phase hw0 Rd.resume)) le_rfl
    rd dec ShcrRespFit (kiShcr_respFit_res hw0 hsSc hpSc x₂) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.widthOK)
    (kiShcr_layoutOK_res S b h.hw64 n) (by decide) hStepRes
    (le_trans (Nat.le_add_right _ _) (kiShcrHp₂_add_fin_le_hm S b hw0 hq192 (Nat.sub_le _ _) (Nat.sub_le _ _)))
    (fun _ hr => (kiShcr_rSer_time_le w t hr).2.trans (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; omega))
    hOut snap htch0 hNInv ((shcrWire (keyIndGame S)).cIn₂.encode x₂) hin (pbPair_layEnc 32 1568 x₂).symm
    (pbPair_layOK 32 1568 x₂) (valFitsW_of_noNatList sEnc (pbPairLay 32 1568) rfl x₂ (by rw [pbPair_layEnc]; exact hin.1))
    (kiShcr_lay_ndesSlopeTD_le (pbPairLay 32 1568) h.hw192 (by decide) (by decide) (hx₂.trans (Nat.le_succ _)))
    (Nat.add_le_add_left hxRes _) le_rfl hfits
  exact ⟨phaseOKG_rel_mono (fun _ _ ⟨hd, hN⟩ => ⟨hd, hx₂, hr0, hr1, hN⟩) hboth.1, hboth.2⟩

set_option linter.style.haveILetI false in
/-- **6/7 (`handlePre`): uniform per-kind `PhaseOKG ∧ (touched < B) ∧ PreOut`** for `canonKiShcrHR2`
at any `nQ ≤ 2 ^ 20` and `nQ ≤ keyIndNIO n`. -/
private theorem kiShcr_pre_all {S : Setup} {b : QueryBudget} {w n nQ B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n)
    (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).σ.denote)
    (t : KeyIndQuery S) (kk : Fin 2) (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ nQ)
    (hInv : kiShcrInv₁ S b (kiShcr_hw0 h.hw64) n (k + 1) rem snap s)
    (hRch : kiShcrReach₁ S b (kiShcr_hw0 h.hw64) (k + 1) rem s) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b h.hw64 n F) F.shcrKsPre F.shcrKsPost
    @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      T.handlePreP (stepFuel w T.tPre T.tPreK (keyIndGame S) t) snap ((keyIndGame S).encQ t)
      _ _ (canonKiShcrHR2 S b w hw0).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _ id
      (PreRel (canonKiShcrHR2 S b w hw0) t (keyIndGame S) (shcrWire (keyIndGame S)).cCh
        (kiShcrInv₁ S b hw0 n k (Function.update rem kk (rem kk - 1)))
        (kiShcrInvP S b hw0 n (Function.update rem kk (rem kk - 1)) t)) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
          _ w RAMMacros.none T.handlePreP (stepFuel w T.tPre T.tPreK (keyIndGame S) t) snap ((keyIndGame S).encQ t)) →
      (∀ a ∈ c_end.touched, a < B) ∧
        PreOut (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568) (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568)
          (shcrWire (keyIndGame S)) t out) := by
  let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
  let Rd := canonKiShcrHR2 S b w hw0; let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
  let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hnQ_max : nQ ≤ ramWireMax := le_trans hnQ (by unfold ramWireMax; decide)
  have hT := (kiShcr_arm2T_specs S b h.hw64 n).2.2.2.2.1; dsimp only at hT ⊢; rw [hT.1, hT.2.1, hT.2.2.1]
  obtain ⟨hr0, hr1, hNInv⟩ := hInv; obtain ⟨hk1, _, _, hsSc, hsLN⟩ := hRch
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK
  have hg := (redGenOK2HT_cast_hw0 S b h.hw64 h.hw192 hw0).handlePreAt (kiShcr_compXB_phase hw0 Rd.handlePre)
  have hfits := (kiShcr_fitsW_and_reach_pre h hw0 hnQ_max (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hsSc hsLN hq).1
  have hq_io := hq.trans hnQ_io
  have hin := kiShcr_inOK_of_le h ((keyIndGame S).encQ t) (hq_io.trans (Nat.le_succ _))
  have htD := kiShcr_ndesSlopeTD_step_le S h.hw192 t hq_io
  have hresp := kiShcr_respFit_pre (b := b) hw0 hnQ_max hsSc hq
  obtain ⟨hxU, htBK⟩ := kiShcr_exactX_and_tB_pre h hnQ_max hsSc kk hkind hq
  let Pser : (Ty.sum (pqKeyIndCodec S).R (PB 1568)).denote → Prop := Sum.elim ShcrRespFit (fun c => c.length ≤ 116508)
  obtain ⟨hr0', hr1', hUpd1, _⟩ := rem_update_props b rem kk hrem hr0 hr1
  set rem' := Function.update rem kk (rem kk - 1)
  set tB := min (35 * Rd.handlePre.cost + F.shcrXP) (kiShcrBodyTB S b kk)
  have htB : 35 * costAtS Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := kiPrJ w hw0) Ans (pqEMF w) EC Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ tB :=
    le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) hxU) htBK
  have hΔ := hUpd1 S hw0 n tB (Nat.min_le_right _ _)
  have htS_le : kiStepTS ≤ pqCanonTSMax (keyIndNIO n) := by unfold kiStepTS pqCanonTSMax; omega
  have hHm' := kiShcrHp₁_le_hm S b (n := n) hw0 hq192 (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
  have hstep := kiShcr_stepFuel_le S b h.hw64 n tB t kk hkind true (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  simp only [↓reduceIte] at hstep; rw [hT.2.2.2] at hstep
  have hboth := natPre_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B) hw0 RAMMacros.none sEnc Ans (pqEMF w) EC
    Rd (keyIndGame S) (shcrWire (keyIndGame S)).cCh (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC Rd.handlePre)
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) F.shcrXP tB (kiStepTD n) kiStepTS _ ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    (keyIndQLay S) (layW_keyIndQ S h.hw64) (keyIndQLay_noList S) (keyIndRSer w [true]) (keyIndRSer_t w [true])
    (pbSer w 1568 [true]) (pbSer_t w 1568 [true]) hg le_rfl Pser
    (fun r s' hv => hresp (.inl (r, s')) hv) (fun c pv s' hv => (hresp (.inr (c, pv, s')) hv).1)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.widthOK) (kiShcr_layoutOK_pre S b h.hw64 n) hΔ hHm' hΔ hHm'
    (fun r hr => (kiShcr_rSer_time_le w t hr).1) (fun c hc => (kiShcr_pbSer_time_le w hc).1.trans (by decide))
    (fun r hr => by rw [keyIndRSer_bits w [true] t hr.1, keyIndGame_decR_encode])
    (fun c _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ c)
    snap htch0 hNInv hin (keyIndQ_layEnc S t) (keyIndQ_layOK S t) (keyIndQ_valFitsW_of_fits t hin.1) htD htB hstep hfits
  have hprog := natPrePC_compilePhase_eq hw0 (pqEMF w) EC (kiShcrFB w n) (compReq (pqEMF w) EC Rd.handlePre)
    F.shcrXP (kiStepTD n) kiStepTS F.shcrTDP F.shcrTSP (keyIndQLay S) (layW_keyIndQ S h.hw64)
    (keyIndRSer w [true]) (pbSer w 1568 [true]) Rd.handlePre
  dsimp only at hboth; rw [hprog] at hboth
  refine ⟨phaseOKG_rel_mono (preRel_mono Rd t (keyIndGame S) (shcrWire (keyIndGame S)).cCh
      (fun _ _ hN => ⟨hr0', hr1', hN⟩) (fun _ _ _ hN => ⟨hr0', hr1', hN⟩)) hboth.1,
    fun {out c_end} ho => ⟨hboth.2 ho, ?_⟩⟩
  set pc := natPrePC hw0 (kiShcrFB w n) (compReq (pqEMF w) EC Rd.handlePre) F.shcrXP (compLen (pqEMF w) EC Rd.handlePre)
    (kiStepTD n) kiStepTS (keyIndQLay S) (layW_keyIndQ S h.hw64) (keyIndRSer w [true]) (pbSer w 1568 [true]) 3
  have hdsV := natDesSerOK_preV_at (I := kiPrJ w hw0) hw0 RAMMacros.none sEnc (kiShcrFB w n) (kiShcrHB w n) 3
    (compReq (pqEMF w) EC Rd.handlePre)
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
    (kiShcrHp₁ S b hw0 n (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) F.shcrXP (compLen (pqEMF w) EC Rd.handlePre) tB (kiStepTD n) kiStepTS
    (keyIndQLay S) (layW_keyIndQ S h.hw64) (keyIndQLay_noList S) (keyIndRSer w [true]) (pbSer w 1568 [true]) _
    (hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length) (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id sentinelDecBytes Pser
    (fun v => v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    (fun r s' hv => hresp (.inl (r, s')) hv) (fun c pv s' hv => (hresp (.inr (c, pv, s')) hv).1)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.widthOK) (kiShcr_layoutOK_pre S b h.hw64 n) hΔ hHm' hΔ hHm'
    (fun r hr => (kiShcr_rSer_time_le w t hr).1) (fun c hc => (kiShcr_pbSer_time_le w hc).1.trans (by decide))
    (fun r hr => keyIndRSer_bits w [true] t hr.1) (fun c _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode c)
    snap s hNInv ((keyIndGame S).encQ t) hin (keyIndQ_layEnc S t) (keyIndQ_layOK S t) (keyIndQ_valFitsW_of_fits t hin.1) htD
  have hOK := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap ((keyIndGame S).encQ t)
    (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) htB hstep id _
    (desSerOKG_of_V (I := kiPrJ w hw0) (O := pqAtomicOps) (A := Ans) (cm := Rd.handlePre) hdsV) hfits
  have hprog' : Compile.CompileRed.phaseProg pc (compileComp w (pqEMF w) EC Rd.handlePre pc.offs pc.dst pc.pre.length) =
      compilePhase w (pqEMF w) EC (natPrePC hw0 (kiShcrFB w n) (compReq (pqEMF w) EC Rd.handlePre) F.shcrXP
        (compLen (pqEMF w) EC Rd.handlePre) F.shcrTDP F.shcrTSP (keyIndQLay S) (layW_keyIndQ S h.hw64)
        (keyIndRSer w [true]) (pbSer w 1568 [true]) 3) Rd.handlePre := hprog
  rw [hprog'] at hOK
  obtain ⟨out', c', hsome, -, -, v, -, hv, hrel⟩ :=
    phaseOKG_q_where_halts_queries (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans (fun g _ => KiPrimInlTag tightWidths g)
      _ _ snap _ Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id _ hOK
      (compQFit_of_queriesIn _ _ (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0)
        (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)).handlePre) _) _ (fun _ _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨resp, rfl, hresp_eq, -⟩ := hrel
    dsimp only [PreOut, shcrWire]; rw [show resp = BitCodec.encode ((pqKeyIndCodec S).rdec t r) from hresp_eq, keyIndGame_decR_encode]
  · obtain ⟨chBits, rfl, hch, -⟩ := hrel; exact sentinelDecBytes_decode_some hch (hresp (.inr (c, pv, s')) hv).1

set_option linter.style.haveILetI false in
/-- **7/7 (`handlePost` generic decoder): uniform per-kind `PhaseOKG ∧ (touched < B)`**
for `canonKiShcrHR2` at any `nQ ≤ 2 ^ 20` and `nQ ≤ keyIndNIO n`. -/
private theorem kiShcr_post_gen {S : Setup} {b : QueryBudget} {w n nQ B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n)
    (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (x₂ : Bytes × Bytes) (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).σ.denote) (t : KeyIndQuery S)
    {β : Type} (rd : ((pqKeyIndCodec S).R).denote → β) (dec : List Bool → β)
    (hOut : ∀ r, ShcrRespFit r → dec ((keyIndRSer w []).bits r) = rd r) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk) (hq : ((keyIndGame S).encQ t).length ≤ nQ)
    (hInv : kiShcrInv₂ S b (kiShcr_hw0 h.hw64) n x₂ (k + 1) rem snap s)
    (hRch : kiShcrReach₂ S b (kiShcr_hw0 h.hw64) x₂ (k + 1) rem s) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b h.hw64 n F) F.shcrKsPre F.shcrKsPost
    @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      T.handlePostP (stepFuel w T.tPost T.tPostK (keyIndGame S) t) snap ((keyIndGame S).encQ t)
      _ _ (canonKiShcrHR2 S b w hw0).handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _
      (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : β × (canonKiShcrHR2 S b w hw0).σ.denote) =>
        dec p.1 = q.1 ∧ kiShcrInv₂ S b hw0 n x₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
          _ w RAMMacros.none T.handlePostP (stepFuel w T.tPost T.tPostK (keyIndGame S) t) snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  let hw0 := kiShcr_hw0 h.hw64; let F := canonKeyIndHeadlineFuels S b n
  let Rd := canonKiShcrHR2 S b w hw0; let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
  let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hnQ_max : nQ ≤ ramWireMax := le_trans hnQ (by unfold ramWireMax; decide)
  have hT := (kiShcr_arm2T_specs S b h.hw64 n).2.2.2.2.2; dsimp only at hT ⊢; rw [hT.1, hT.2.1, hT.2.2.1]
  obtain ⟨hx₂, hr0, hr1, hNInv⟩ := hInv; obtain ⟨hk1, _, _, hsSc, hsLN⟩ := hRch
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK
  have hg := (redGenOK2HT_cast_hw0 S b h.hw64 h.hw192 hw0).handlePostAt (kiShcr_compXB_phase hw0 Rd.handlePost)
  have hfits := (kiShcr_fitsW_and_reach_post h hw0 hnQ_max (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hsSc hsLN hq).1
  have hq_io := hq.trans hnQ_io
  have hin := kiShcr_inOK_of_le h ((keyIndGame S).encQ t) (hq_io.trans (Nat.le_succ _))
  obtain ⟨hxU, htBK⟩ := kiShcr_exactX_and_tB_post h hnQ_max hsSc kk hkind hq
  obtain ⟨hr0', hr1', _, hUpd2⟩ := rem_update_props b rem kk hrem hr0 hr1
  set rem' := Function.update rem kk (rem kk - 1)
  set tB := min (35 * Rd.handlePost.cost + F.shcrXO) (kiShcrBodyTB S b kk)
  have htB : 35 * costAtS Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := kiPrJ w hw0) Ans (pqEMF w) EC Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ tB :=
    le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) hxU) htBK
  have htS_le : kiStepTS ≤ pqCanonTSMax (keyIndNIO n) := by unfold kiStepTS pqCanonTSMax; omega
  have hstep := kiShcr_stepFuel_le S b h.hw64 n tB t kk hkind false (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  simp only [↓reduceIte, Bool.false_eq_true] at hstep; rw [hT.2.2.2] at hstep
  have hboth := natPost_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B) hw0 RAMMacros.none sEnc Ans (pqEMF w) EC
    (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC Rd.handlePost)
    (kiShcrHp₂ S b hw0 n (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (kiShcrHp₂ S b hw0 n (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) F.shcrXO tB (kiStepTD n) kiStepTS _ ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    (keyIndQLay S) (layW_keyIndQ S h.hw64) (keyIndQLay_noList S) (keyIndRSer w []) (keyIndRSer_t w [])
    Rd.handlePost hg le_rfl rd dec ShcrRespFit (kiShcr_respFit_post (b := b) hw0 hnQ_max hsSc hq)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.widthOK) (kiShcr_layoutOK_post S b h.hw64 n)
    (hUpd2 S hw0 n tB (Nat.min_le_right _ _))
    (le_trans (Nat.le_add_right _ _) (kiShcrHp₂_add_fin_le_hm S b hw0 hq192 (Nat.sub_le _ _) (Nat.sub_le _ _)))
    (fun r hr => (kiShcr_rSer_time_le w t hr).2) hOut snap htch0 hNInv ((keyIndGame S).encQ t) hin
    (keyIndQ_layEnc S t) (keyIndQ_layOK S t) (keyIndQ_valFitsW_of_fits t hin.1)
    (kiShcr_ndesSlopeTD_step_le S h.hw192 t hq_io) htB hstep hfits
  have hprog := natHandlePC_compilePhase_eq hw0 (pqEMF w) EC (kiShcrFB w n) (compReq (pqEMF w) EC Rd.handlePost)
    F.shcrXO (kiStepTD n) kiStepTS F.shcrTDO F.shcrTSO (keyIndQLay S) (layW_keyIndQ S h.hw64) (keyIndRSer w []) Rd.handlePost
  dsimp only at hboth; rw [hprog] at hboth
  exact ⟨phaseOKG_rel_mono (fun _ _ ⟨hd, hN⟩ => ⟨hd, hx₂, hr0', hr1', hN⟩) hboth.1, hboth.2⟩

end PhaseClosers

/-! ## 3. Exported `kiShcr_strongPhasesQ_at` & Per-Phase Summaries (`ramWireMax`-Free Signatures) -/

/-- **Core `KiShcrStrongPhasesQ` bundle** under `h : KiShcrWidthHyps S b w n` at ANY
`nQ ≤ 2 ^ 20` with `nQ ≤ keyIndNIO n` (**zero `ramWireMax` symbol and zero `n ≤ 2 ^ 20` hypothesis!**). -/
noncomputable def kiShcr_strongPhasesQ_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    KiShcrStrongPhasesQ S b h.hw64 n nQ where
  Inv₁ := kiShcrInv₁ S b (kiShcr_hw0 h.hw64) n
  Reach₁ := kiShcrReach₁ S b (kiShcr_hw0 h.hw64)
  InvD := kiShcrInvD S b (kiShcr_hw0 h.hw64) n
  ReachD := kiShcrReachD S b (kiShcr_hw0 h.hw64)
  InvP := kiShcrInvP S b (kiShcr_hw0 h.hw64) n
  ReachP := kiShcrReachP S b (kiShcr_hw0 h.hw64)
  Inv₂ := kiShcrInv₂ S b (kiShcr_hw0 h.hw64) n
  Reach₂ := kiShcrReach₂ S b (kiShcr_hw0 h.hw64)
  init x hx := (kiShcr_init_both h x hx).1
  reachInit x hx _ hv := by
    have hr := (kiShcr_fitsW_and_reach_init h (kiShcr_hw0 h.hw64) hx).2 _ hv
    exact ⟨le_rfl, le_rfl, le_rfl, hr.1, by simpa only [Nat.sub_self, Nat.zero_add, Nat.mul_one] using hr.2⟩
  cd k rem snap s hI hR c :=
    (kiShcr_cd_gen h (Nat.le_max_left _ _) (shcrWire (keyIndGame S)).cCh.decodeOut
      (fun c' _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ c') k rem snap s hI hR (snap_touched_lt_max _ snap) c).1
  reachCD _ _ _ _ hR _ _ := ⟨hR.2.2.2.1, lnLe_mono (by have := hR.1; omega) shcrKindStTy hR.2.2.2.2⟩
  done c snap s hI hR x₂ hx₂ :=
    (kiShcr_fin_gen h (Nat.le_max_left _ _) (shcrWire (keyIndGame S)).cOut.decodeOut
      (fun o _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ o) (Nat.le_add_right _ _)
      (by unfold kiShcrNTop; omega) (kiShcrHpD_add_fin_le_hm S b (kiShcr_hw0 h.hw64) (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK))
      c snap s hI hR.1 hR.2 (snap_touched_lt_max _ snap) x₂ hx₂).1
  pre k rem snap s t kk hkind hrem hq hI hR :=
    (kiShcr_pre_all h hnQ hnQ_io (Nat.le_max_left _ _) k rem snap s t kk hkind hrem hq hI hR (snap_touched_lt_max _ snap)).1
  reachPre k rem s t kk hkind hrem hq hR v hv := by
    obtain ⟨hk1, hr0, hr1, hsSc, hsLN⟩ := hR
    have hnQ_max : nQ ≤ ramWireMax := le_trans hnQ (by unfold ramWireMax; decide)
    have hpr := (kiShcr_fitsW_and_reach_pre h (kiShcr_hw0 h.hw64) hnQ_max (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hsSc hsLN hq).2 v hv
    have hrfit := kiShcr_respFit_pre (b := b) (kiShcr_hw0 h.hw64) hnQ_max hsSc hq v hv
    obtain ⟨hr0', hr1', _, _⟩ := rem_update_props b rem kk hrem hr0 hr1
    rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
    · exact ⟨by omega, hr0', hr1', hpr.1, lnLe_mono (by omega) shcrKindStTy hpr.2⟩
    · have hk0 : kk = 0 := Fin.ext (hkind.symm.trans hrfit.2); subst hk0
      exact ⟨by omega, hr0', hr1', hpr.2.2.2.1, lnLe_mono (by omega) shcrKindStTy hpr.2.2.2.2, hpr.2.1, lnLe_mono (by omega) _ hpr.2.2.1⟩
  res rem t snap pv s hI hR x₂ hx₂ :=
    (kiShcr_res_gen h (Nat.le_max_left _ _) rem t ((pqKeyIndCodec S).rdec t) ((keyIndGame S).decR t)
      (fun r hr => by rw [keyIndRSer_bits w [] t hr.1, keyIndGame_decR_encode]) snap pv s hI hR (snap_touched_lt_max _ snap) x₂ hx₂).1
  reachRes rem t pv s hR x₂ hx₂ v hv := by
    obtain ⟨_, hr0, hr1, hsSc, hsLN, hpSc, hpLN⟩ := hR
    have hrr := (kiShcr_fitsW_and_reach_res (s := s) (pv := pv) (y := x₂) h (kiShcr_hw0 h.hw64)
      (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hsSc hsLN hpSc hpLN hx₂).2 v hv
    exact ⟨le_rfl, hr0, hr1, hrr.1, lnLe_mono (by omega) shcrKindStTy hrr.2⟩
  postFin x₂ k rem snap s hI hR c :=
    (kiShcr_fin_gen h (Nat.le_max_left _ _) (shcrWire (keyIndGame S)).cOut.decodeOut
      (fun o _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ o) (Nat.le_add_right _ _)
      (by have := hR.1; unfold kiShcrNTop; omega)
      (kiShcrHp₂_add_fin_le_hm S b (kiShcr_hw0 h.hw64) (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK) (Nat.sub_le _ _) (Nat.sub_le _ _))
      c snap s hI.2.2.2 hR.2.2.2.1 hR.2.2.2.2 (snap_touched_lt_max _ snap) x₂ hI.1).1
  post x₂ k rem snap s t kk hkind hrem hq hI hR :=
    (kiShcr_post_gen h hnQ hnQ_io (Nat.le_max_left _ _) x₂ k rem snap s t ((pqKeyIndCodec S).rdec t) ((keyIndGame S).decR t)
      (fun r hr => by rw [keyIndRSer_bits w [] t hr.1, keyIndGame_decR_encode]) kk hkind hrem hq hI hR (snap_touched_lt_max _ snap)).1
  reachPost x₂ k rem s t kk _ hrem hq hR _ hv := by
    obtain ⟨hk1, hr0, hr1, hsSc, hsLN⟩ := hR
    have hpo := (kiShcr_fitsW_and_reach_post h (kiShcr_hw0 h.hw64) (le_trans hnQ (by unfold ramWireMax; decide))
      (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hsSc hsLN hq).2 _ hv
    obtain ⟨hr0', hr1', _, _⟩ := rem_update_props b rem kk hrem hr0 hr1
    exact ⟨by omega, hr0', hr1', hpo.1, lnLe_mono (by omega) shcrKindStTy hpo.2⟩

/-- Honest-state shape invariant exported abstractly for `PqCanonKiShcrHeadline`. -/
def KiStHon (s : shcrKindStTy.denote) : Prop := BShpOK L_ki shcrKindStTy stShpHon s

/-- Honest paused-state shape invariant exported abstractly for `PqCanonKiShcrHeadline`. -/
def KiPauseHon (pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote) : Prop :=
  BShpOK L_ki _ (kiPauseShp 64) pv

/-- Pulled-back honest answer predicate on `wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))`. -/
@[expose] def KiHonPull {w : ℕ} (hw0 : 0 < w) :
    ∀ q : (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))).Domain,
      (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))).Range q → Prop :=
  fun q a => ∃ a', PrimAnsHonest ((kiPrWS w hw0).toQ q.1 q.2) a' ∧ (kiPrWS w hw0).ansBack q.1 q.2 a' = a

/-- **Exported per-phase `GuardedQueriesWithin` summary** for `PqCanonKiShcrHeadline`. -/
theorem kiShcr_queries_at (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (Q_dom : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop) :
    let Rd := canonKiShcrHR2 S b w hw0
    Rd.init.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.chDone.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.resume.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 0 ∧
    Rd.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 0 ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), (keyIndGame S).kind t = 1 →
      GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A Q_dom (fun _ => 1)
        (pqCanonQKind S b b.q_ro 1) (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ∧
      GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A Q_dom (fun _ => 1)
        (pqCanonQKind S b b.q_ro 1) (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :=
  ⟨by rw [kiShcr_init_queries_zero S b hw0]; exact Nat.zero_le _,
   by rw [kiShcr_cd_queries_zero S b hw0]; exact Nat.zero_le _,
   kiShcr_finish_queries_le S b hw0, kiShcr_resume_queries_le S b hw0,
   kiShcr_handlePre_queries_le_kind0 S b hw0, kiShcr_handlePost_queries_le_kind0 S b hw0,
   fun s _ hk => kiShcr_handle_kind1_guardedQueries hw0 A Q_dom s hk⟩

/-- **Exported honest-support preservation & `RespLeaf 64` summary** for `PqCanonKiShcrHeadline`. -/
theorem kiShcr_honestStep_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) :
    let hw0 := kiShcr_hw0 h.hw64; let Rd := canonKiShcrHR2 S b w hw0
    let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
    (∀ (x : Bytes × Bytes) v, v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.init (.cons x .nil)) → KiStHon v.2) ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        match v with
        | .inl (r, s') => LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) r ∧ KiStHon s'
        | .inr (_, pv, s') => KiPauseHon pv ∧ KiStHon s') ∧
    (∀ pv s (y : Bytes × Bytes), KiStHon s → KiPauseHon pv →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))),
        LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) v.1 ∧ KiStHon v.2) ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) v.1 ∧ KiStHon v.2) :=
  ⟨fun x v hv => (init_bShpOK S b (kiShcr_hw0 h.hw64) x v hv).2,
   fun _ _ hq hsH v hv => handlePre_hon_shp (kiShcr_hw0 h.hw64) hsH (hq.trans hnQ) v hv,
   fun _ _ y hsH hpH v hv => resume_hon_shp (kiShcr_hw0 h.hw64) hsH hpH y v hv,
   fun _ _ hq hsH v hv => handlePost_hon_shp (kiShcr_hw0 h.hw64) hsH (hq.trans hnQ) v hv⟩

set_option linter.style.haveILetI false in
/-- **Exported touched-address `< canonSpace` and canonical output decodability summary**
across all 7 phases of `kiShcr_strongPhasesQ_at h hnQ hnQ_io` for `PqCanonKiShcrHeadline`. -/
theorem kiShcr_touched_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    let hw := h.hw64; let hw0 := kiShcr_hw0 hw; let P := kiShcr_strongPhasesQ_at h hnQ hnQ_io
    let nIO := keyIndNIO n; let B := canonSpace S b b.q_ro nIO; let F := canonKeyIndHeadlineFuels S b n
    let Rd := canonKiShcrHR2 S b w hw0; let E := pqEMF w; let EC := pqECNatAuthPrim w hw0 keyIndAnsCap
    let Ans : AnsPred (kiPrJ w hw0) := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
    let rc := canonKiShcrHNatRC2Of S b hw n F; let T := arm2T 35 w E EC Rd rc F.shcrKsPre F.shcrKsPost
    let wAns := wireAnsPred Ans
    (∀ (x : Bytes × Bytes), ((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ nIO →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere wAns (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode x)) →
        ∀ a ∈ c_end.touched, a < B) ∧
    (∀ k rem snap s, P.Inv₁ k rem snap s → P.Reach₁ k rem s → (∀ a ∈ snap.touched, a < B) → ∀ (c₀ : Bool),
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere wAns (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.chDoneP T.tCD snap ((shcrWire (keyIndGame S)).cAOut.encode c₀)) →
        (∀ a ∈ c_end.touched, a < B) ∧ ∃ c' tail, (shcrWire (keyIndGame S)).cCh.decode out = some (c', tail)) ∧
    (∀ c₀ snap s, P.InvD c₀ snap s → P.ReachD c₀ s → (∀ a ∈ snap.touched, a < B) → ∀ (x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere wAns (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.finishP T.tFin snap ((shcrWire (keyIndGame S)).cAOut.encode c₀ ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c_end.touched, a < B) ∧ ∃ o' tail, (shcrWire (keyIndGame S)).cOut.decode out = some (o', tail)) ∧
    (∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      P.Inv₁ (k + 1) rem snap s → P.Reach₁ (k + 1) rem s → (∀ a ∈ snap.touched, a < B) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere wAns (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.handlePreP (stepFuel w T.tPre T.tPreK (keyIndGame S) t) snap ((keyIndGame S).encQ t)) →
        (∀ a ∈ c_end.touched, a < B) ∧ PreOut (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568) (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568) (shcrWire (keyIndGame S)) t out) ∧
    (∀ rem t snap pv s, P.InvP rem t snap pv s → P.ReachP rem t pv s → (∀ a ∈ snap.touched, a < B) → ∀ (x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere wAns (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.resumeP T.tRes snap ((shcrWire (keyIndGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c_end.touched, a < B) ∧ out = BitCodec.encode ((keyIndGame S).decR t out)) ∧
    (∀ x₂ k rem snap s, P.Inv₂ x₂ k rem snap s → P.Reach₂ x₂ k rem s → (∀ a ∈ snap.touched, a < B) → ∀ (c₀ : Bool),
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere wAns (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.finishP T.tFin snap ((shcrWire (keyIndGame S)).cAOut.encode c₀ ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c_end.touched, a < B) ∧ ∃ o' tail, (shcrWire (keyIndGame S)).cOut.decode out = some (o', tail)) ∧
    (∀ x₂ k rem snap s (t : KeyIndQuery S) (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      P.Inv₂ x₂ (k + 1) rem snap s → P.Reach₂ x₂ (k + 1) rem s → (∀ a ∈ snap.touched, a < B) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere wAns (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w RAMMacros.none T.handlePostP (stepFuel w T.tPost T.tPostK (keyIndGame S) t) snap ((keyIndGame S).encQ t)) →
        (∀ a ∈ c_end.touched, a < B) ∧ out = BitCodec.encode ((keyIndGame S).decR t out)) := by
  let hw0 := kiShcr_hw0 h.hw64; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  let R0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b); let Ans : AnsPred (kiPrJ w hw0) := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK
  have hHalts : ∀ {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {α : Type} {P_prog : MainSecurity.RAMProgram numRegs}
      {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool} {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ}
      {ρ : Env Γ} {f : τ.denote → α} {Rel : List Bool × RAMSnapshot numRegs → α → Prop} {out : List Bool} {c_end : RAMCfg numRegs},
      Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (fun g => KiPrimInlTag tightWidths g) cm →
      PhaseOKG w RAMMacros.none sEnc Ans P_prog fuel snap bs cm ρ f Rel →
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans) (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none P_prog fuel snap bs) →
      ∃ s' v, v ∈ gsupp (kiPrJ w hw0) Ans (wireEval cm ρ) ∧ Rel (out, s') (f v) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hqin hOK ho
    obtain ⟨_, _, hsome, -, -, v, -, hv, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc Ans (fun g _ => KiPrimInlTag tightWidths g)
        _ _ _ _ _ _ _ _ hOK (compQFit_of_queriesIn _ _ hqin _) _ (fun _ _ _ _ hy => hy) _ ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome); exact ⟨_, v, hv, hrel⟩
  refine ⟨fun x hx => (kiShcr_init_both h x hx).2,
    fun k rem snap s hI hR hT c₀ {_ _} ho => by
      have hBoth := kiShcr_cd_gen h le_rfl sentinelDecBytes (fun c' _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode c') k rem snap s hI hR hT c₀
      have hlen := (kiShcr_fitsW_and_reach_cd h hw0 (Nat.le_add_right _ _) (by have := hR.1; unfold kiShcrNTop; omega) hR.2.2.2.1 hR.2.2.2.2 c₀).2
      obtain ⟨_, v, hv, hrel⟩ := hHalts (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.chDone) hBoth.1 ho
      exact ⟨hBoth.2 ho, sentinelDecBytes_decode_some hrel.1 (hlen v hv)⟩,
    fun c₀ snap s hI hR hT x₂ hx₂ {_ _} ho => by
      have hBoth := kiShcr_fin_gen h le_rfl sentinelDecBytes (fun o _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode o)
        (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) (kiShcrHpD_add_fin_le_hm S b hw0 hq192) c₀ snap s hI hR.1 hR.2 hT x₂ hx₂
      have hlen := (kiShcr_fitsW_and_reach_fin h hw0 (Nat.le_add_right _ _) (by unfold kiShcrNTop; omega) hR.1 hR.2 c₀ hx₂).2
      obtain ⟨_, v, hv, hrel⟩ := hHalts (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.finish) hBoth.1 ho
      exact ⟨hBoth.2 ho, sentinelDecBytes_decode_some hrel (hlen v hv)⟩,
    fun k rem snap s t kk hk hrem hq hI hR hT {_ _} ho =>
      (kiShcr_pre_all h hnQ hnQ_io le_rfl k rem snap s t kk hk hrem hq hI hR hT).2 ho,
    fun rem t snap pv s hI hR hT x₂ hx₂ {out _} ho => by
      have hBoth := kiShcr_res_gen h le_rfl rem t (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id (fun r hr => keyIndRSer_bits w [] t hr.1) snap pv s hI hR hT x₂ hx₂
      obtain ⟨_, v, -, hrel⟩ := hHalts (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.resume) hBoth.1 ho
      exact ⟨hBoth.2 ho, by rw [show out = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) from hrel.1, keyIndGame_decR_encode]⟩,
    fun x₂ k rem snap s hI hR hT c₀ {_ _} ho => by
      have hBoth := kiShcr_fin_gen h le_rfl sentinelDecBytes (fun o _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode o)
        (Nat.le_add_right _ _) (by have := hR.1; unfold kiShcrNTop; omega) (kiShcrHp₂_add_fin_le_hm S b hw0 hq192 (Nat.sub_le _ _) (Nat.sub_le _ _))
        c₀ snap s hI.2.2.2 hR.2.2.2.1 hR.2.2.2.2 hT x₂ hI.1
      have hlen := (kiShcr_fitsW_and_reach_fin h hw0 (Nat.le_add_right _ _) (by have := hR.1; unfold kiShcrNTop; omega) hR.2.2.2.1 hR.2.2.2.2 c₀ hI.1).2
      obtain ⟨_, v, hv, hrel⟩ := hHalts (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.finish) hBoth.1 ho
      exact ⟨hBoth.2 ho, sentinelDecBytes_decode_some hrel (hlen v hv)⟩,
    fun x₂ k rem snap s t kk hk hrem hq hI hR hT {out _} ho => by
      have hBoth := kiShcr_post_gen h hnQ hnQ_io le_rfl x₂ k rem snap s t (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id (fun r hr => keyIndRSer_bits w [] t hr.1) kk hk hrem hq hI hR hT
      obtain ⟨_, v, -, hrel⟩ := hHalts (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePost) hBoth.1 ho
      exact ⟨hBoth.2 ho, by rw [show out = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) from hrel.1, keyIndGame_decR_encode]⟩⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal
