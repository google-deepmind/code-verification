/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindHandle  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim  -- proof-setup: allow-public-import

/-!
# Shared 2-Kind `Auth` `KernelSim1` / `CanonDom1` Engine & `pqPrfMkIface` / `pqPrfHmacIface` Leaves (`PqCanonAuthChalLeaf`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Shared Form-1 machinery for closing the 1-stage `Auth` challenger reductions (`PQ-AU-SIM-mk` `#18`
and `PQ-AU-SIM-int` `#20`, and reusable for `ck`/`sig`/`gdh`):

1. **Sharp `48 * |encode| + 5000` `authRSer` bound & `UnboundedAuthSide` `Fits` / `NatWidthAt` /
   `WidenRoom` bridges (§1):**
   * `authRSer_time_le_48`: sharpens `PqPhaseLaySer.authRSer_time_le` from `64×` to `48×` bit length.
   * `fits_of_unboundedAuthSide`, `natWidthAt_of_unboundedAuthSide`, and `widenRoom_of_ge64_le192`
     (discharging `WidenRoom w N` across `64 ≤ w ≤ 192` for every `N ≤ 2 ^ 24`).
2. **Op- & Argument-Relativized `compileComp_okAt_ops_argOn` + `rfl` Step-Phase Bridge (§2):**
   * `compileComp_okAt_ops_argOn`: input-specialized `GenOKCF` (`35 * costAtS cm ρ + X ρ`) over
     `ExtOKOn P` and `QueryCodeOKArgOn U` (`pqAuthEMF w` + `pqECNatReSampG`), parametric in any
     per-tag answer cap `capG : I.Tag → ℕ` (definitionally equal to `pqECNatReSamp` at
     `capG := fun _ => cap`).
   * `auth_step_phaseOKG_at`: exploits definitional independence (`rfl`) of `compilePhase`'s
     instructions from `(xMax, tD, tS)` to combine `GenOKCF` with `PqPhaseCodecAt.auth_dsStep_at`
     at per-query `(tD', tS')`.
3. **2-Kind `(n, c0, c1)` Handle-Loop Coupling & One-Stop `Auth` `KernelSim1` / `CanonDom1`
   Builders (§3):**
   * `authAdv_kind_bounds`: extracts total (`b.q_total`), online (`authKindCounts b 0`), and offline
     (`authKindCounts b 1`) `IsQueryBoundP` witnesses from `A : BoundedAdv (AuthAdversary S) b`.
   * `runRAMHandleLoop_coup2Kind` & `kernelSim1_auth_natRC_2kind`: tracks `(c0, c1)` along the
     handle loop so `hstep` receives `c0 < m0` (`1 ≤ m0`) on `kind = 0` and `c1 < m1` on `kind ≠ 0`,
     while `NatInv2Kind` maintains `hp2Kind ≤ Hm ≤ min T_unif T_split` across all `64 ≤ w ≤ 192`.
   * `canonDom1_of_reach_qfit`: 10-line wrapper around `CompileSim.wireRedR_queriesWithin_qIn`
     lifting upward `Reach k` (`0 → k + 1`) + per-phase `compQFit` to `CanonDom1`.
4. **Canonical `pqPrfMkIface` & `pqPrfHmacIface` Per-Query Leaves (`gsupp`, `compQFit`, `compFitsW`)
   & Per-Tag `auPTagCapG` / `auMkCapG` / `auHmCapG` (§4):**
   * `gsupp_canonMkReSamp_subset`, `gsupp_canonHmReSamp_subset`, `compQFit_canonMkReSamp`,
     `compQFit_canonHmReSamp`, `compFitsW_canonMkReSamp`, `compFitsW_canonHmReSamp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow TransducerWireSpec
  WireCodec runRAMHandleLoop stepFuel wordsFor)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops
  PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv Bytes PrimBaseSpec
  PrimQuery QueryBudget Setup SetupFits32 authMaxWireLen authSpec isAuthOnlineQuery isAuthRoQuery
  isAuthRoRootQuery isAuthSendQuery isGameQuery)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authQT authRT authQenc authRdec
  hmacPrfOracle msgKeyPrfOracle msgKeysT pqAuthPrimIface pqPrfHmacIface pqPrfMkIface)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin intWire mkWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard exprFitsW
  gsupp numRegs opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK Gen GenOK compileExpr)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseFuel
  phaseOK_of_genOKC phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG GuardedQueriesWithin
  PhaseOKG RedGenOK1 compQFit compileRedB desSerOK_mono_rel phaseOKG_of_genOKC
  wireRedR_queriesWithin_qIn)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr runRAMHandleLoop_pure simulateQ_liftImpl wireHandlerImpl
  wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK mkTransducer phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompileSim (phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extOKOn_opB
  pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pb_aEnc pbLay ptagLay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge authPTagLay bool_layOK
  fmTagLay layNoNat pbLay_layEnc pqPrfHmacAnsBridge pqPrfMkAnsBridge sEnc_eq_aEnc
  valFitsW_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqPrfHmacQuerySer
  pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authGame_encQ authQLay authQLay_noList authQ_layEnc authQ_layOK authRSer authRSer_bits boolLay
  boolSer idxFlatArm idxFlatArm_time_le nserBranch nserBranchBits nserBranchTime
  tyFlat_auth6 tyFlat_auth8 tyFlat_bundle tyFlat_drKey tyFlat_pkm tyFlat_pb2 unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_authQ layW_bool layW_unit natHandlePC
  natRC)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt
  auth_dsStep_at hp2Kind hp2Kind_le_min_unif_split hp2Kind_mono hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOKG_fin_at natDesSerOK_init_at)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (ExtOKCAt GenOKC.toF GenOKCF asmExtOKCAt costAtS
  costAtS_le_cost eq_of_mem_gsupp_of_pureEval? genCF_bind)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primPrfHmac_domain
  lawful_primPrfMsgKeys_domain)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonAuthPTag
  CanonPrfHmacTag CanonPrfMkArg CanonWidths PBT PrfHmacTagInRange PrfMkTagInRange QueriesArgIn
  QueryCodeOKArgOn RedQueriesArgIn ansBridgeReSamp asmCompileComp_ok_ops_argOn canonAuthPTag
  canonAuthPTagQuery canonPrfHmacC canonPrfHmacQuery canonPrfHmacR canonPrfHmacR_queriesIn
  canonPrfMkC canonPrfMkQuery canonPrfMkR canonPrfMkR_queriesArgIn canonSaltE castPB fit32VarE
  gen_of_asmOps_argOn mapQueryComp pqPrfHmacW_ofQ_toQ pqPrfHmacWireSecW pqPrfMkW_ofQ_toQ
  pqPrfMkWireSecW queriesArgIn_reSampC querySerReSamp tightWidths widenAeadDom widenDmkDom
  widenPBE widenPBE_eval widenSigDom widenSpqrRecvDom zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort AuthMkDomShort
  CanonDom1 pqECNatPrfHmac pqECNatPrfMk pqECNatReSamp queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG nativeQueryCodeG pqECNatReSampG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (hmH_pqAuthMFOpB mkH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim CompSim.gsupp_subset
  compFitsW_reSampC gsupp_coins_eq gsupp_reSampC_subset mem_gsupp_bind_iff gsupp_pure)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen CompSim.fitsW_args
  CompSim.qfit WidenRoom compSim_mapQueryComp_inL queriesIn_and)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (AuthPrfMkArgLen canonAuthPTagQuery_gsupp_raw canonPrfMkTag compFitsW_canonPrfMkReSamp gsupp_canonPrfMkReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compFitsW_reSampC_iff
  compQFit_reSampC_iff gsupp_reSampC_eq gsupp_reSampC_eq_of_deq)

/-! ## §1. Sharp `48 * |encode| + 5000` `authRSer` Bound & `UnboundedAuthSide` Width Helpers -/

section WidthAndRSer

/-- **`WidenRoom w N` across `64 ≤ w ≤ 192` for every `N ≤ 2 ^ 24`** (covering both `2 ^ 17`
argument caps and `2 ^ 23` answer caps!). -/
theorem widenRoom_of_ge64_le192 {w N : Nat} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hN : N ≤ 2 ^ 24) :
    WidenRoom w N := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hdiv : (N + 31) / 32 ≤ (2 ^ 24 + 31) / 32 := Nat.div_le_div_right (by omega)
  have hmul : opFitsK * w * (2 * ((N + 31) / 32 + 1) + 1) ≤
      16 * 192 * (2 * ((2 ^ 24 + 31) / 32 + 1) + 1) := by
    unfold opFitsK
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
  have hnum1 : 16 * 192 * (2 * ((2 ^ 24 + 31) / 32 + 1) + 1) < 2 ^ 64 := by decide
  have hnum2 : 9 * 2 ^ 24 + 1 < 2 ^ 64 := by decide
  exact ⟨by unfold Fits; omega, by unfold Fits; omega⟩

end WidthAndRSer

/-! ## §2. Op- & Argument-Relativized `compileComp_okAt_ops_argOn` & `rfl` Step-Phase Bridge -/

section GenAtAndStepPhase

/-- Per-tag `ExtCodeC` on `reSampI pqPrfMkIface (pqBaseSampFn w hw)` (`rfl`-equal to
`pqECNatPrfMk w hw6 cap` when `capG := fun _ => cap`). -/
@[expose] def pqECNatPrfMkG (w : Nat) (hw6 : 6 ≤ w) (capG : pqPrfMkIface.Tag → Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) :=
  pqECNatReSampG w (by omega) (pqBaseSampFn w (by omega)) rfl (pqPrfMkQuerySer hw6) capG

/-- Per-tag `ExtCodeC` on `reSampI pqPrfHmacIface (pqBaseSampFn w hw)` (`rfl`-equal to
`pqECNatPrfHmac w hw cap` when `capG := fun _ => cap`). -/
@[expose] def pqECNatPrfHmacG (w : Nat) (hw : 0 < w) (capG : pqPrfHmacIface.Tag → Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqPrfHmacQuerySer hw) capG

end GenAtAndStepPhase

/-! ## §3. 2-Kind `(n, c0, c1)` Handle-Loop Coupling & One-Stop `Auth` `KernelSim1` / `CanonDom1` -/

section TwoKindSim

theorem isQueryBoundP_mono_pred {ι α : Type} {spec : OracleSpec ι} {P Q : ι → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ q, P q → Q q) :
    ∀ (oa : OracleComp spec α) {n : Nat}, IsQueryBoundP oa Q n → IsQueryBoundP oa P n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intros; trivial
  | query_bind q mx ih =>
    intro n hQ
    rw [isQueryBoundP_query_bind_iff] at hQ ⊢
    by_cases hP : P q
    · have hQq := hPQ q hP
      simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hQ
      simp only [hP, ↓reduceIte, not_true_eq_false, false_or]
      exact ⟨hQ.1, fun u => ih u (hQ.2 u)⟩
    · simp only [hP, ↓reduceIte, not_false_eq_true, true_or, true_and]
      by_cases hQq : Q q
      · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hQ
        exact fun u => (ih u (hQ.2 u)).mono (by omega)
      · simp only [hQq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hQ
        exact fun u => ih u (hQ u)

theorem isQueryBoundP_min_of {ι α : Type} {spec : OracleSpec ι} {R P Q : ι → Prop}
    [DecidablePred R] [DecidablePred P] [DecidablePred Q]
    (hRP : ∀ q, R q → P q) (hRQ : ∀ q, R q → Q q)
    (oa : OracleComp spec α) {m n : Nat}
    (hm : IsQueryBoundP oa P m) (hn : IsQueryBoundP oa Q n) :
    IsQueryBoundP oa R (min m n) := by
  by_cases hle : m ≤ n
  · rw [Nat.min_eq_left hle]; exact isQueryBoundP_mono_pred hRP oa hm
  · rw [Nat.min_eq_right (by omega)]; exact isQueryBoundP_mono_pred hRQ oa hn

theorem isQueryBoundP_or_add {ι α : Type} {spec : OracleSpec ι} {R P Q : ι → Prop}
    [DecidablePred R] [DecidablePred P] [DecidablePred Q]
    (hR : ∀ q, R q → P q ∨ Q q) :
    ∀ (oa : OracleComp spec α) {m n : Nat},
      IsQueryBoundP oa P m → IsQueryBoundP oa Q n → IsQueryBoundP oa R (m + n) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intros; trivial
  | query_bind q mx ih =>
    intro m n hm hn
    rw [isQueryBoundP_query_bind_iff] at hm hn ⊢
    by_cases hRq : R q
    · simp only [hRq, ↓reduceIte, not_true_eq_false, false_or]
      rcases hR q hRq with hPq | hQq
      · simp only [hPq, ↓reduceIte, not_true_eq_false, false_or] at hm
        have hm0 : 0 < m := hm.1
        refine ⟨by omega, fun u => ?_⟩
        by_cases hQq : Q q
        · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hn
          exact (ih u (hm.2 u) (hn.2 u)).mono (by omega)
        · simp only [hQq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hn
          have hsub : m - 1 + n = m + n - 1 := by omega
          rw [← hsub]; exact ih u (hm.2 u) (hn u)
      · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hn
        have hn0 : 0 < n := hn.1
        refine ⟨by omega, fun u => ?_⟩
        by_cases hPq : P q
        · simp only [hPq, ↓reduceIte, not_true_eq_false, false_or] at hm
          exact (ih u (hm.2 u) (hn.2 u)).mono (by omega)
        · simp only [hPq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hm
          have hsub : m + (n - 1) = m + n - 1 := by omega
          rw [← hsub]; exact ih u (hm u) (hn.2 u)
    · simp only [hRq, ↓reduceIte, not_false_eq_true, true_or, true_and]
      intro u
      have hm' : IsQueryBoundP (mx u) P m := by
        by_cases hPq : P q
        · simp only [hPq, ↓reduceIte, not_true_eq_false, false_or] at hm
          exact (hm.2 u).mono (by omega)
        · simp only [hPq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hm
          exact hm u
      have hn' : IsQueryBoundP (mx u) Q n := by
        by_cases hQq : Q q
        · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hn
          exact (hn.2 u).mono (by omega)
        · simp only [hQq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hn
          exact hn u
      exact ih u hm' hn'

/-- Per-kind boolean query classifiers on `unifSpec + G'` matching `game.kind`. -/
@[expose] def isGameKind0B {ιG : Type} {G' : OracleSpec ιG} (game : GameWireCodec G') :
    (unifSpec + G').Domain → Bool
  | .inl _ => false
  | .inr t => decide (game.kind t = 0)

@[expose] def isGameKindNonzeroB {ιG : Type} {G' : OracleSpec ιG} (game : GameWireCodec G') :
    (unifSpec + G').Domain → Bool
  | .inl _ => false
  | .inr t => decide (game.kind t ≠ 0)

/-- Extracts total (`b.q_total`), online (`authKindCounts b 0 = min b.q_on b.q_total`), and offline
(`authKindCounts b 1 = min (b.q_ro + b.q_roRoot) b.q_total`) query bounds from
`A : BoundedAdv (AuthAdversary S) b`! -/
theorem authAdv_kind_bounds {S : Setup} {b : QueryBudget} (A : BoundedAdv (AuthAdversary S) b) :
    IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total ∧
    IsQueryBoundP A.1.run (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) ∧
    IsQueryBoundP A.1.run (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1) := by
  obtain ⟨hRo, _, _, hRoRoot, hTot0, hOn⟩ := A.2
  have hTot : IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total :=
    isQueryBoundP_mono_pred (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl]) A.1.run hTot0
  have hOff0 : IsQueryBoundP A.1.run
      (fun q => isAuthRoQuery q ∨ isAuthRoRootQuery q) (b.q_ro + b.q_roRoot) :=
    isQueryBoundP_or_add (fun _ h => h) A.1.run hRo hRoRoot
  refine ⟨hTot, ?_, ?_⟩
  · exact isQueryBoundP_min_of
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · simp only [isGameKind0B, decide_eq_true_eq] at hq
          cases t <;> simp_all [isAuthOnlineQuery, authGame, MainSecurity.nativeGameCodec,
            _root_.SignalPqxdh.Security.authQueryKind])
      (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl])
      A.1.run hOn hTot
  · exact isQueryBoundP_min_of
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
          cases t <;> first | exact Or.inl trivial | exact Or.inr trivial |
            (exfalso; exact hq rfl))
      (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl])
      A.1.run hOff0 hTot

/-- **2-Kind `(n, c0, c1)` Handle-Loop Coupling (`runRAMHandleLoop_coup2Kind`):**
tracks total remaining queries `n` alongside remaining kind-`0` (`r0`) and kind-`≠ 0` (`r1`) budgets
(`c0 + r0 = m0`, `c1 + r1 = m1`, `c0 + c1 + n = qFuel`), so `hstep` knows `c0 < m0` whenever
`game.kind t = 0` and `c1 < m1` whenever `game.kind t ≠ 0`! -/
theorem runRAMHandleLoop_coup2Kind {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type}
    {D : OracleSpec ιD} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G'.Domain → Nat)
    (game : GameWireCodec G')
    (cAOut : WireCodec aOut') (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop)
    (Inv : Nat → Nat → RAMSnapshot r → σ → Prop)
    (qFuel m0 m1 : Nat)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ c0 c1 n t snap s,
      c0 + c1 + (n + 1) = qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Inv c0 c1 snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧
          Inv (c0 + if game.kind t = 0 then 1 else 0)
            (c1 + if game.kind t = 0 then 0 else 1) p.2 q.2)
        (simulateQ gd (MainSecurity.evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (n c0 c1 r0 r1 : Nat) (snap : RAMSnapshot r) (s : σ),
      c0 + c1 + n = qFuel → c0 + r0 = m0 → c1 + r1 = m1 →
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      IsQueryBoundP oa (fun q => isGameKind0B game q = true) r0 →
      IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) r1 →
      AllGameQueries Q_in oa → Inv c0 c1 snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ c0' c1', c0' ≤ m0 ∧ c1' ≤ m1 ∧ c0' + c1' ≤ qFuel ∧ Inv c0' c1' p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n c0 c1 r0 r1 snap s hsum hc0 hc1 _ _ _ _ hInv
    simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, c0, c1, by omega, by omega, by omega, hInv⟩
  | query_bind q mx ih =>
    intro n c0 c1 r0 r1 snap s hsum hc0 hc1 hb hb0 hb1 hG hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl]
      rw [isQueryBoundP_query_bind_iff] at hb hb0 hb1
      simp only [AllGameQueries, construct_query_bind] at hG
      simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, hwu, StateT.run_lift, bind_assoc]
      exact (Coup.refl _).bind fun a b hab => by
        subst hab
        have hb' := hb.2 a
        have hb0' := hb0.2 a
        have hb1' := hb1.2 a
        dsimp only [isGameKind0B, isGameKindNonzeroB, Sum.isRight] at hb' hb0' hb1'
        simp only [Bool.false_eq_true, ↓reduceIte] at hb' hb0' hb1'
        exact ih a n c0 c1 r0 r1 snap s hsum hc0 hc1 hb' hb0' hb1' (hG a) hInv
    · rw [isQueryBoundP_query_bind_iff] at hb hb0 hb1
      simp only [AllGameQueries, construct_query_bind] at hG
      obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop_inr]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      by_cases hki : game.kind t = 0
      · have hk0t : isGameKind0B game (.inr t) = true := by simp [isGameKind0B, hki]
        have hk1t : isGameKindNonzeroB game (.inr t) = false := by simp [isGameKindNonzeroB, hki]
        rw [hk0t] at hb0
        rw [hk1t] at hb1
        simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
          true_or, true_and] at hb0 hb1
        have hr0 : 0 < r0 := hb0.1
        refine (hstep c0 c1 n' t snap s (by omega) (by omega) (by omega)
          (fun _ => by omega) (fun h => absurd hki h) hG.1 hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        simp only [hki, ↓reduceIte, Nat.add_zero] at hpq
        exact ih q.1 n' (c0 + 1) c1 (r0 - 1) r1 p.2 q.2 (by omega) (by omega) hc1
          (by simpa using hb.2 q.1) (hb0.2 q.1) (hb1 q.1) (hG.2 q.1) hpq.2
      · have hk0t : isGameKind0B game (.inr t) = false := by simp [isGameKind0B, hki]
        have hk1t : isGameKindNonzeroB game (.inr t) = true := by simp [isGameKindNonzeroB, hki]
        rw [hk0t] at hb0
        rw [hk1t] at hb1
        simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
          true_or, true_and] at hb0 hb1
        have hr1 : 0 < r1 := hb1.1
        refine (hstep c0 c1 n' t snap s (by omega) (by omega) (by omega)
          (fun h => absurd h hki) (fun _ => by omega) hG.1 hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        simp only [hki, ↓reduceIte, Nat.add_zero] at hpq
        exact ih q.1 n' c0 (c1 + 1) r0 (r1 - 1) p.2 q.2 (by omega) hc0 (by omega)
          (by simpa using hb.2 q.1) (hb0 q.1) (hb1.2 q.1) (hG.2 q.1) hpq.2

/-- **One-stop `CanonDom1` builder from upward `Reach k` (`0 → k + 1`) + per-phase `compQFit`!** -/
theorem canonDom1_of_reach_qfit {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {T : OracleSpec.{0, 0} ιT} {I : Iface pqAtomicSig T}
    (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (Q_in : G.Domain → Prop) (Reach : Nat → Rd.σ.denote → Prop)
    (qFuel : Nat) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hG : AllGameQueries Q_in oa)
    (hRinit : ∀ v ∈ gsupp (reSampI I f) Ans (wireEval (reSampR f Rd).init (.cons x .nil)),
      Reach 0 v.2)
    (hRstep : ∀ k s, k < qFuel → Reach k s → ∀ t, Q_in t →
      ∀ v ∈ gsupp (reSampI I f) Ans
        (wireEval (reSampR f Rd).handle (.cons s (.cons (Cd.qenc t) .nil))),
      Reach (k + 1) v.2)
    (hQinit : compQFit (I := reSampI I f) Ans Q (reSampR f Rd).init (.cons x .nil))
    (hQstep : ∀ k t s, k < qFuel → Q_in t → Reach k s →
      compQFit (I := reSampI I f) Ans Q (reSampR f Rd).handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ k s (bv : Ty.bool.denote), k ≤ qFuel → Reach k s →
      compQFit (I := reSampI I f) Ans Q (reSampR f Rd).finish (.cons s (.cons bv .nil))) :
    CanonDom1 f Ans Q Rd oa x := by
  let ReachD : Nat → Rd.σ.denote → Prop := fun n s => Reach (qFuel - n) s
  refine ⟨wireRedR_queriesWithin_qIn (I := reSampI I f) Ans Q_in Q (fun _ => 0) (fun _ => 0)
    (reSampR f Rd) ReachD x qFuel 0
    (fun v hv => by dsimp only [ReachD]; rw [Nat.sub_self]; exact hRinit v hv)
    (fun n s hn hR t ht v hv => by
      dsimp only [ReachD] at hR ⊢
      have heq : qFuel - n = (qFuel - (n + 1)) + 1 := by omega
      rw [heq]
      exact hRstep (qFuel - (n + 1)) s (by omega) hR t ht v hv)
    hQinit
    (fun n t s hn ht hR => hQstep (qFuel - (n + 1)) t s (by omega) ht hR)
    (fun n s b _ hR => hQfin (qFuel - n) s b (Nat.sub_le _ _) hR)
    (by
      unfold CostedReduction.totalQueries
      simp only [queries_zero, Nat.mul_zero, Nat.add_zero, le_rfl])
    (fun _ => oa) (fun _ => hQ) (fun _ => hG)⟩

end TwoKindSim

/-! ## §4. Per-Tag `auPTagCapG` / `auMkCapG` / `auHmCapG` & Canonical `pqPrfMkIface` / `pqPrfHmacIface` Leaves -/

section CanonChalLeaves

/-- Per-tag native answer cap on `AuthPTag`: `cap` (`2 ^ 23`) on the 4 variable-output SPQR/AEAD
tags, and `2 ^ 17` (`131,072`, matching `pqPrimAnsBudget` for unconditional `PQ-AU-RES-*` halting!)
on all 15 fixed-output tags. -/
@[expose] def auPTagCapG (cap : Nat) : AuthPTag → Nat
  | .inr (.spqrInitSend _ _) => cap
  | .inr (.spqrInitRecv _ _) => cap
  | .inr (.aeadEnc _ _ _) => cap
  | .inr (.aeadDec _ _ _) => cap
  | _ => 2 ^ 17

theorem compLen_pqECNatReSampG_eq' {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen E (pqECNatReSampG w hw f hI Sr capG) cm =
        compLen E (pqECNatReSamp w hw f hI Sr cap) cm :=
  PqCanonSimHoles.compLen_pqECNatReSampG_eq E w hw f hI Sr capG cap

theorem compReq_pqECNatReSampG_eq' {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compReq E (pqECNatReSampG w hw f hI Sr capG) cm =
        compReq E (pqECNatReSamp w hw f hI Sr cap) cm :=
  PqCanonSimHoles.compReq_pqECNatReSampG_eq E w hw f hI Sr capG cap

theorem compLen_pqECNatPrfMkG_eq (w : Nat) (hw6 : 6 ≤ w) (capG : pqPrfMkIface.Tag → Nat) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) Γ t) :
    compLen (pqAuthEMF w) (pqECNatPrfMkG w hw6 capG) cm =
      compLen (pqAuthEMF w) (pqECNatPrfMk w hw6 cap) cm := by
  dsimp only [pqECNatPrfMkG, pqECNatPrfMk]
  exact compLen_pqECNatReSampG_eq' (pqAuthEMF w) w (by omega) (pqBaseSampFn w (by omega)) rfl
    (pqPrfMkQuerySer hw6) capG cap cm

theorem compReq_pqECNatPrfMkG_eq (w : Nat) (hw6 : 6 ≤ w) (capG : pqPrfMkIface.Tag → Nat) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) Γ t) :
    compReq (pqAuthEMF w) (pqECNatPrfMkG w hw6 capG) cm =
      compReq (pqAuthEMF w) (pqECNatPrfMk w hw6 cap) cm := by
  dsimp only [pqECNatPrfMkG, pqECNatPrfMk]
  exact compReq_pqECNatReSampG_eq' (pqAuthEMF w) w (by omega) (pqBaseSampFn w (by omega)) rfl
    (pqPrfMkQuerySer hw6) capG cap cm

theorem compLen_pqECNatPrfHmacG_eq (w : Nat) (hw : 0 < w)
    (capG : pqPrfHmacIface.Tag → Nat) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) Γ t) :
    compLen (pqAuthEMF w) (pqECNatPrfHmacG w hw capG) cm =
      compLen (pqAuthEMF w) (pqECNatPrfHmac w hw cap) cm := by
  dsimp only [pqECNatPrfHmacG, pqECNatPrfHmac]
  exact compLen_pqECNatReSampG_eq' (pqAuthEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqPrfHmacQuerySer hw) capG cap cm

theorem compReq_pqECNatPrfHmacG_eq (w : Nat) (hw : 0 < w)
    (capG : pqPrfHmacIface.Tag → Nat) (cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) Γ t) :
    compReq (pqAuthEMF w) (pqECNatPrfHmacG w hw capG) cm =
      compReq (pqAuthEMF w) (pqECNatPrfHmac w hw cap) cm := by
  dsimp only [pqECNatPrfHmacG, pqECNatPrfHmac]
  exact compReq_pqECNatReSampG_eq' (pqAuthEMF w) w hw (pqBaseSampFn w hw) rfl
    (pqPrfHmacQuerySer hw) capG cap cm

private theorem canonAuthPTagQuery_qfit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (fTag : AuthPTag → I.Tag)
    (hdom : ∀ t, I.dom (fTag t) = t.dom)
    (hQ : ∀ (t : AuthPTag) (x : t.dom.denote) (x' : (I.dom (fTag (canonAuthPTag W t))).denote)
      (x0 : (I.dom (fTag t)).denote),
      HEq x0 x → HEq x' x → Q (fTag t) x0 → Q (fTag (canonAuthPTag W t)) x')
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ),
      compQFit Ans Q (inj t e) ρ ↔ ∃ x' : (I.dom (fTag t)).denote, HEq x' (e.eval ρ) ∧ Q (fTag t) x')
    (t : AuthPTag) (ht : AuthPTagInRange W t) (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ)
    (hq : compQFit Ans Q (inj t e) ρ) :
    compQFit Ans Q (canonAuthPTagQuery W inj t e) ρ := by
  obtain ⟨x0, hx0, hQx0⟩ := (hinj t e ρ).mp hq
  have hsame : ∀ (t' : AuthPTag) (e' : Expr pqAtomicOps Γ t'.dom),
      t' = canonAuthPTag W t → HEq (e'.eval ρ) (e.eval ρ) → compQFit Ans Q (inj t' e') ρ := by
    rintro _ e' rfl he'
    have hden : (canonAuthPTag W t).dom.denote = (I.dom (fTag (canonAuthPTag W t))).denote :=
      congrArg Ty.denote (hdom _).symm
    refine (hinj (canonAuthPTag W t) e' ρ).mpr ⟨cast hden (e'.eval ρ), cast_heq hden _, ?_⟩
    exact hQ t (e.eval ρ) _ x0 hx0 ((cast_heq hden _).trans he') hQx0
  rcases t with t | t
  · cases t with
    | sigSign m =>
      have hev : (widenSigDom m W.sig e).eval ρ = e.eval ρ := by
        unfold widenSigDom
        split_ifs with h
        · cases h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval ht]
      exact hsame _ _ rfl (heq_of_eq hev)
    | sigVerify m =>
      have hev : (widenSigDom m W.sig e).eval ρ = e.eval ρ := by
        unfold widenSigDom
        split_ifs with h
        · cases h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval ht]
      exact hsame _ _ rfl (heq_of_eq hev)
    | hkdfDerive96 m =>
      exact hsame _ _ rfl (heq_of_eq (widenPBE_eval ht e ρ))
    | _ => exact hq
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hq
    | deriveMsgKeys s =>
      have hev : (widenDmkDom s W.dmk e).eval ρ = e.eval ρ := by
        unfold widenDmkDom; split_ifs with h
        · cases h; rfl
        · simp only [Expr.eval, Env.get]
          rcases e.eval ρ with ⟨k, _ | bs⟩ <;> [rfl; simp only [Expr.eval, Env.get, widenPBE_eval ht]]
      exact hsame _ _ rfl (heq_of_eq hev)
    | spqrInitSend p c =>
      dsimp only [canonAuthPTagQuery]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact hq
      · exact ⟨hsame _ _ rfl HEq.rfl, fun _ _ => trivial⟩
    | spqrInitRecv p c =>
      have hev : (widenSpqrRecvDom c W.spqrRecvC e).eval ρ = e.eval ρ := by
        unfold widenSpqrRecvDom; split_ifs with h
        · cases h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval ht.2]
      dsimp only [canonAuthPTagQuery]
      split_ifs with hp
      · subst hp; exact hsame _ _ rfl (heq_of_eq hev)
      · exact ⟨hsame _ _ rfl (heq_of_eq hev), fun _ _ => trivial⟩
    | aeadEnc a m c =>
      have hev : (widenAeadDom a m W.encA W.encM e).eval ρ = e.eval ρ := by
        unfold widenAeadDom; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval ht.1, widenPBE_eval ht.2.1]
      dsimp only [canonAuthPTagQuery]
      split_ifs with hc
      · subst hc; exact hsame _ _ rfl (heq_of_eq hev)
      · exact ⟨hsame _ _ rfl (heq_of_eq hev), fun _ _ => trivial⟩
    | aeadDec a c m =>
      have hev : (widenAeadDom a c W.decA W.decC e).eval ρ = e.eval ρ := by
        unfold widenAeadDom; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval ht.1, widenPBE_eval ht.2.1]
      dsimp only [canonAuthPTagQuery]
      split_ifs with hm
      · subst hm; exact hsame _ _ rfl (heq_of_eq hev)
      · exact ⟨hsame _ _ rfl (heq_of_eq hev), fun _ _ => trivial⟩

/-- **`gsupp` inclusion for `reSampC f (canonPrfMkC W c)`** (delegates to
`CanonAuthLeafOK.gsupp_canonPrfMkReSamp_subset`). -/
theorem gsupp_canonMkReSamp_subset (f : SampFn pqPrfMkIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqPrfMkIface.smp.samp s x))
    (W : CanonWidths) (capG : pqPrfMkIface.Tag → Nat)
    (hcapL : ∀ t, capG (.inl (canonAuthPTag W t)) ≤ capG (.inl t))
    (hcapR : ∀ s, capG (.inr W.prfMk) ≤ capG (.inr s))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hR : QueriesIn (PrfMkTagInRange W) c) (ρ : Env Γ) :
    let Ans := nativeAnsAG (I := pqPrfMkIface) pqPrfMkAnsBridge capG
    gsupp (reSampI pqPrfMkIface f) Ans (wireEval (reSampC f (canonPrfMkC W c)) ρ) ⊆
      gsupp pqPrfMkIface Ans (wireEval c ρ) :=
  gsupp_canonPrfMkReSamp_subset f hfs W capG
    (fun g => by rcases g with t0 | s; exact hcapL t0; exact hcapR s) c hR ρ

private theorem authDomShort_canon (W : CanonWidths) {B_msg B_pt B_ct : Nat} (t : AuthPTag)
    (x : t.dom.denote) (x' : (canonAuthPTag W t).dom.denote) (hx : HEq x' x) :
    AuthDomShort B_msg B_pt B_ct t x → AuthDomShort B_msg B_pt B_ct (canonAuthPTag W t) x' := by
  rcases t with t | t
  · cases t <;> (intro _; trivial)
  · cases t with
    | spqrInitSend p c =>
      cases hx; intro h; exact h
    | spqrInitRecv p c =>
      cases hx; intro h; exact h
    | aeadEnc a m c =>
      cases hx; intro h; exact h
    | aeadDec a c m =>
      cases hx; intro h; exact h
    | _ => intro _; trivial

/-- **`compQFit` (`AuthMkDomShort`) transfer to `reSampC f (canonPrfMkC W c)`**! -/
theorem compQFit_canonMkReSamp (f : SampFn pqPrfMkIface)
    (hf : ∀ s x, support (f s x) = support (pqPrfMkIface.smp.samp s x))
    (W : CanonWidths) (capG : pqPrfMkIface.Tag → Nat)
    (hcapL : ∀ t, capG (.inl (canonAuthPTag W t)) ≤ capG (.inl t))
    (hcapR : ∀ s, capG (.inr W.prfMk) ≤ capG (.inr s))
    {B_msg B_pt B_ct : Nat} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hR : QueriesIn (PrfMkTagInRange W) c) (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqPrfMkAnsBridge capG) (AuthMkDomShort B_msg B_pt B_ct) c ρ) :
    compQFit (I := reSampI pqPrfMkIface f)
      (nativeAnsAG (I := pqPrfMkIface) pqPrfMkAnsBridge capG) (AuthMkDomShort B_msg B_pt B_ct)
      (reSampC f (canonPrfMkC W c)) ρ := by
  let Ans := nativeAnsAG (I := pqPrfMkIface) pqPrfMkAnsBridge capG
  let Q := AuthMkDomShort B_msg B_pt B_ct
  rw [compQFit_reSampC_iff f hf Ans Q]
  refine CompSim.qfit (L := fun {Γ'} {t'} (c1 c2 : Comp pqAtomicOps pqPrfMkIface Γ' t') =>
      (∀ ρ' : Env Γ', gsupp pqPrfMkIface Ans (wireEval c2 ρ') ⊆
        gsupp pqPrfMkIface Ans (wireEval c1 ρ')) ∧
      (∀ ρ' : Env Γ', compQFit Ans Q c1 ρ' → compQFit Ans Q c2 ρ'))
    Ans Ans Q Q (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_mapQueryComp_inL (fun g e => canonPrfMkQuery W g e) (PrfMkTagInRange W)
      (fun s e => ⟨fun ρ' y hy => hy, fun _ h => h⟩)
      (fun g hg e => ⟨?_, ?_⟩) c hR) ρ hq
  · intro ρ'
    rcases g with t0 | s
    · exact canonAuthPTagQuery_gsupp_raw pqPrfMkAnsBridge W capG Sum.inl
        (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
        (fun t' e' ρ'' y hy => gsupp_query_inr_subset Ans (Sum.inl t') (e'.eval ρ'') hy)
        (fun t' e' ρ'' y hy => mem_gsupp_query Ans (Sum.inl t') (e'.eval ρ'') y hy)
        hcapL t0 hg e ρ'
    · intro y hy
      exact mem_gsupp_query Ans (.inr s) _ y
        (le_trans (gsupp_query_inr_subset Ans (.inr W.prfMk) _ hy) (hcapR s))
  · intro ρ' hq'
    rcases g with t0 | s
    · exact canonAuthPTagQuery_qfit W Ans Q Sum.inl (fun _ => rfl)
        (fun t1 x x' x0 hx0 hx' hQx0 => by
          cases hx0
          exact authDomShort_canon W t1 x x' hx' hQx0)
        (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e')
        (fun t' e' ρ'' => ⟨fun h => ⟨e'.eval ρ'', HEq.rfl, by simpa only [compQFit] using h⟩,
          fun ⟨x', hx', hQ'⟩ => by cases hx'; exact hQ'⟩)
        t0 hg e ρ' hq'
    · trivial

/-- **`compFitsW` transfer to `reSampC f (canonPrfMkC W c)`** under `AuthPrfMkArgLen N`
(delegates to `CanonAuthLeafOK.compFitsW_canonPrfMkReSamp`). -/
theorem compFitsW_canonMkReSamp (f : SampFn pqPrfMkIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqPrfMkIface.smp.samp s x))
    (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val) (capG : pqPrfMkIface.Tag → Nat)
    (hcapL : ∀ t, capG (.inl (canonAuthPTag W t)) ≤ capG (.inl t))
    (hcapR : ∀ s, capG (.inr W.prfMk) ≤ capG (.inr s))
    {w N : Nat} (hN64 : WidenRoom w (N + 64))
    (hCapRoom : ∀ t : AuthPTag, WidenRoom w (capG (.inl (canonAuthPTag W t)) / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hR : QueriesIn (PrfMkTagInRange W) c) (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqPrfMkAnsBridge capG) (AuthPrfMkArgLen N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqPrfMkAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqPrfMkIface f) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge f) capG)
      (reSampC f (canonPrfMkC W c)) ρ :=
  compFitsW_canonPrfMkReSamp f hfs W hMk capG
    (fun g => by rcases g with t0 | s; exact hcapL t0; exact hcapR s)
    hN64 hCapRoom c hR ρ hq hc

end CanonChalLeaves

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
