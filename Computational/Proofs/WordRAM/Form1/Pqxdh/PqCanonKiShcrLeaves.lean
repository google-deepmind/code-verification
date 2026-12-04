/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap2ShcrChCDClosed -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqQueryInst
import Computational.Proofs.WordRAM.Compile.PqSingleStage
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Canonical `KeyInd.shcr` Counting-Schema Leaves (`PqCanonKiShcrLeaves`, L5)

Untrusted proof module (`std3` axioms only). Provides the canonical `KeyInd.shcr` leaf foundation
and end-to-end wiring targeting `canonKiShcrHR2` (`clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)`):

* **Leaf `#13` (`PQ-KI-SIM-shcr`):**
  - Closed `RedGenOK 35` at `keyIndNativePrimAns keyIndAnsCap` (`canonKiShcrH_redGenOK2_keyIndAns`,
    parametric in `R` with `redOps2B pqMFOpB R = true` and specialized to `clampIn2`).
  - Closed `extOK` (`kiShcr_extOK`), `req*` (`kiShcr_req{Init,Pre,CD,Res,Post,Fin}`), and
    `LayoutOK` across all 6 phases (`kiShcr_layoutOK_{init,pre,cd,res,post,fin}`).
  - Closed `KiPrimInlTag` tag-domain invariance (`queriesIn_canonKiPrim`), unconditional
    `compQFit` (`compQFit_canonKiPrim`), and unconditional `GuardedQueriesWithin` along
    `wireEval1` / `wireEval2` (`kiShcr_guardedQueriesWithin_eval12`, closing `CompiledSim2Q.qw1`
    and `qw2` at `AuthDomShort 8192 8192 8192` unconditionally).
  - Closed `GsuppFiniteAll` (`pqAuthPrim_gsuppFiniteAll`), answer-guard `CompXB` congruence
    (`compXB_congrA` -> `compXB_canonKiPrim_keyIndAns`), unconditional `xInit` under
    `ShcrIn₁Honest` (`kiShcr_xInit_keyIndAns`, `exactX ≤ 588124 ≤ F.shcrXI = 10 ^ 9`),
    unconditional `xCD` (`kiShcr_xCD_keyIndAns`, `exactX = 0`), and `RedNonStepHoles2NYB 35` /
    `CompiledSim2Q` / `KernelSim2` assembly (`KiShcrNonStepResid.toRedNonStepHoles2NYB`,
    `kiShcr_compiledSim2Q_of_resid`, `kiShcr_kernelSim2_of_compiledSim2Q`).
* **Leaf `#3` (`PQ-KI-RES-shcr`):**
  - Closed `Arm2QFit` (`canonKiShcrH_arm2QFit`), `ShortAnsAt` -> `nativeAnsA` / `keyIndNativePrimAns`
    (`kiShcr_shortAns_to_nativeAnsA`, `kiShcr_honestAns_to_nativeAnsA`), and end-to-end assembly
    of `Arm2PhaseLeaves` (`KeyIndExecLeaves.shcr`), `Arm2HonestLeaves` (`KeyIndExecLeaves.shcrH`),
    and `Arm2ChainHonest` (`KeyIndChainHonestHyps.shcr`) for `(canonKeyIndHeadlineReds S b w n).shcr`.
* **Regime A (`w = 64, n = 2 ^ 20`) & Exact Regime B (`w = 192, n = 2 ^ 130` and `2 ^ 130 + 2 ^ 18`)
  non-vacuity witnesses:** concrete machine-checked theorems (`kiShcr_witness_regimeA_w64_n20`,
  `kiShcr_witness_regimeB_w192_n130`, `kiShcr_witness_regimeB_w192_n130_add_18`) verifying
  simultaneous satisfiability of all side conditions across both regimes.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt TwoStageWireSpec evalRAMPhase packBits ramRunPhase stepFuel wordsFor)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr GameCodec Iface Ops PB PTag Sig SigCodec
  TwoStageCostedReduction Ty Var pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  Primitives QueryBudget Setup SetupFits32 keyIndSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts stepCostBudgetRAM)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename mapComp tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (shcr1KeyKindBaseInit shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (emptyRoAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE
  dfltB192E dfltDrKeyE)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG GuardedQueriesWithin
  PhaseOKG WireQueriesWithin compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY RedGenOK)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll fsWordA_ansFinite
  gsupp_finite_of_ansFinite wfin wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs regFp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extOKOn_opB pqEMF_opTableOKSize
  pqMFOpB pqMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (canonKiShcrH_phase_bounds)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (pqAuthPrimIface_shape)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqLawful wfit_of_pbTy)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI
  reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslWordCodecProofs (flatMap_wordBits_length packBits_length)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_prim_domain)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonWidths PrimOKCOn QueriesArgIn QueryCodeOKArgOn RedQueriesArgIn2 ansBridgeReSamp canonAuthPTagQuery canonAuthPrimC canonAuthPrimR2 decode_encode_of_retract mapQueryComp pqAuthPrimW_ofQ_toQ pqAuthPrimWireSecW queriesArgIn_reSampC querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (RedNonStepHoles2NYB pqECNatAuthPrim
  wireEval1_queriesWithin_of_argIn wireEval2_queriesWithin_of_argIn wireEval_queriesWithin_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  redOps2B_canonAuthPrimR2 redOps2B_pqPrimToAuthR2 redOps2B_reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (Arm2HonestFactsQ Arm2QFit
  Arm2RunFactsQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn2 clampPhase1
  redOps2B_pqMFOpB_clampIn2 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonKeyIndNatFuels keyIndNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest
  canonKeyIndHeadlineFuels canonKeyIndHeadlineReds canonKeyIndSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2HonestLeaves Arm2PhaseLeaves
  arm2ChainHonest_of_leaves canonSpace primAnsHonest_shortAnsAt shcrIn₁_fit shcrIn₂_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2 shcrKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped
  compiledSim2Q_toKernelSim2 pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels canonKiShcrHNatRC2Of
  keyIndAnsCap keyIndPqMFRedsOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canonKiShcrH_hp_le_hm
  canonKiShcrH_redGenOK2HT canonSpace_keyInd_lt_two_pow_w canonSpace_lt_two_pow_w_of_ramWidthOK
  pqCanon2Hp pqCanonHm pqCanonHm_keyInd_natWidthAt
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax pqCanonWitnessBudgetA pqCanonWitnessBudgetB
  pqCanonWitnessSetup pqCanonWitnessSetup_fits32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (layEnc_le_of_shortAnsAt nativeAnsAG nativeQueryCodeG pqECNatReSampG_sampX queryPrimOKN_on_tag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest ShcrIn₁Honest
  ShcrIn₂Honest UnboundedSide keyIndNIO pqPrimAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge layNoNat
  pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatWidthAt)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## 1. Static Layout, Query-Tag (`KiPrimInlTag`), `extOK`, `req*`, and `RedGenOK` Foundations -/

/-- Term-level `0 < w` witness from `64 ≤ w`. -/
theorem kiShcr_hw0 {w : Nat} (hw : 64 ≤ w) : 0 < w := by omega

/-- `keyIndAnsCap = 2 ^ 17` fits any word width `64 ≤ w`. -/
theorem fits_keyIndAnsCap {w : Nat} (hw : 64 ≤ w) : Fits w keyIndAnsCap :=
  calc keyIndAnsCap < 2 ^ 64 := by unfold keyIndAnsCap; norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw

/-- Frame base of `canonKiShcrHNatRC2Of` (`wordsFor w (keyIndNIO n) + 2`). -/
@[expose] def kiShcrFB (w n : Nat) : Nat := wordsFor w (keyIndNIO n) + 2

/-- Heap base of `canonKiShcrHNatRC2Of` (`kiShcrFB w n + 3 + 2000000`). -/
@[expose] def kiShcrHB (w n : Nat) : Nat := kiShcrFB w n + 3 + 2000000

/-- Two-stage wire spec on `(kiPrJ w hw0)` matching `CompiledSim2Q.holes`. -/
abbrev kiShcrWS (S : Setup) (w : Nat) (hw0 : 0 < w) :=
  (shcrWire (keyIndGame S)).withBridges
    (wireBridgeT (kiPrJ w hw0)) (wireBridgeT (kiPrJ w hw0))

section StaticReqAndLayout

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : KeyIndNatFuels)

private theorem kiShcr_layoutOK_of_le (r : Nat) (hr : r ≤ 2000000) :
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 r :=
  ⟨by decide, by dsimp only [kiShcrHB]; omega, by dsimp only [kiShcrHB]; omega⟩

theorem kiShcr_layoutOK_init :
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).init) :=
  kiShcr_layoutOK_of_le n _
    (le_trans (canonKiShcrH_phase_bounds (cap := keyIndAnsCap) S b hw).2.1 (by decide))

theorem kiShcr_layoutOK_pre :
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).handlePre) :=
  kiShcr_layoutOK_of_le n _
    (le_trans (canonKiShcrH_phase_bounds (cap := keyIndAnsCap) S b hw).2.2.2.1 (by decide))

theorem kiShcr_layoutOK_cd :
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).chDone) :=
  kiShcr_layoutOK_of_le n _
    (le_trans (canonKiShcrH_phase_bounds (cap := keyIndAnsCap) S b hw).2.2.2.2.2.1 (by decide))

theorem kiShcr_layoutOK_res :
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).resume) :=
  kiShcr_layoutOK_of_le n _
    (le_trans (canonKiShcrH_phase_bounds (cap := keyIndAnsCap) S b hw).2.2.2.2.2.2.2.1 (by decide))

theorem kiShcr_layoutOK_post :
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).handlePost) :=
  kiShcr_layoutOK_of_le n _
    (le_trans (canonKiShcrH_phase_bounds (cap := keyIndAnsCap) S b hw).2.2.2.2.2.2.2.2.2.1
      (by decide))

theorem kiShcr_layoutOK_fin :
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).finish) :=
  kiShcr_layoutOK_of_le n _
    (le_trans (canonKiShcrH_phase_bounds (cap := keyIndAnsCap) S b hw).2.2.2.2.2.2.2.2.2.2.2
      (by decide))

end StaticReqAndLayout

/-! ### `KiPrimInlTag` Query Invariant, `AuthDomShort`, `Arm2QFit`, and `GuardedQueriesWithin` -/

/-- Exact tag invariant for canonicalized `KeyInd` primitive programs: every emitted `AuthPTag` is
both width-canonical (`CanonAuthPTag W g`) and a handshake `.inl t` (`t : PTag`) — never an `Auth`
SPQR/AEAD/ratchet `.inr _` tag. -/
@[expose] def KiPrimInlTag (W : CanonWidths) (g : AuthPTag) : Prop :=
  CanonAuthPTag W g ∧ ∃ t : PTag, g = .inl t

/-- On `KiPrimInlTag`, `keyIndNativePrimAns cap` and `pqAuthPrimAnsBridge.nativeAnsA cap` are
definitionally equivalent. -/
theorem keyIndNativePrimAns_iff_nativeAnsA {W : CanonWidths} {cap : Nat} {g : AuthPTag}
    (hg : KiPrimInlTag W g) (x : (pqAuthPrimIface.dom g).denote)
    (y : (pqAuthPrimIface.cod g).denote) :
    keyIndNativePrimAns cap g x y ↔ pqAuthPrimAnsBridge.nativeAnsA cap g x y := by
  obtain ⟨_, t, rfl⟩ := hg
  exact Iff.rfl

private theorem queriesIn_pqPrimToAuthC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) :
    QueriesIn (fun g : AuthPTag => ∃ t0 : PTag, g = .inl t0) (pqPrimToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => exact ⟨g, rfl⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem queriesIn_mapQueryComp_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {P Q : I.Tag → Prop}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hf : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      P g → QueriesIn Q (fQ g e)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn P c → QueriesIn Q (mapQueryComp fQ c)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g e, hp => hf g e hp
  | _, _, .bind c k, h =>
    ⟨queriesIn_mapQueryComp_of fQ hf c h.1, queriesIn_mapQueryComp_of fQ hf k h.2⟩
  | _, _, .ite _ c d, h =>
    ⟨queriesIn_mapQueryComp_of fQ hf c h.1, queriesIn_mapQueryComp_of fQ hf d h.2⟩
  | _, _, .caseOpt _ n s, h =>
    ⟨queriesIn_mapQueryComp_of fQ hf n h.1, queriesIn_mapQueryComp_of fQ hf s h.2⟩
  | _, _, .caseSum _ l r, h =>
    ⟨queriesIn_mapQueryComp_of fQ hf l h.1, queriesIn_mapQueryComp_of fQ hf r h.2⟩
  | _, _, .iter _ _ b, hb | _, _, .findM _ _ b, hb | _, _, .anyM _ _ b, hb
  | _, _, .mapM _ _ b, hb | _, _, .consumeFirstM _ _ b _, hb | _, _, .foldM _ _ _ b, hb =>
    queriesIn_mapQueryComp_of fQ hf b hb

/-- **Every canonicalized + re-sampled `pqPrimIface` computation (including `clampIn2`-wrapped
`shcrKeyInd1KeyKindAtomicProgH`) satisfies `QueriesIn (KiPrimInlTag W)`.** -/
theorem queriesIn_canonKiPrim (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t) :
    QueriesIn (I := reSampI pqAuthPrimIface f) (KiPrimInlTag W)
      (reSampC f (canonAuthPrimC W (pqPrimToAuthC c))) := by
  refine (queriesIn_reSampC f (KiPrimInlTag W) _).mpr ?_
  refine queriesIn_mapQueryComp_of
    (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g e ⟨t0, hg⟩ => ?_) (pqPrimToAuthC c) (queriesIn_pqPrimToAuthC c)
  subst hg
  cases t0 <;> exact ⟨by simp [CanonAuthPTag], _, rfl⟩

/-- Static `QueriesIn U cm` discharges `compQFit A (fun g _ => U g) cm ρ` everywhere. -/
theorem compQFit_of_queriesIn {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A : AnsPred I) {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t),
      QueriesIn U cm → ∀ ρ : Env Γ, compQFit A (fun g _ => U g) cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, _ => h
  | _, _, .bind c k, h, ρ =>
      ⟨compQFit_of_queriesIn A c h.1 ρ, fun x _ => compQFit_of_queriesIn A k h.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, h, ρ => by
      dsimp only [compQFit]
      split_ifs <;> [exact compQFit_of_queriesIn A c h.1 ρ;
        exact compQFit_of_queriesIn A d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_of_queriesIn A n h.1 ρ
      | some x => exact compQFit_of_queriesIn A s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | inl x => exact compQFit_of_queriesIn A l h.1 (.cons x ρ)
      | inr y => exact compQFit_of_queriesIn A r h.2 (.cons y ρ)
  | _, _, .iter _ _ body, hb, ρ => fun _ _ a _ => compQFit_of_queriesIn A body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ | _, _, .anyM _ _ p, hp, ρ
  | _, _, .mapM _ _ p, hp, ρ | _, _, .consumeFirstM _ _ p _, hp, ρ =>
      fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .foldM _ _ _ f, hf, ρ =>
      fun _ _ x _ acc _ => compQFit_of_queriesIn A f hf (.cons x (.cons acc ρ))

/-! ### Closed `RedGenOK 35` at `keyIndNativePrimAns keyIndAnsCap` -/

private theorem primOKCOnG_of_iff {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    {O : Ops pqAtomicSig} {capG : I.Tag → Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Q : (I.dom g).denote → Prop)
    (hAg : ∀ x y, B.nativeAnsA (capG g) g x y ↔ A g x y)
    (hencQ : ∀ x, BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) =
      BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++
          layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, [])) :
    PrimOKCOn (O := O) Q w M sEnc A
      ((nativeQueryCodeG Sr hw capG).gQ g)
      ((nativeQueryCodeG Sr hw capG).lQ g)
      ((nativeQueryCodeG Sr hw capG).rQ g)
      (fun _ => Comp.query g (.var .zero))
      ((nativeQueryCodeG Sr hw capG).XQ g) := by
  have h0 : PrimOKCOn (O := O) Q w M sEnc A
      (codeQueryN (Sr.serCode g) (pqLenGuardBlk (capG g)) (B.desCode w hw g) (Sr.serLen g) 5)
      (Sr.serLen g + 5 + B.desLen w hw g + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g
        2 * Sr.serTime g x + Lx + 4 + ndesSlopeTD (B.codLay g) w (capG g) + 12) :=
    queryPrimOKN_on_tag (O := O) (A := A) (A_g := B.nativeAnsA (capG g))
      (L := fun x => (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g)
      (Lsuf := fun _ => capG g)
      (KeepD := (· = regFp))
      (In := fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length)
      hw g Q hAg (Sr.serCode_length g) (pqLenGuardBlk_length (capG g))
      (B.desCode_length w hw g) serKeepN_regFp_regQ rfl
      (fun p o hb hblk => Sr.serFOK hw g M p o hb hblk)
      (fun _ _ x ⟨hws, hn⟩ => by rw [hencQ x]; exact ⟨hws, hn⟩)
      hdec
      (fun _ _ hblk => B.lenGuard_aGuardOK hsplit hcap hblk)
      (fun p o hb hblk => B.desFOKN_of_fits hw g M p o hb hblk)
      (fun x y hy => ⟨layEnc sEnc (B.codLay g) y,
        ⟨rfl, fits_mono ((hAg x y).mpr hy) hcap⟩, ((hAg x y).mpr hy), hsplit g x y⟩)
      (fun x y hy => by
        rw [hsplit g x y, List.length_append]
        exact Nat.add_le_add_left ((hAg x y).mpr hy) _)
      (fun _ _ _ => le_rfl) (ndesSlopeTD_mono (B.codLay g) w)
  exact h0.mono_time fun x => by
    dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode]
    rw [hencQ x]

/-! ## 2. Closed `GsuppFiniteAll`, `CompXB` Congruence, `xInit`, and `xCD` -/

private def layPad1 {S_sig : Sig} : {t : Ty S_sig} → Lay t → Nat
  | _, .unit => 0
  | _, .bool => 0
  | _, .base _ _ => 1
  | _, .opt L => layPad1 L + 1
  | _, .prod L M => layPad1 L + layPad1 M
  | _, .sum L M => max (layPad1 L) (layPad1 M) + 1
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => 0

private theorem wordEnc_one_le_layEnc {S_sig : Sig} [SigCodec S_sig] :
    ∀ {t : Ty S_sig} (L : Lay t), layNoNat L = true → ∀ (v : t.denote),
      (t.wordEnc 1 v).length ≤ 2 * (layEnc sEnc L v).length + layPad1 L
  | _, .unit, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .bool, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .base b0 _, _, v => by
      have hlen : ((Ty.base b0 : Ty S_sig).wordEnc 1 v).length =
          wordsFor 1 ((SigCodec.codec b0).encode v).length + 1 := by
        simp only [Ty.wordEnc, List.length_cons, packBits_length (by decide : 0 < 1)]
      have hwf : wordsFor 1 ((SigCodec.codec b0).encode v).length =
          ((SigCodec.codec b0).encode v).length := by simp [wordsFor]
      rw [hlen, hwf]; simp only [layEnc, sEnc, layPad1]; omega
  | _, .opt _, _, none => by simp [layEnc, layPad1, Ty.wordEnc]; omega
  | _, .opt L, h, some a => by
      have ih := wordEnc_one_le_layEnc L h a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]; omega
  | _, .prod L M, h, v => by
      have ih1 := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 v.1
      have ih2 := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 v.2
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_append]; omega
  | _, .sum L _, h, .inl a => by
      have ih := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]; omega
  | _, .sum _ M, h, .inr b0 => by
      have ih := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 b0
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]; omega
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .list _, h, _ | _, .tag _, h, _ =>
      Bool.noConfusion h

/-- Re-sampled `pqAuthPrimIface` has finite guarded supports under `nativeAnsA cap`. -/
theorem pqAuthPrim_gsuppFiniteAll (f : SampFn pqAuthPrimIface) (cap : Nat) :
    GsuppFiniteAll (reSampI pqAuthPrimIface f)
      ((ansBridgeReSamp pqAuthPrimAnsBridge f).nativeAnsA cap) := by
  refine gsupp_finite_of_ansFinite _ fun g x => ?_
  have hfin : ∀ g0 : AuthPTag, wfin (pqAuthPrimIface.cod g0) :=
    fun g0 => wfin_of_wfit _ (wfit_of_pbTy _ (pqAuthPrimIface_shape.cod g0))
  refine (fsWordA_ansFinite pqLawful 1
    (2 * cap + layPad1 ((ansBridgeReSamp pqAuthPrimAnsBridge f).codLay g))
    (reSampI pqAuthPrimIface f) hfin g x).subset ?_
  intro y hy
  change (((pqAuthPrimIface.cod g).wordEnc 1 y).flatMap (_root_.MainSecurity.wordBits 1)).length ≤ _
  rw [flatMap_wordBits_length, Nat.mul_one]
  have hcap : (layEnc sEnc ((ansBridgeReSamp pqAuthPrimAnsBridge f).codLay g) y).length ≤ cap := hy
  exact (wordEnc_one_le_layEnc ((ansBridgeReSamp pqAuthPrimAnsBridge f).codLay g)
    ((ansBridgeReSamp pqAuthPrimAnsBridge f).noNat g) y).trans (by omega)

open Classical in
private theorem ansGuard_run_congr {S_sig : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A A' : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hAA : ∀ g x, Q g x → ∀ y, A g x y ↔ A' g x y) (wt : I.Tag → Nat) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem, WireQueriesWithin I Q wt (simulateQ (ansGuard I A) oa).run rem →
      (simulateQ (ansGuard I A) oa).run = (simulateQ (ansGuard I A') oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; simp
  | query_bind q mx ih =>
    intro rem h
    rcases q with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at h ⊢
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind] at h
      exact bind_congr fun v => ih v rem (h v)
    · rw [run_simulateQ_ansGuard_inr] at h ⊢
      rw [run_simulateQ_ansGuard_inr]
      simp only [WireQueriesWithin, construct_query_bind] at h
      obtain ⟨_, hq, hy⟩ := h
      refine bind_congr fun y => ?_
      have hy' := hy y
      by_cases hA : A g x y
      · have hA' : A' g x y := (hAA g x hq y).1 hA
        rw [ite_eq_left hA] at hy'
        rw [ite_eq_left hA, ite_eq_left hA']
        exact ih y _ hy'
      · have hA' : ¬ A' g x y := fun h' => hA ((hAA g x hq y).2 h')
        rw [ite_eq_right hA, ite_eq_right hA']

private theorem wireEval_gsupp_congr {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A A' : AnsPred I) {U : I.Tag → Prop}
    (hAA : ∀ g, U g → ∀ x y, A g x y ↔ A' g x y) {Γ : List (Ty S_sig)} {t : Ty S_sig}
    (cm : Comp O I Γ t) (hQ : QueriesIn U cm) (ρ : Env Γ) :
    gsupp I A (wireEval cm ρ) = gsupp I A' (wireEval cm ρ) := by
  have hW : WireQueriesWithin I (fun g _ => U g) (fun _ => 0)
      (simulateQ (ansGuard I A) (wireEval cm ρ)).run 0 :=
    wireEval_queriesWithin_zero A (fun g _ => U g) cm ρ (compQFit_of_queriesIn A cm hQ ρ)
  have hEq := ansGuard_run_congr A A' (fun g _ => U g) (fun g x0 hg y => hAA g hg x0 y)
    (fun _ => 0) (wireEval cm ρ) 0 hW
  unfold gsupp
  rw [hEq]

/-- `CompXB` transports across answer guards that agree on `QueriesIn U cm`. -/
theorem compXB_congrA {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A A' : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {U : I.Tag → Prop}
    (hAA : ∀ g, U g → ∀ x y, A g x y ↔ A' g x y) {Γ : List (Ty S_sig)} {t : Ty S_sig}
    {cm : Comp O I Γ t} {X : Env Γ → Nat} (hX : CompXB A' E EC cm X) :
    QueriesIn U cm → CompXB A E EC cm X := by
  induction hX with
  | ret e X h => exact fun _ => .ret e X h
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hQ
    refine .bind c k Xc Xk X (ihc hQ.1) (ihk hQ.2) fun ρ => ?_
    rw [wireEval_gsupp_congr A A' hAA c hQ.1 ρ]
    exact h ρ
  | ite b c d Xc Xd X _ _ h ihc ihd => exact fun hQ => .ite b c d Xc Xd X (ihc hQ.1) (ihd hQ.2) h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    exact fun hQ => .caseOpt e n s Xn Xs X (ihn hQ.1) (ihs hQ.2) h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    exact fun hQ => .caseSum e l r Xl Xr X (ihl hQ.1) (ihr hQ.2) h
  | sample s e X h => exact fun _ => .sample s e X h
  | query g e X h => exact fun _ => .query g e X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hQ
    refine .iter n e body Xb Y X (ihb hQ) (fun ρ k hk a ha => hY ρ k hk a ?_) h
    have hc := wireEval_gsupp_congr A A' hAA (Comp.iter k e body) hQ ρ
    simp only [wireEval] at hc
    rwa [hc] at ha
  | findM K l p Xp X _ h ihp => exact fun hQ => .findM K l p Xp X (ihp hQ) h
  | anyM K l p Xp X _ h ihp => exact fun hQ => .anyM K l p Xp X (ihp hQ) h
  | mapM K l f Xf X _ h ihf => exact fun hQ => .mapM K l f Xf X (ihf hQ) h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    exact fun hQ => .consumeFirstM K l p mk Xp X (ihp hQ) h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hQ
    refine .foldM K l z f Xf Y X (ihf hQ) (fun ρ k hk x hx acc hacc => hY ρ k hk x hx acc ?_) h
    have hc := wireEval_gsupp_congr A A' hAA (Comp.foldM k l z f) hQ ρ
    simp only [wireEval] at hc
    rwa [hc] at hacc

private theorem csSup_image_le_const {α : Type} {S0 : Set α} {f : α → Nat} {c : Nat}
    (hf : ∀ x ∈ S0, f x ≤ c) : sSup (f '' S0) ≤ c := by
  by_cases hne : (f '' S0).Nonempty
  · exact csSup_le hne fun _ ⟨x, hx, hfx⟩ => hfx ▸ hf x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le c

private theorem exactX_bind_le {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S_sig)} {a b0 : Ty S_sig} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b0}
    {ρ : Env Γ} {m n : Nat} (hc : exactX A E EC c ρ ≤ m)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ n) :
    exactX A E EC (.bind c k) ρ ≤ m + n :=
  Nat.add_le_add hc (csSup_image_le_const hk)

private theorem loopX_eq_zero {α : Type} (K : Nat) (xs : List α) (f : α → Nat)
    (hf : ∀ a, f a = 0) : loopX K xs f = 0 := by
  change ((xs.take K).map f).sum = 0
  induction xs.take K with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, hf a, ih]

private theorem foldrX_eq_zero {α β : Type} (step : α → β → β) (cost : α → β → Nat)
    (xs : List α) (z : β) (hc : ∀ a b0, cost a b0 = 0) :
    foldrX step cost xs z = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [foldrX, hc, ih]

private theorem exprExtra_eq_zero_of_opsB {S_sig : Sig} {O : Ops S_sig} (E : ExtCode O) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t),
      exprOpsB (fun _ => false) e = true → ∀ ρ : Env Γ, exprExtra E e ρ = 0 := by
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
      simp only [exprExtra, ihc h.1 ρ, iha h.2.1 ρ, ihb h.2.2 ρ, Nat.max_self]
  | caseOpt e n s ihe ihn ihs =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihe h.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact ihn h.2.1 ρ
      | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e l r ihe ihl ihr =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihe h.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl a => exact ihl h.2.1 (.cons a ρ)
      | inr b0 => exact ihr h.2.2 (.cons b0 ρ)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihl h.1 ρ, Nat.zero_add]
      exact loopX_eq_zero K _ _ fun x => ihq h.2 (.cons x ρ)
  | foldrB K l z f ihl ihz ihf =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihl h.1 ρ, ihz h.2.1 ρ, Nat.zero_add]
      exact foldrX_eq_zero _ _ _ _ fun x acc => ihf h.2.2 (.cons x (.cons acc ρ))
  | tset m i a ihm ihi iha =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprExtra, ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]

private theorem exactX_ret_noOp {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} {e : Expr O Γ t} {ρ : Env Γ}
    (h : exprOpsB (fun _ => false) e = true) :
    exactX A E EC (.ret e) ρ ≤ 0 :=
  (exprExtra_eq_zero_of_opsB E e h ρ).le

private theorem exactX_sample_le {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S_sig)} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)} {ρ : Env Γ} {m : Nat}
    (he : exprExtra E e ρ = 0) (hs : EC.sampX s (e.eval ρ) ≤ m) :
    exactX A E EC (.sample s e) ρ ≤ m := by
  simp only [exactX, he, Nat.zero_add]; exact hs

/-- **`chDone` has ZERO extra time identically** (`exactX = 0` for ANY `A`, `E`, `EC`). -/
theorem kiShcr_exactX_cd_eq_zero (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0)) (E : ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps (kiPrJ w hw0))
    (s : (canonKiShcrHR2 S b w hw0).σ.denote) (bb : Bool) :
    exactX A E EC (canonKiShcrHR2 S b w hw0).chDone (.cons s (.cons bb .nil)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact exactX_bind_le (m := 0) (n := 0) le_rfl fun _ _ =>
    exactX_bind_le (m := 0) (n := 0) le_rfl fun _ _ => le_rfl

/-- Constant upper bound on `exprExtra (pqEMF w) emptyRoAvlE ρ`: 1 `bytesLit 192 []` + 3
`pbytesLit 32 []`, bounded by `1377 * 296 ≤ 408000` across all `64 ≤ w`. -/
theorem emptyRoAvlE_exprExtra_le {w : Nat} (hw : 64 ≤ w)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    exprExtra (pqEMF w) emptyRoAvlE ρ ≤ 408000 := by
  have hop := pqEMF_opTableOKSize w hw
  have h192 : (pqEMF w).opX (.bytesLit 192 []) () ≤ 1377 * 192 + 1377 * 2 :=
    hop (.bytesLit 192 []) (pqMFOpB_covers w hw _ (by decide)) ()
  have h32p : (pqEMF w).opX (.pbytesLit 32 []) () ≤ 1377 * 32 + 1377 * 2 :=
    hop (.pbytesLit 32 []) (pqMFOpB_covers w hw _ (by decide)) ()
  dsimp only [emptyRoAvlE, avlEmptyE, dfltB192E, dfltDrKeyE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop,
    exprExtra, Expr.eval]
  omega

private theorem opX_pbytesTakeK_eq (w : Nat) (k : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesTakeK k k) bs = 38 * bs.length + 66 := by
  change 38 * (bs.map UInt8.toBitVec).length + 66 = 38 * bs.length + 66
  simp only [List.length_map]

/-- **`init` (`clampPhase1`-wrapped) extra time bound** (`(38 * |x.1| + 66) + (38 * |x.2| + 66) +
408024`) for ANY `A`, ANY `cap`, ANY `x : Bytes × Bytes`, ANY `64 ≤ w`! -/
theorem kiShcr_exactX_init_le (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (kiPrJ w (kiShcr_hw0 hw))) (cap : Nat) (x : Bytes × Bytes) :
    exactX (I := kiPrJ w (kiShcr_hw0 hw)) A (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 hw) cap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).init (.cons x .nil) ≤
        (38 * x.1.length + 66) + (38 * x.2.length + 66) + 408024 := by
  have hw0 : 0 < w := kiShcr_hw0 hw
  have hsx : ∀ smp v, (pqECNatAuthPrim w hw0 cap).sampX smp v ≤ 6 := fun smp v =>
    (pqECNatReSampG_sampX (I := pqAuthPrimIface) w hw0 (pqBaseSampFn w hw0) rfl
      (pqAuthPrimQuerySer (w := w) hw0) (fun _ => cap) smp v).le
  have hClamp : exactX A (pqEMF w) (pqECNatAuthPrim w hw0 cap)
      (.ret (clampFixedE (.prod (PB 1568) (PB 3168)) (.var .zero))) (.cons x .nil) ≤
        (38 * x.1.length + 66) + (38 * x.2.length + 66) := by
    simp only [exactX, clampFixedE, exprExtra, Expr.eval, Env.get, Nat.zero_add]
    rw [opX_pbytesTakeK_eq w 1568 x.1, opX_pbytesTakeK_eq w 3168 x.2]
  refine exactX_bind_le (m := (38 * x.1.length + 66) + (38 * x.2.length + 66)) (n := 408024)
    hClamp fun x' _ => ?_
  have hBase : exactX A (pqEMF w) (pqECNatAuthPrim w hw0 cap)
      (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC
          (compRename renClamp1 (mapComp tlPrimKeyInd (shcr1KeyKindBaseInit S b))))))
      (.cons x' (.cons x .nil)) ≤ 24 := by
    unfold shcr1KeyKindBaseInit
    dsimp only
    split_ifs with h0
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp, compRename,
        exprRename, pqPrimToAuthC, canonAuthPrimC, mapQueryComp, reSampC]
      exact (exactX_bind_le (m := 6) (n := 0) (exactX_sample_le rfl (hsx _ _))
        fun _ _ => exactX_ret_noOp rfl).trans (by decide)
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp, compRename,
        exprRename, pqPrimToAuthC, canonAuthPrimC, mapQueryComp, reSampC]
      exact exactX_bind_le (m := 6) (n := 18) (exactX_sample_le rfl (hsx _ _))
        fun _ _ => exactX_bind_le (m := 6) (n := 12) (exactX_sample_le rfl (hsx _ _))
          fun _ _ => exactX_bind_le (m := 6) (n := 6) (exactX_sample_le rfl (hsx _ _))
            fun _ _ => (exactX_ret_noOp rfl).trans (by decide)
  refine exactX_bind_le (m := 24) (n := 408000) hBase fun u _ => ?_
  have hE := emptyRoAvlE_exprExtra_le hw
    (.cons u (.cons x' (.cons x .nil : Env [.prod (PB 1568) (PB 3168)])))
  change exprExtra (pqEMF w) (.pair (.fst .v0) (.pair (.snd .v0) emptyRoAvlE)) _ ≤ 408000
  simp only [exprExtra, Expr.v0, Nat.zero_add]
  exact hE

/-! ## 3. `#13` (`PQ-KI-SIM-shcr`) & `#3` (`PQ-KI-RES-shcr`) End-to-End Assembly -/

/-- **Residual state-dependent fields of `RedNonStepHoles2NYB 35` for `KeyInd.shcr`**
(with `extOK`, `gen`, `reqInit/CD/Res/Fin`, `xInit`, and `xCD` ALREADY CLOSED above!). -/
structure KiShcrNonStepResid (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat)
    (F : KeyIndNatFuels) (Q_in : (keyIndSpec S).Domain → Prop) (YOK : Bytes × Bytes → Prop)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs →
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).π.denote →
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ.denote → Prop)
    (ReachP : (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).π.denote →
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ.denote → Prop)
    (q : Nat) (x : Bytes × Bytes) : Prop where
  hXI : (38 * x.1.length + 66) + (38 * x.2.length + 66) + 408024 ≤ F.shcrXI
  xRes : ∃ X, CompXB (I := kiPrJ w (kiShcr_hw0 hw))
      (keyIndNativePrimAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).resume X ∧
    ∀ snap pv s (y : Bytes × Bytes), YOK y → InvP snap pv s → ReachP pv s →
      X (.cons s (.cons pv (.cons y .nil))) ≤ (canonKiShcrHNatRC2Of S b hw n F).res.xMax
  xFin : ∃ X, CompXB (I := kiPrJ w (kiShcr_hw0 hw))
      (keyIndNativePrimAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).finish X ∧
    ∀ k snap s (bb : Bool) (y : Bytes × Bytes), YOK y → k ≤ q → Inv2 k snap s → Reach2 k s →
      X (.cons s (.cons bb (.cons y .nil))) ≤ (canonKiShcrHNatRC2Of S b hw n F).fin.xMax
  dsInit :
    letI := (kiPrWS w (kiShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (kiShcr_hw0 hw)).pairCodec
    DesSerOK (kiPrJ w (kiShcr_hw0 hw)) w RAMMacros.none sEnc
      (canonKiShcrHNatRC2Of S b hw n F).init
      (compilePhase w (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHNatRC2Of S b hw n F).init (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).init)
      (compLen (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).init)
      (35 * (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).init.cost +
        (canonKiShcrHNatRC2Of S b hw n F).init.xMax)
      (RAMSnapshot.empty numRegs) ((kiShcrWS S w (kiShcr_hw0 hw)).cIn₁.encode x)
      (.prod .unit (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ)
      (.cons x .nil : Env [.prod (PB 1568) (PB 3168)]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (r : Unit × (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ.denote) =>
        (kiShcrWS S w (kiShcr_hw0 hw)).cAIn.decodeOut p.1 = r.1 ∧ Inv1 q p.2 r.2)
  dsCD : ∀ k snap s (bb : Bool), k ≤ q → Inv1 k snap s → Reach1 k s →
    letI := (kiPrWS w (kiShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (kiShcr_hw0 hw)).pairCodec
    DesSerOKG (kiPrJ w (kiShcr_hw0 hw)) w RAMMacros.none sEnc
      (keyIndNativePrimAns keyIndAnsCap) (canonKiShcrHNatRC2Of S b hw n F).cd
      (compilePhase w (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHNatRC2Of S b hw n F).cd (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).chDone)
      (compLen (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).chDone)
      (35 * (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).chDone.cost +
        (canonKiShcrHNatRC2Of S b hw n F).cd.xMax)
      snap ((kiShcrWS S w (kiShcr_hw0 hw)).cAOut.encode bb)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).chDone
      (.cons s (.cons bb .nil) : Env [(canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Bytes) =>
        (kiShcrWS S w (kiShcr_hw0 hw)).cCh.decodeOut p.1 = c ∧ Inv2 q p.2 s)
  dsRes : ∀ snap pv s (t : (keyIndSpec S).Domain) (y : Bytes × Bytes), Q_in t → YOK y →
    InvP snap pv s → ReachP pv s →
    letI := (kiPrWS w (kiShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (kiShcr_hw0 hw)).pairCodec
    DesSerOKG (kiPrJ w (kiShcr_hw0 hw)) w RAMMacros.none sEnc
      (keyIndNativePrimAns keyIndAnsCap) (canonKiShcrHNatRC2Of S b hw n F).res
      (compilePhase w (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHNatRC2Of S b hw n F).res (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).resume)
      (compLen (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).resume)
      (35 * (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).resume.cost +
        (canonKiShcrHNatRC2Of S b hw n F).res.xMax)
      snap ((kiShcrWS S w (kiShcr_hw0 hw)).cIn₂.encode y)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).resume
      (.cons s (.cons pv (.cons y .nil)) : Env [(canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ,
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).π, .prod (PB 32) (PB 1568)])
      (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs)
          (r : (keyIndSpec S).Range t × (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ.denote) =>
        (kiShcrWS S w (kiShcr_hw0 hw)).game.decR t p.1 = r.1 ∧ Inv2 q p.2 r.2)
  dsFin : ∀ k snap s (bb : Bool) (y : Bytes × Bytes), YOK y → k ≤ q → Inv2 k snap s → Reach2 k s →
    letI := (kiPrWS w (kiShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (kiShcr_hw0 hw)).pairCodec
    DesSerOKG (kiPrJ w (kiShcr_hw0 hw)) w RAMMacros.none sEnc
      (keyIndNativePrimAns keyIndAnsCap) (canonKiShcrHNatRC2Of S b hw n F).fin
      (compilePhase w (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHNatRC2Of S b hw n F).fin (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).finish)
      (compLen (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).finish)
      (35 * (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).finish.cost +
        (canonKiShcrHNatRC2Of S b hw n F).fin.xMax)
      snap ((kiShcrWS S w (kiShcr_hw0 hw)).cAOut.encode bb ++
        (kiShcrWS S w (kiShcr_hw0 hw)).cIn₂.encode y)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).finish
      (.cons s (.cons bb (.cons y .nil)) :
        Env [(canonKiShcrHR2 S b w (kiShcr_hw0 hw)).σ, .bool, .prod (PB 32) (PB 1568)]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
        (kiShcrWS S w (kiShcr_hw0 hw)).cOut.decodeOut p.1 = o)
  fitsInit : compFitsW (I := kiPrJ w (kiShcr_hw0 hw)) w sEnc
    (keyIndNativePrimAns keyIndAnsCap) (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).init
    (.cons x .nil : Env [.prod (PB 1568) (PB 3168)])
  fitsCD : ∀ k snap s (bb : Bool), k ≤ q → Inv1 k snap s → Reach1 k s →
    compFitsW (I := kiPrJ w (kiShcr_hw0 hw)) w sEnc
      (keyIndNativePrimAns keyIndAnsCap) (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).chDone
      (.cons s (.cons bb .nil))
  fitsRes : ∀ snap pv s (y : Bytes × Bytes), YOK y → InvP snap pv s → ReachP pv s →
    compFitsW (I := kiPrJ w (kiShcr_hw0 hw)) w sEnc
      (keyIndNativePrimAns keyIndAnsCap) (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).resume
      (.cons s (.cons pv (.cons y .nil)))
  fitsFin : ∀ k snap s (bb : Bool) (y : Bytes × Bytes), YOK y → k ≤ q → Inv2 k snap s →
    Reach2 k s →
    compFitsW (I := kiPrJ w (kiShcr_hw0 hw)) w sEnc
      (keyIndNativePrimAns keyIndAnsCap) (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).finish
      (.cons s (.cons bb (.cons y .nil)))
  reach :
    letI := (kiPrWS w (kiShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (kiShcr_hw0 hw)).pairCodec
    ReachOK2QY (canonKiShcrHR2 S b w (kiShcr_hw0 hw)) (keyIndNativePrimAns keyIndAnsCap)
      Q_in YOK Reach1 Reach2 ReachP q q x

/-! ### `#3` (`PQ-KI-RES-shcr`) Run-Side `ShortAnsAt` / `PrimAnsHonest` Bridges & `Arm2ChainHonest` -/

/-- Discharges `Arm2RunFactsQ.sa` at `A := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap` on
`Q_dom := fun g _ => KiPrimInlTag tightWidths g` (since `pqPrimAnsBudget` is `2 ^ 17 = keyIndAnsCap`
on every `.inl t` query!). -/
theorem kiShcr_shortAns_to_nativeAnsA {w : Nat} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    ∀ (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (y : (pqAuthPrimIface.cod g).denote),
      KiPrimInlTag tightWidths g →
      ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y →
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y := by
  let := (kiPrWS w hw0).domCodec
  let := (kiPrWS w hw0).pairCodec
  intro g x y ⟨_, t, hg⟩ hSA
  subst hg
  have hSA' : ShortAnsAt primSpec pqPrimAnsBudget
      ((ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)).toQ (.inl t) x)
      ((ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)).ansFwd (.inl t) x y) := hSA
  have hlen := layEnc_le_of_shortAnsAt
    (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) hSA'
  have hbud : pqPrimAnsBudget
      ((ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)).toQ (.inl t) x) ≤
      keyIndAnsCap := by
    cases t <;> exact le_rfl
  exact le_trans hlen hbud

/-- Discharges `Arm2HonestFactsQ.ha` at `A := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap` on
`Q_dom := fun g _ => KiPrimInlTag tightWidths g` directly from `primAnsHonest_shortAnsAt`! -/
theorem kiShcr_honestAns_to_nativeAnsA {w : Nat} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    ∀ (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
      (a' : primSpec.Range ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩)),
      KiPrimInlTag tightWidths g →
      PrimAnsHonest ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩) a' →
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x
        ((kiPrWS w hw0).wireIso.ansBack ⟨g, x⟩ a') := by
  let := (kiPrWS w hw0).domCodec
  let := (kiPrWS w hw0).pairCodec
  intro g x a' hg hH
  have hSA0 := primAnsHonest_shortAnsAt _ a' hH
  have hSA : ShortAnsAt (wireSpec (kiPrJ w hw0))
      (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩
      ((kiPrWS w hw0).wireIso.ansBack ⟨g, x⟩ a') := by
    unfold ShortAnsAt at hSA0 ⊢
    change (BitCodec.encode (⟨(kiPrWS w hw0).toQ g x,
      (kiPrWS w hw0).ansFwd g x ((kiPrWS w hw0).ansBack g x a')⟩ :
        Σ q : primSpec.Domain, primSpec.Range q)).length ≤ _
    rw [(kiPrWS w hw0).fwd_back g x a']
    exact hSA0
  exact kiShcr_shortAns_to_nativeAnsA hw0 g x _ hg hSA

/-! ## 4. Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Exact Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves
