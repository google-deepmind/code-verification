/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import OuterDFHCost / OuterDFSimHCosts appear in public signatures
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.OuterDFSimHCostCore
import Computational.Proofs.WordRAM.Session.OuterDFSimHCostFs
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds

/-!
# `OuterDFSimHCosts`: per-phase `hCost` for all `OuterDF` reductions (`#53–#59`)

**Not trusted.** Discharges `OuterDFHCost` (`R_re.{init,handle,finish}.cost ≤ outerPhaseCostCap q =
2 ^ 40 * (q + 2)`) for all 7 lifted `DeliverForge` reduction families of
`v1SessionRedsHaltedClamped` (`challSimDF`, `B_cka2/3`, `B_prng2/3`, `B_fs2/3`, `B_cka_u`,
`B_prng_u`, `B_fs_u` — leaves `SESS-ODF-3..9`, `#53–#59`), assembling `OuterDFSimHCosts` for
`OuterDFSimResidualInst.outerDFUnliftSimHoles_of_pkgs`.

* `§1` generic lifts: `outerDF_hCost_of_costs` (via `Fig8PhaseCost.fig8_hCost_of_phaseLe`),
  `handle_cost_le_of_gRedBounded` (`q ≥ 1`: divides `ratchetCostBudget q (q + 5)` by `q` with
  `~266×` slack vs `2 ^ 40 * (q + 2)`), `compile{Sm,Cka,Prng}DFAtomic_phaseLe`, and
  `compileFsMultiDFAtomic_{init,finish}_le` (0-query `substQueryComp_cost_le` — no router-query
  expansion needed on `init`/`finish`).
* `§2` `PhaseLe` / phase cost bounds for all dummy & active `v1SessionRedsPaper` DF fields.
* `§3` epoch-clamped (`v1SessionRedsHaltedClamped`) wrappers covering every `qep : ℕ`, with
  no `qep`/`tL`/`t`/`j` dependence in the cap (`outerPhaseCostCap q = 2 ^ 40 * (q + 2)`).
* `§4` bundled `outerDFSimHCosts : OuterDFSimHCosts …`.

No new constants, no `sorry`/`admit`/`axiom`/`native_decide`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction Expr Comp GameCodec Iface Ops Sig Ty atomicFig8Ops atomicSig
  atomicSamplers bits ckaTargetIface fig8SmCodecDF fig8SmIfaceDF fsaeadHeaderIface prngTargetIface
  AtomicUnifBase)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHCost

open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC ckaQueryC
  compCostW_le_cost_add_excessUB compExcessUB_ret exprExcessUB_bool exprExcessUB_v0
  exprExcessUB_v1 fsQueryC prngQueryC smOpC smQueryC smSampC)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compCostW
  compilePureAuxComp compilePureAuxComp_cost_le compilePureAuxComp_queries_le compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  compileCkaDFAtomic compileFsDFAtomic compilePrngDFAtomic compileSmDFAtomic
  fig8AdaptQDF_cost fig8AdaptRDF_cost fig8CkaOpsShallow fig8SmOpsShallow fig8SplitIn_cost
  fsPureAuxBundle prngPureAuxBundle smDFPureAuxBundle smDFToFig8Adapters smOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic
  fsMultiPureAuxBundle fsMultiQueryC fsMultiQueryC_ch fsMultiQueryC_cr fsMultiQueryC_cs
  fsMultiQueryC_dl fsMultiQueryC_ij fsMultiQueryC_tr fsaeadMultiAtomicIface initRouterStExpr
  routerQueryMacro substQueryComp substQueryComp_cost_le substQueryRed)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyFsDFShallowProg dummyPrngStage2AtomicProg dummyPrngDFShallowProg
  redCKAAuthDFPaperBucketAtomicProg redCKAAuthDFPaperBucketProg_parts_le
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds
  (redFSAuthDFPaperMultiBucketAtomicProg_gRedBounded redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded
   redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed
  coinBranchRed_compCostW redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFPaperMultiBucketAtomicProg_eq_compile
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (ckaOpMacro_cost_le
  const_le_fig8AtomicStepBound)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampDFFsRed
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (PhaseLe PhaseLe.mono
  compilePureAuxRed_phaseLe fig8AtomicStepBound_mono fig8SrcCap fig8_hCost_of_phaseLe
  fig8_q_lt_of_slice twenty_fig8SrcCap_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCostCore (challSimDF'PaperProg_parts_le
  redCKAAuthDFShiftedPaperGenProg_parts_le redPRNGAuthDFPaperBucketSplitProg_parts_le
  redPRNGAuthDFShiftedPaperGenProg_parts_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCostFs (bucketMultiFinish_bounds
  finishFSMultiE_bounds initFSMultiDFBucketPaperEStateC_bounds initFSMultiEStateC_bounds)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFHCost OuterDFSimHCosts)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPhaseCostCap)

/-! ## §1. Generic phase-cost wrappers and `GRedBounded` `handle.cost` shortcut -/

private theorem bits_le_194_of_lt_pow192 {x q : ℕ} (hq : q < 2 ^ 192) (hx : x ≤ q + 20) : bits x ≤ 194 := by
  have hpow : x < 2 ^ 193 := by
    have h20 : (20 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by ring
    omega
  rw [ReductionDsl.bits]
  by_cases h0 : x = 0
  · simp [h0]
  · by_contra hge
    have h193 : 193 ≤ Nat.log 2 x := by omega
    have hpow2 : 2 ^ 193 ≤ 2 ^ Nat.log 2 x := Nat.pow_le_pow_right (by decide) h193
    have hlog := Nat.pow_log_le_self 2 h0
    omega

/-- Any source reduction with `R₀.totalCost q ≤ ratchetCostBudget q qep'` and `qep' ≤ q + 5`,
`1 ≤ q`, `q < 2 ^ 192` has `20 * R₀.handle.cost ≤ outerPhaseCostCap q = 2 ^ 40 * (q + 2)`.
Gives `~266×` slack without unfolding `handle`. -/
private theorem handle_cost_le_of_totalCost {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out)
    {q qep' : ℕ} (hq1 : 1 ≤ q) (hq192 : q < 2 ^ 192) (hqep' : qep' ≤ q + 5)
    (htot : R.totalCost q ≤ ratchetCostBudget q qep') : 20 * R.handle.cost ≤ outerPhaseCostCap q := by
  have h1 : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hqR : q * R.handle.cost ≤ R.totalCost q := by
    have hmul := Nat.mul_le_mul_left q h1
    unfold ReductionDsl.CostedReduction.totalCost
    omega
  have hbits : bits qep' ≤ 194 := bits_le_194_of_lt_pow192 hq192 (by omega)
  have hmfj : maxForwardJumps = 25000 := rfl
  have hsq : (q + 1) ^ 2 ≤ 2 * q * (q + 2) := by nlinarith
  have hbud : ratchetCostBudget q qep' ≤ 2 ^ 12 * (2 * q * (q + 2)) * (25000 + 194) := by
    unfold ratchetCostBudget
    rw [hmfj]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) (Nat.add_le_add_left hbits _)
  have hmul_le : q * R.handle.cost ≤ q * (2 * 2 ^ 12 * 25194 * (q + 2)) := by
    have h0 := hqR.trans (htot.trans hbud)
    have hr : 2 ^ 12 * (2 * q * (q + 2)) * (25000 + 194) = q * (2 * 2 ^ 12 * 25194 * (q + 2)) := by ring
    rw [hr] at h0
    exact h0
  have hdiv : R.handle.cost ≤ 2 * 2 ^ 12 * 25194 * (q + 2) := Nat.le_of_mul_le_mul_left hmul_le hq1
  change 20 * R.handle.cost ≤ 2 ^ 40 * (q + 2)
  have he40 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  have h20 : 20 * (2 * 2 ^ 12 * 25194) ≤ 1099511627776 := by norm_num
  rw [he40]
  exact (Nat.mul_le_mul_left 20 hdiv).trans (by
    calc 20 * (2 * 2 ^ 12 * 25194 * (q + 2))
        = (20 * (2 * 2 ^ 12 * 25194)) * (q + 2) := by ring
      _ ≤ 1099511627776 * (q + 2) := Nat.mul_le_mul_right _ h20)


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem outerDF_hCost_of_raw [Inhabited Pt]
 (hWin : RAMWordWindow w)
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {rIn aIn aOut out : Ty (sSig)}
 (R₀ : CostedReduction (aFig8Ops) (withAtomicSmp I) G Cd rIn aIn aOut out)
 (hi : 20 * R₀.init.cost ≤ outerPhaseCostCap q)
 (hh : 20 * R₀.handle.cost ≤ outerPhaseCostCap q)
 (hf : 20 * R₀.finish.cost ≤ outerPhaseCostCap q) :
    OuterDFHCost hWin q W C K Dh encPt encT decT lam I R₀ := by
  have hi' : R₀.init.cost ≤ outerPhaseCostCap q / 20 := by omega
  have hh' : R₀.handle.cost ≤ outerPhaseCostCap q / 20 := by omega
  have hf' : R₀.finish.cost ≤ outerPhaseCostCap q / 20 := by omega
  have hmul : 20 * (outerPhaseCostCap q / 20) ≤ outerPhaseCostCap q := Nat.mul_div_le _ 20
  exact fig8_hCost_of_phaseLe hWin R₀ ⟨hi', hh', hf'⟩ hmul

private theorem outerDF_hCost_of_srcCap {n qep : ℕ} [Inhabited Pt]
 (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {rIn aIn aOut out : Ty (sSig)}
 (R₀ : CostedReduction (aFig8Ops) (withAtomicSmp I) G Cd rIn aIn aOut out)
 (h : PhaseLe R₀ (fig8SrcCap q)) :
    OuterDFHCost hWin q W C K Dh encPt encT decT lam I R₀ :=
  fig8_hCost_of_phaseLe hWin R₀ h (twenty_fig8SrcCap_le (fig8_q_lt_of_slice hWin hW))

end AutoVars

private theorem guardRed_phaseLe' {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S} (p : Prop) [Decidable p]
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (eA : Expr O [] aIn) (eR : Expr O [] Cd.R) (eO : Expr O [] out) {X : ℕ} (hp : p → PhaseLe R X)
    (hd : eA.cost + 3 ≤ X ∧ eR.cost + 3 ≤ X ∧ eO.cost + 1 ≤ X) :
    PhaseLe (Computational.Proofs.ReductionDsl.MacroLift.guardRed p R eA eR eO) X := by
  by_cases h : p
  · simp only [Computational.Proofs.ReductionDsl.MacroLift.guardRed, h, ↓reduceIte]
    exact hp h
  · have hEq : Computational.Proofs.ReductionDsl.MacroLift.guardRed p R eA eR eO =
        Computational.Proofs.ReductionDsl.MacroLift.dummyRed eA eR eO := by
      unfold Computational.Proofs.ReductionDsl.MacroLift.guardRed
      split_ifs
      rfl
    rw [hEq]
    simp only [Computational.Proofs.ReductionDsl.MacroLift.dummyRed, PhaseLe,
      Comp.cost, Expr.cost, Expr.wkClosed, Expr.renameM_cost]
    omega

private theorem dummyFig8SmDFRed_phaseLe {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T) (q' qep' : ℕ) :
    PhaseLe (dummyFig8SmDFRed ℓ C Dh encPt encT lam I) (fig8AtomicStepBound q' qep') := by
  have h := const_le_fig8AtomicStepBound (q := q') (qep := qep') (c := 100) (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dummyFig8SmDFRed, Comp.cost, Expr.cost] <;> omega

section CompilersDF

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

set_option maxRecDepth 100000 in
private theorem compileSmDFAtomic_phaseLe (R : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool) (q qep : ℕ)
    (hparts : compCostW smOpC smSampC smQueryC R.init +
        compCostW smOpC smSampC smQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep) :
    PhaseLe (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) (fig8AtomicStepBound q qep) := by
  unfold compileSmDFAtomic
  refine guardRed_phaseLe' _ _ _ _ _ (fun hℓ => ?_) ?_
  · refine compilePureAuxRed_phaseLe _ _ R smOpC smSampC smQueryC ?_ ?_ ?_ hparts ?_ ?_
    · intro o
      have h1 := Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr_cost ℓ Pt C Dh encPt encT lam
      have h2 := Computational.Proofs.ReductionDsl.Fig8Atomic.smEqCtExpr_cost ℓ Pt C Dh encPt encT lam
      have h3 := Computational.Proofs.ReductionDsl.Fig8Atomic.smBlankExpr_cost ℓ Pt C Dh encPt encT lam
      cases o <;> simp only [smDFPureAuxBundle, smOpMacro, smOpC, Expr.cost] <;> omega
    · intro s
      cases s <;> simp [smDFPureAuxBundle,
        Computational.Proofs.SessionCostedFig8.Bundles.smDFSampMacro, smSampC, Comp.cost, Expr.cost]
    · intro g; cases g <;> simp [smQueryC, Comp.cost, Expr.cost] <;> omega
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]; omega
    · have h1 := fig8AdaptQDF_cost ℓ Pt C Dh encPt encT lam
      have h2 := fig8AdaptRDF_cost ℓ Pt C Dh encPt encT lam
      simp; omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 100) (by decide)
    simp only [Expr.cost]; omega

set_option maxRecDepth 100000 in
private theorem compileCkaDFAtomic_phaseLe (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.CKA.ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (CryptoGames.CKA.ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) (q qep : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC ckaQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC ckaQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC ckaQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep) :
    PhaseLe (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fig8AtomicStepBound q qep) := by
  unfold compileCkaDFAtomic
  refine guardRed_phaseLe' _ _ _ _ _ (fun hℓ => ?_) ?_
  · refine compilePureAuxRed_phaseLe _ _ R (ckaOpC B0) ckaSampC ckaQueryC ?_ ?_ ?_ hparts ?_ ?_
    · exact ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
    · intro s
      cases s <;> simp [ckaPureAuxBundle, Computational.Proofs.SessionCostedFig8.Bundles.ckaSampMacro,
        ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost]
    · intro g; cases g <;> simp [ckaQueryC, Comp.cost, Expr.cost]
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]; omega
    · have h1 := fig8AdaptQDF_cost ℓ Pt C Dh encPt encT lam
      have h2 := fig8AdaptRDF_cost ℓ Pt C Dh encPt encT lam
      simp; omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 100) (by decide)
    simp only [Expr.cost]; omega

set_option maxRecDepth 100000 in
private theorem compilePrngDFAtomic_phaseLe (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) (q qep : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC prngQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC prngQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC prngQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep) :
    PhaseLe (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fig8AtomicStepBound q qep) := by
  unfold compilePrngDFAtomic
  refine guardRed_phaseLe' _ _ _ _ _ (fun hℓ => ?_) ?_
  · refine compilePureAuxRed_phaseLe _ _ R (ckaOpC B0) ckaSampC prngQueryC ?_ ?_ ?_ hparts ?_ ?_
    · exact ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
    · intro s
      cases s <;> simp [prngPureAuxBundle, Computational.Proofs.SessionCostedFig8.Bundles.prngSampMacro,
        ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost]
    · intro g; cases g <;> simp [prngQueryC, Comp.cost, Expr.cost]
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]; omega
    · have h1 := fig8AdaptQDF_cost ℓ Pt C Dh encPt encT lam
      have h2 := fig8AdaptRDF_cost ℓ Pt C Dh encPt encT lam
      simp; omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 100) (by decide)
    simp only [Expr.cost]; omega

private theorem dummyPrngStage2AtomicProg_phaseLe (q qep : ℕ) :
    PhaseLe (dummyPrngStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fig8AtomicStepBound q qep) := by
  dsimp only [dummyPrngStage2AtomicProg]
  refine compilePrngDFAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam 0 _ q qep ⟨?_, ?_⟩
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 200000) (by decide)
    have hi : compCostW (ckaOpC 0) ckaSampC prngQueryC
        (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).init ≤ 50 := by
      simp [dummyPrngDFShallowProg, compCostW, Computational.Proofs.ReductionDsl.PureAuxMacroLift.exprCostW]
    have hf : compCostW (ckaOpC 0) ckaSampC prngQueryC
        (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).finish ≤ 50 := by
      simp [dummyPrngDFShallowProg, compCostW, Computational.Proofs.ReductionDsl.PureAuxMacroLift.exprCostW]
    omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 300000) (by decide)
    have hh : compCostW (ckaOpC 0) ckaSampC prngQueryC
        (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).handle ≤ 50 := by
      simp [dummyPrngDFShallowProg, compCostW,
        Computational.Proofs.ReductionDsl.PureAuxMacroLift.exprCostW, Expr.v0, Expr.v1]
    omega

private theorem comp_queries_zero_of_eq_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (f : I.Tag → ℕ) (c : Comp O I Γ t)
    (hc : c.queries (fun _ => 1) (fun _ => 0) = 0) : c.queries f (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [Comp.queries] at hc
  | bind _ _ ih1 ih2 =>
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hc ⊢
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.queries] at hc ⊢
    rw [ih1 (by omega), ih2 (by omega), max_self]
  | iter n _ _ ih | foldM n _ _ _ ih | findM n _ _ ih | anyM n _ _ ih
  | mapM n _ _ ih | consumeFirstM n _ _ _ ih =>
    simp only [Comp.queries, Nat.mul_eq_zero] at hc ⊢
    rcases hc with rfl | h
    · left; rfl
    · right; exact ih h

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
/-- `init` and `finish` cost bound for `compileFsMultiDFAtomic` when neither `R.init` nor
`R.finish` emits any `fsaeadMultiHeaderAdIface` query (`queries = 0`). Avoids unfolding
`routerQueryMacro` completely. -/
private theorem compileFsMultiDFAtomic_init_finish_le (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) {M_i M_f : ℕ}
    (hWi : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init ≤ M_i)
    (hWf : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish ≤ M_f)
    (hQi : R.init.queries (fun _ => 1) (fun _ => 0) = 0) (hQf : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).init.cost ≤
      4 * (M_i + 10000) + 100 ∧
    (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).finish.cost ≤
      4 * (M_f + 10000) + 100 := by
  by_cases hP : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  swap
  · have hEq :
        compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R =
        { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair (.inl .none) .unit),
          finish := .ret (.bool false) } := by
      unfold compileFsMultiDFAtomic
      split_ifs
      rfl
    rw [hEq]
    simp only [Comp.cost, Expr.cost]
    omega
  have hℓ : ℓ < 10 ^ 6 := hP.1
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
  let A := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  have hOp := ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
  have hSampM : ∀ s, (M.sampMacro s).cost + 2 ≤ ckaSampC s := fun s => by
    cases s <;> (dsimp [M, fsMultiPureAuxBundle,
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro,
      fsaeadMultiAtomicIface, atomicSamplers, ReductionDsl.unifSamplers, ckaSampC, Comp.cost,
      Expr.cost, AtomicUnifBase.cost]; omega)
  have hQueryM : ∀ g, (M.queryMacro g).cost + 2 ≤ fsMultiQueryC qep qR B0 g := fun g => by
    cases g <;> (
      dsimp [M, fsMultiPureAuxBundle, fsaeadMultiAtomicIface]
      simp only [Comp.cost, Expr.cost, fsMultiQueryC_tr, fsMultiQueryC_ch,
        fsMultiQueryC_cs, fsMultiQueryC_cr, fsMultiQueryC_dl, fsMultiQueryC_ij]
      omega)
  have hSplit : A.splitIn.cost ≤ 2000 := by
    have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
    dsimp [A, ckaDFToFig8Adapters] at this ⊢; omega
  have hCi : (compilePureAuxRed M A R).init.cost ≤ M_i + 10000 := by
    have hci := compilePureAuxComp_cost_le M (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      hOp hSampM hQueryM R.init
    dsimp only [compilePureAuxRed, Comp.wkTop2]
    simp only [Comp.cost, Comp.renameM_cost, Expr.cost, Expr.wkTop1, Expr.renameM_cost]
    have haAI : A.adaptAIn.cost ≤ 20 := by dsimp [A, ckaDFToFig8Adapters, Expr.cost]; omega
    omega
  have hCf : (compilePureAuxRed M A R).finish.cost ≤ M_f + 10000 := by
    have hcf := compilePureAuxComp_cost_le M (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      hOp hSampM hQueryM R.finish
    dsimp only [compilePureAuxRed, Comp.wkTop3]
    simp only [Comp.cost, Comp.renameM_cost, Expr.cost, Expr.wkTop1, Expr.renameM_cost]
    have haO : A.adaptOut.cost ≤ 20 := by dsimp [A, ckaDFToFig8Adapters, Expr.cost]; omega
    have haAO : A.adaptAOut.cost ≤ 20 := by dsimp [A, ckaDFToFig8Adapters, Expr.cost]; omega
    omega
  have hSQ : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ (fun _ => 0) s :=
    fun s => by cases s <;> rfl
  have hQQ : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ (fun _ => 1) g :=
    fun g => by cases g <;> (dsimp [M, fsMultiPureAuxBundle, Comp.queries]; omega)
  have hQi' : (compilePureAuxRed M A R).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have h1 := compilePureAuxComp_queries_le M _ _ _ _ hSQ hQQ R.init
    dsimp only [compilePureAuxRed, Comp.wkTop2]
    simp only [Comp.queries, Comp.renameM_queries, zero_add, add_zero]
    omega
  have hQf' : (compilePureAuxRed M A R).finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have h1 := compilePureAuxComp_queries_le M _ _ _ _ hSQ hQQ R.finish
    dsimp only [compilePureAuxRed, Comp.wkTop3]
    simp only [Comp.queries, Comp.renameM_queries, zero_add, add_zero]
    omega
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
  let qEx := fun g => (qImpl g).cost + 10
  have hsPos : ∀ s, 1 ≤ (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sCost s := fun s => by
    rcases s with _ | N | (_ | _) <;>
      (dsimp [fsaeadMultiAtomicIface, atomicSamplers, ReductionDsl.unifSamplers, AtomicUnifBase.cost]
       try have := ReductionDsl.one_le_bits N
       omega)
  have hSampS : ∀ s {Δ} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ _),
      (Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := fsaeadHeaderIface ℓ Pt)
        s e).cost ≤ e.cost + (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sCost s :=
    fun s {_} e => by dsimp [Comp.cost, fsaeadHeaderIface, fsaeadMultiAtomicIface]; omega
  have hQueryS : ∀ g, (qImpl g).cost + 10 ≤
      3 * (fsaeadMultiAtomicIface ℓ Pt qep qR B0).qCost g + qEx g := fun g => by
    dsimp [qEx]; omega
  have hrInit : (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).cost ≤ 10 := by
    dsimp [initRouterStExpr, Expr.cost]; omega
  let R' := compilePureAuxRed M A R
  have hi := substQueryComp_cost_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := fsaeadHeaderIface ℓ Pt) s e)
    qImpl qEx hsPos hSampS hQueryS
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1
    (fun _ v => Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1_cost v)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam) R'.init
  have hf := substQueryComp_cost_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := fsaeadHeaderIface ℓ Pt) s e)
    qImpl qEx hsPos hSampS hQueryS
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
    (fun _ v => Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2_cost v)
    (.snd (.var .zero)) R'.finish
  have hqiz : R'.init.queries qEx (fun _ => 0) = 0 := comp_queries_zero_of_eq_zero qEx R'.init hQi'
  have hqfz : R'.finish.queries qEx (fun _ => 0) = 0 := comp_queries_zero_of_eq_zero qEx R'.finish hQf'
  rw [hQi', hqiz] at hi
  rw [hQf', hqfz] at hf
  have hEq : compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R =
      substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        qImpl R' := by
    unfold compileFsMultiDFAtomic
    split_ifs
    rfl
  rw [hEq]
  dsimp only [R'] at hi hf
  simp only [Expr.cost] at hf
  constructor
  · dsimp only [substQueryRed, R', Comp.cost, Expr.cost]; omega
  · dsimp only [substQueryRed, R', Comp.cost, Expr.cost]; omega

end CompilersDF

/-! ## §2. Per-field `OuterDFHCost` on raw `v1SessionRedsPaper` and clamped family -/

private theorem mem_admissible_getD_le {Δ t : ℕ} {tL : Option ℕ}
    (h : tL ∈ admissibleLastLeakGuesses Δ t) : tL.getD 0 ≤ t := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at h
  rcases h with rfl | ⟨l, hl, rfl⟩
  · simp
  · simp; omega

private theorem mem_admissible_some_le {Δ t : ℕ} {tL : Option ℕ}
    (h : tL ∈ admissibleLastLeakGuesses Δ t) : ∀ x, tL = some x → x ≤ t := by
  intro x hx; have := mem_admissible_getD_le h; subst hx; simpa using this

private theorem initFSMultiEStateC_qzero {KC Γ CCoins T I KR RSt K SS RS M E : Type} {ckaInitA ckaInitB : KC → Γ}
    {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K} {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
    {fsReceive : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool} {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC}
    {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}
    (L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode) {Γ'} (bE : Expr _ Γ' .bool) :
    (_root_.CryptoGames.SM.Construction.initFSMultiEStateC (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L mo bE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [_root_.CryptoGames.SM.Construction.initFSMultiEStateC, _root_.CryptoGames.SM.Construction.rootFSMultiC,
    _root_.CryptoGames.SM.Construction.lookupMultiFC, Comp.queries]

private theorem fsShifted_init_fin_costW_le {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K} {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → _root_.CryptoGames.SM.Construction.Header T → M → SS × E}
    {fsReceive : RS → _root_.CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool} {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC}
    {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}
    (B0 q qep_c Δcka l t : ℕ) (authH la : Bool) (qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ)
    (hqep : qep_c ≤ q + 4) (hq192 : q < 2 ^ 192)
    (hΔ : 2 + Δcka = 2 ∨ 2 + Δcka = 3) (ht : t < qep_c + 3) (hl : l ≤ t) :
    let P := Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK)
      (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l t authH la
    compCostW (ckaOpC B0) ckaSampC qC P.init ≤ 2000 * (q + 2) + 20000 ∧
    compCostW (ckaOpC B0) ckaSampC qC P.finish ≤ 200 * (q + 2) + 2000 ∧
    P.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    P.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro P
  let mo : _root_.CryptoGames.SM.Construction.Mode := ⟨authH, some (l - 1), t⟩
  let pol : _root_.CryptoGames.SM.Engine.Policy :=
    ({ auth := true, tL := some (l - 1), tStar := t } : _root_.CryptoGames.SM.Construction.Mode).policy
  have hbi := initFSMultiEStateC_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
    (B0 := B0) (L := q + 1) (mo := mo) (qC := qC) (qS := fun _ => 0)
    (Γ' := [.unit]) (.bool false)
  have hbf := finishFSMultiE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (B0 := B0) (L := q + 1) (Δ := 2 + Δcka) (pol := pol) (la := la) hΔ
    (Γ' := [_root_.CryptoGames.SM.Construction.fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E, .bool]) .v0
  have hbt : bits t ≤ 194 := bits_le_194_of_lt_pow192 hq192 (by omega)
  have hbtH : bits mo.tH ≤ 194 := by
    have : mo.tH ≤ q + 20 := by
      cases authH <;> simp only [mo, _root_.CryptoGames.SM.Construction.Mode.tH,
        _root_.CryptoGames.SM.Construction.healEpoch] <;> omega
    exact bits_le_194_of_lt_pow192 hq192 this
  have hbl : bits (l - 1) ≤ 194 := bits_le_194_of_lt_pow192 hq192 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := compCostW_le_cost_add_excessUB (ckaOpC B0) ckaSampC qC P.init
    have hc := hbi.1; have he := hbi.2.1
    dsimp only [mo] at hc he hbtH
    dsimp only [P,
      Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg]
      at h0 ⊢
    simp only [Comp.cost, Expr.cost, exprExcessUB_bool,
      Computational.Proofs.ReductionDsl.Fig8ExcessCosts.compExcessUB_bind, compExcessUB_ret,
      Computational.Proofs.ReductionDsl.Fig8ExcessCosts.exprExcessUB_pair,
      Computational.Proofs.ReductionDsl.Fig8ExcessCosts.exprExcessUB_unit, exprExcessUB_v0]
      at h0 hc he ⊢
    simp only [Expr.v0, Expr.cost] at h0 hc he ⊢
    omega
  · have h0 := compCostW_le_cost_add_excessUB (ckaOpC B0) ckaSampC qC P.finish
    have hc := hbf.1; have he := hbf.2.1
    dsimp only [P,
      Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg]
      at h0 ⊢
    dsimp only [pol, _root_.CryptoGames.SM.Construction.Mode.policy, Option.getD_some] at h0 hc he ⊢
    simp only [Comp.cost, compExcessUB_ret, exprExcessUB_v0] at h0 hc he ⊢
    simp only [Expr.v0, Expr.cost] at h0 hc he ⊢
    omega
  · dsimp only [P,
      Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg]
    simp only [Comp.queries, initFSMultiEStateC_qzero, add_zero]
  · rfl

private theorem fsBucketMode_init_fin_costW_le {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K} {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → _root_.CryptoGames.SM.Construction.Header T → M → SS × E}
    {fsReceive : RS → _root_.CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool} {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC}
    {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}
    (B0 q qep_c : ℕ) (b la : Bool) (tL : Option ℕ) (par : Bool) (qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ)
    (hqep : qep_c ≤ q + 4) (hq192 : q < 2 ^ 192) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1)) :
    let Rb := _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK)
      (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps b la tL par
    compCostW (ckaOpC B0) ckaSampC qC Rb.init ≤ 2500 * (q + 2) + 30000 ∧
    compCostW (ckaOpC B0) ckaSampC qC Rb.finish ≤ 400 * (q + 2) + 5000 := by
  intro Rb
  have hbi := initFSMultiDFBucketPaperEStateC_bounds (ckaInitA := ckaInitA)
    (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
    (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
    (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
    (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
    (qC := qC) (qS := fun _ => 0) B0 (q + 1) (qep_c + 1) tL par
  have hbf := bucketMultiFinish_bounds (ckaInitA := ckaInitA)
    (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
    (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
    (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
    (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
    (qC := qC) (qS := fun _ => 0) (q + 1) B0 (qep_c + 1) maxForwardJumps la tL par
  have hbqep : bits ((qep_c + 1) + 1) ≤ 194 := bits_le_194_of_lt_pow192 hq192 (by omega)
  have hbh : bits (healEpoch tL) ≤ 194 := by
    have h0 := mem_admissible_getD_le htL
    cases tL <;> simp only [_root_.CryptoGames.SM.Construction.healEpoch, Option.getD] at h0 ⊢
    · exact bits_le_194_of_lt_pow192 hq192 (by omega)
    · exact bits_le_194_of_lt_pow192 hq192 (by omega)
  have hbtL : bits (tL.getD 0) ≤ 194 :=
    bits_le_194_of_lt_pow192 hq192 ((mem_admissible_getD_le htL).trans (by omega))
  refine ⟨?_, ?_⟩
  · have h0 := compCostW_le_cost_add_excessUB (ckaOpC B0) ckaSampC qC Rb.init
    have hc := hbi.1; have he := hbi.2.1
    dsimp only [Rb, _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg,
      _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen] at h0 ⊢
    simp only [Comp.cost, Expr.cost,
      Computational.Proofs.ReductionDsl.Fig8ExcessCosts.compExcessUB_bind, compExcessUB_ret,
      Computational.Proofs.ReductionDsl.Fig8ExcessCosts.exprExcessUB_pair,
      Computational.Proofs.ReductionDsl.Fig8ExcessCosts.exprExcessUB_unit,
      Computational.Proofs.ReductionDsl.Fig8ExcessCosts.exprExcessUB_none] at h0 ⊢
    simp only [Expr.v0, Expr.cost, Computational.Proofs.ReductionDsl.Fig8ExcessCosts.exprExcessUB_var] at h0 ⊢
    omega
  · have hc := hbf.1; have he := hbf.2.1
    have h0 := compCostW_le_cost_add_excessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen
        (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps la tL par).finish
    change compCostW (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen
        (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps la tL par).finish ≤ _
    omega

section PaperPhaseLe

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ q : ℕ}
  (C : Crypto) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

private theorem paper_challSimDF_phaseLe (qep_c : ℕ) (hqep : qep_c ≤ q + 4) :
    PhaseLe (challSimDF'PaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q)
      (fig8SrcCap q) := by
  refine (compileSmDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ q (qep_c + 1)
    (challSimDF'PaperProg_parts_le q (qep_c + 1))).mono ?_
  exact fig8AtomicStepBound_mono (by omega)

private theorem paper_B_cka2_phaseLe (qep_c t : ℕ) (hqep : qep_c ≤ q + 4)
    (ht2 : 2 ≤ t) (ht : t < (qep_c + 1) + 2) :
    PhaseLe (redCKAAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
      (some (t - 2)) t) (fig8SrcCap q) := by
  have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨ht2, rfl⟩
  dsimp only [redCKAAuthDFCasePaperAtomicProg]
  simp only [hc]
  refine (compileCkaDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _ q (qep_c + 1)
    (redCKAAuthDFShiftedPaperGenProg_parts_le q (qep_c + 1) 0 (t - 1) 0 t
      (Or.inr ⟨rfl, rfl⟩) ht (by omega) (Nat.zero_le t))).mono ?_
  exact fig8AtomicStepBound_mono (by omega)

private theorem paper_B_cka3_phaseLe (qep_c t : ℕ) (hqep : qep_c ≤ q + 4)
    (ht3 : 3 ≤ t) (ht : t < (qep_c + 1) + 2) :
    PhaseLe (redCKAAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
      (some (t - 3)) t) (fig8SrcCap q) := by
  have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
  have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨ht3, rfl⟩
  dsimp only [redCKAAuthDFCasePaperAtomicProg]
  simp only [hne, hc, ↓reduceIte]
  refine (compileCkaDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _ q (qep_c + 1)
    (redCKAAuthDFShiftedPaperGenProg_parts_le q (qep_c + 1) 1 (t - 2) t t
      (Or.inl ⟨rfl, rfl⟩) ht (by omega) le_rfl)).mono ?_
  exact fig8AtomicStepBound_mono (by omega)

private theorem paper_B_prng2_phaseLe (qep_c t : ℕ) (hqep : qep_c ≤ q + 4)
    (ht2 : 2 ≤ t) (ht : t < (qep_c + 1) + 2) :
    PhaseLe (redPRNGAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
      (some (t - 2)) t) (fig8SrcCap q) := by
  have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨ht2, rfl⟩
  dsimp only [redPRNGAuthDFCasePaperAtomicProg]
  simp only [hc]
  refine (compilePrngDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _ q (qep_c + 1)
    (redPRNGAuthDFShiftedPaperGenProg_parts_le q (qep_c + 1) 0 (t - 1) t false
      (Or.inr ⟨rfl, rfl⟩) ht (by omega))).mono ?_
  exact fig8AtomicStepBound_mono (by omega)

private theorem paper_B_prng3_phaseLe (qep_c t : ℕ) (hqep : qep_c ≤ q + 4)
    (ht3 : 3 ≤ t) (ht : t < (qep_c + 1) + 2) :
    PhaseLe (redPRNGAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
      (some (t - 3)) t) (fig8SrcCap q) := by
  have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
  have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨ht3, rfl⟩
  dsimp only [redPRNGAuthDFCasePaperAtomicProg]
  simp only [hne, hc, ↓reduceIte]
  refine (compilePrngDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _ q (qep_c + 1)
    (redPRNGAuthDFShiftedPaperGenProg_parts_le q (qep_c + 1) 1 (t - 2) t true
      (Or.inl ⟨rfl, rfl⟩) ht (by omega))).mono ?_
  exact fig8AtomicStepBound_mono (by omega)

private theorem paper_B_cka_u_phaseLe (qep_c : ℕ) (hqep : qep_c ≤ q + 4) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1)) (par : Bool) :
    PhaseLe (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q
      tL par) (fig8SrcCap q) := by
  have hgd : tL.getD 0 ≤ (qep_c + 1) + 2 := (mem_admissible_getD_le htL).trans (by omega)
  dsimp only [redCKAAuthDFPaperBucketAtomicProg]
  refine (compileCkaDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _ q (qep_c + 1)
    (redCKAAuthDFPaperBucketProg_parts_le _ q (qep_c + 1) tL par rfl hgd)).mono ?_
  exact fig8AtomicStepBound_mono (by omega)

private theorem paper_B_prng_u_phaseLe (qep_c : ℕ) (hqep : qep_c ≤ q + 4) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2)) :
    PhaseLe (redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam
      (qep_c + 1) q tL par t) (fig8SrcCap q) := by
  rw [Finset.mem_Ico] at ht
  have hgd : tL.getD 0 ≤ (qep_c + 1) + 2 := (mem_admissible_getD_le htL).trans (by omega)
  dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg]
  split_ifs with h1 h2
  · refine (compilePrngDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _ q (qep_c + 1)
      (redPRNGAuthDFPaperBucketSplitProg_parts_le _ q (qep_c + 1) tL par false t rfl
        ht.2 hgd)).mono (fig8AtomicStepBound_mono (by omega))
  · refine (compilePrngDFAtomic_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam _ _ q (qep_c + 1)
      (redPRNGAuthDFPaperBucketSplitProg_parts_le _ q (qep_c + 1) tL par true (t - 1) rfl
        (by omega) hgd)).mono (fig8AtomicStepBound_mono (by omega))
  · exact (dummyPrngStage2AtomicProg_phaseLe ℓ Pt C Dh encPt encT (idsOf idA idB) lam q
      (qep_c + 1)).mono (fig8AtomicStepBound_mono (by omega))

private theorem paper_fsShifted_init_fin_cost (qep_c Δcka l t : ℕ) (authH la stage : Bool)
    (j qR : ℕ) (hqep : qep_c ≤ q + 4) (hq192 : q < 2 ^ 192)
    (hΔ : 2 + Δcka = 2 ∨ 2 + Δcka = 3) (ht : t < qep_c + 3) (hl : l ≤ t) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let P := Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l t authH la
    let R := compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1) qR B0 P
    20 * R.init.cost ≤ outerPhaseCostCap q ∧ 20 * R.finish.cost ≤ outerPhaseCostCap q := by
  intro B0 P R
  have hAll : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC (qep_c + 1) qR B0) P.init ≤ 2000 * (q + 2) + 20000 ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC (qep_c + 1) qR B0) P.finish ≤ 200 * (q + 2) + 2000 ∧
      P.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      P.finish.queries (fun _ => 1) (fun _ => 0) = 0 :=
    fsShifted_init_fin_costW_le B0 q qep_c Δcka l t authH la (fsMultiQueryC (qep_c + 1) qR B0) hqep hq192 hΔ ht hl
  obtain ⟨hWi, hWf, hQi, hQf⟩ := hAll
  have hres := compileFsMultiDFAtomic_init_finish_le ℓ Pt C Dh encPt encT (idsOf idA idB) lam
    stage la j (qep_c + 1) qR B0 P hWi hWf hQi hQf
  have he40 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  change 20 * R.init.cost ≤ 2 ^ 40 * (q + 2) ∧ 20 * R.finish.cost ≤ 2 ^ 40 * (q + 2)
  dsimp only [R]
  rw [he40]; exact ⟨by omega, by omega⟩

end PaperPhaseLe

section Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hW in
private theorem paper_B_fs2_hCost (qep_c t j : ℕ) (stage la : Bool)
    (hqep : qep_c ≤ q + 4) (ht2 : 2 ≤ t) (ht : t < (qep_c + 1) + 2) (hj : j < q) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j (min (2 * q) (q + 2)) q (qep_c + 1) (some (t - 2)) t) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨ht2, rfl⟩
  dsimp only [redFSAuthDFCasePaperMultiAtomicProg]
  simp only [hc]
  have hg := redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded
    ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t
    (by omega)
  have hh := handle_cost_le_of_totalCost _ (by omega : 1 ≤ q) hq192 (by omega) hg.1
  have hcond : t ≤ (qep_c + 1) + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2 := by omega
  have heq : redFSAuthDFShiftedDir2PaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
      stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t =
      compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1)
        (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
        (Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedDir2PaperMultiProg
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t la) := by
    unfold redFSAuthDFShiftedDir2PaperMultiAtomicProg
    dsimp only
    split_ifs
    rfl
  rw [heq] at hh ⊢
  have hif := paper_fsShifted_init_fin_cost (ℓ := ℓ) C idA idB Dh encPt encT lam
    qep_c 0 (t - 1) t false la stage j (min (2 * q) (q + 2)) hqep hq192
    (Or.inl rfl) ht (by omega)
  exact outerDF_hCost_of_raw hWin _ hif.1 hh hif.2

include hW in
private theorem paper_B_fs3_hCost (qep_c t j : ℕ) (stage la : Bool)
    (hqep : qep_c ≤ q + 4) (ht3 : 3 ≤ t) (ht : t < (qep_c + 1) + 2) (hj : j < q) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j (min (2 * q) (q + 2)) q (qep_c + 1) (some (t - 3)) t) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
  have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨ht3, rfl⟩
  dsimp only [redFSAuthDFCasePaperMultiAtomicProg]
  simp only [hne, hc, ↓reduceIte]
  have hg := redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded
    ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t
    (by omega)
  have hh := handle_cost_le_of_totalCost _ (by omega : 1 ≤ q) hq192 (by omega) hg.1
  have hcond : t ≤ (qep_c + 1) + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2 := by omega
  have heq : redFSAuthDFShiftedPaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
      stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t =
      compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1)
        (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
        (Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiProg
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t la) := by
    unfold redFSAuthDFShiftedPaperMultiAtomicProg
    dsimp only
    split_ifs
    rfl
  rw [heq] at hh ⊢
  have hif := paper_fsShifted_init_fin_cost (ℓ := ℓ) C idA idB Dh encPt encT lam
    qep_c 1 (t - 2) t true la stage j (min (2 * q) (q + 2)) hqep hq192
    (Or.inr rfl) ht (by omega)
  exact outerDF_hCost_of_raw hWin _ hif.1 hh hif.2

include hW in
private theorem paper_B_fs_u_hCost (qep_c : ℕ) (tL : Option ℕ) (par : Bool) (t j : ℕ)
    (stage la : Bool) (hqep : qep_c ≤ q + 4) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2)) (hj : j < q) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (if healEpoch tL ≤ t ∧ t ≤ min (qep_c + 1) (q + 11) + 3 ∧ j < q then
        redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
          stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep_c + 1) tL par
       else dummyFsStage2AtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam) := by
  have hq192 := fig8_q_lt_of_slice hWin hW
  rw [Finset.mem_Ico] at ht
  have hmin : min (qep_c + 1) (q + 11) = qep_c + 1 := Nat.min_eq_left (by omega)
  have hcond : healEpoch tL ≤ t ∧ t ≤ min (qep_c + 1) (q + 11) + 3 ∧ j < q := by omega
  split_ifs
  have htLs : ∀ x, tL = some x → x ≤ min (qep_c + 1) (q + 11) + 3 := fun x hx =>
    (mem_admissible_some_le htL x hx).trans (by omega)
  have hg := redFSAuthDFPaperMultiBucketAtomicProg_gRedBounded
    ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la (q * (t - healEpoch tL) + j)
    (min (2 * q) (q + 2)) q (qep_c + 1) tL par
  have hh := handle_cost_le_of_totalCost _ (by omega : 1 ≤ q) hq192 (by omega) hg.1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let qR := min (2 * q) (q + 2)
  let jIdx := q * (t - healEpoch tL) + j
  let qC := fsMultiQueryC (qep_c + 1) qR B0
  let R1 : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      (_root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (_root_.CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (_root_.CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
    _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg
      (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps true la tL par
  let R2 : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      (_root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (_root_.CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (_root_.CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
    _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg
      (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps false la tL par
  have hb1 : compCostW (ckaOpC B0) ckaSampC qC R1.init ≤ 2500 * (q + 2) + 30000 ∧
      compCostW (ckaOpC B0) ckaSampC qC R1.finish ≤ 400 * (q + 2) + 5000 :=
    fsBucketMode_init_fin_costW_le B0 q qep_c true la tL par qC hqep hq192 htL
  have hb2 : compCostW (ckaOpC B0) ckaSampC qC R2.init ≤ 2500 * (q + 2) + 30000 ∧
      compCostW (ckaOpC B0) ckaSampC qC R2.finish ≤ 400 * (q + 2) + 5000 :=
    fsBucketMode_init_fin_costW_le B0 q qep_c false la tL par qC hqep hq192 htL
  let cCoin := Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
    (I := _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
      (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (Γ := [.unit]) _root_.CryptoGames.CKA.CKASamp.bit .unit
  have hcCoinW : compCostW (ckaOpC B0) ckaSampC qC cCoin ≤ 210 := by
    simp [cCoin, compCostW, Computational.Proofs.ReductionDsl.PureAuxMacroLift.exprCostW, ckaSampC]
  have hcW := coinBranchRed_compCostW (ckaOpC B0) ckaSampC qC cCoin R1 R2
  let P := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R1 R2
  have hWi : compCostW (ckaOpC B0) ckaSampC qC P.init ≤ 3000 * (q + 2) + 50000 := by
    have hci := hcW.1
    change compCostW (ckaOpC B0) ckaSampC qC (coinBranchRed cCoin R1 R2).init ≤ _
    omega
  have hWf : compCostW (ckaOpC B0) ckaSampC qC P.finish ≤ 500 * (q + 2) + 10000 := by
    have hcf := hcW.2.2
    change compCostW (ckaOpC B0) ckaSampC qC (coinBranchRed cCoin R1 R2).finish ≤ _
    omega
  have hQi : P.init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [P, ckaCoinBranchDFRed, coinBranchRed]
    simp only [Comp.queries, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries,
      R1, R2, _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg,
      _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen,
      _root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC_queries,
      add_zero, max_self]
  have hQf : P.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [P, ckaCoinBranchDFRed, coinBranchRed]
    simp only [Comp.queries, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries,
      R1, R2, _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg,
      _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen,
      add_zero, max_self]
  have hres := compileFsMultiDFAtomic_init_finish_le ℓ Pt C Dh encPt encT (idsOf idA idB) lam
    stage la jIdx (qep_c + 1) qR B0 P hWi hWf hQi hQf
  have heq : redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
      stage la jIdx qR q (qep_c + 1) tL par =
      compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la jIdx
        (qep_c + 1) qR B0 P := by
    simpa [hmin, P, R1, R2, B0, qR, jIdx] using
      redFSAuthDFPaperMultiBucketAtomicProg_eq_compile ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la jIdx qR q (qep_c + 1) tL par htLs (by omega)
  have he40 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  refine outerDF_hCost_of_raw hWin _ ?_ hh ?_
  · rw [heq]; change 20 * _ ≤ 2 ^ 40 * (q + 2); rw [he40]; omega
  · rw [heq]; change 20 * _ ≤ 2 ^ 40 * (q + 2); rw [he40]; omega

/-! ## §3. Exported per-field `OuterDFHCost` on `v1SessionRedsHaltedClamped` -/

include hW in
theorem outerDFHCost_challSimDF :
    OuterDFHCost hWin q (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).challSimDF := by
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_challSimDF_phaseLe C idA idB Dh encPt encT lam qep hq
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    rw [v1SessionRedsHaltedRaw_eq]
    exact paper_challSimDF_phaseLe C idA idB Dh encPt encT lam (q + 4) le_rfl

include hW in
theorem outerDFHCost_B_cka2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 2)) t) := by
  rw [Finset.mem_Ico] at ht
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_cka2_phaseLe C idA idB Dh encPt encT lam qep t hq ht.1 ht.2
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_cka2_phaseLe C idA idB Dh encPt encT lam (q + 4) t le_rfl ht.1 hc
    · exact dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

include hW in
theorem outerDFHCost_B_cka3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 3)) t) := by
  rw [Finset.mem_Ico] at ht
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_cka3_phaseLe C idA idB Dh encPt encT lam qep t hq ht.1 ht.2
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_cka3_phaseLe C idA idB Dh encPt encT lam (q + 4) t le_rfl ht.1 hc
    · exact dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

include hW in
theorem outerDFHCost_B_prng2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 2)) t) := by
  rw [Finset.mem_Ico] at ht
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_prng2_phaseLe C idA idB Dh encPt encT lam qep t hq ht.1 ht.2
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_prng2_phaseLe C idA idB Dh encPt encT lam (q + 4) t le_rfl ht.1 hc
    · exact dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

include hW in
theorem outerDFHCost_B_prng3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 3)) t) := by
  rw [Finset.mem_Ico] at ht
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_prng3_phaseLe C idA idB Dh encPt encT lam qep t hq ht.1 ht.2
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_prng3_phaseLe C idA idB Dh encPt encT lam (q + 4) t le_rfl ht.1 hc
    · exact dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

include hW in
theorem outerDFHCost_B_fs2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 2)) t) := by
  rw [Finset.mem_Ico] at ht
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs2_hCost hWin hW C K idA idB Dh encPt encT decT lam qep t j stage la hq ht.1 ht.2 hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs2_hCost hWin hW C K idA idB Dh encPt encT decT lam (q + 4) t j stage la le_rfl ht.1 hc hj
    · exact outerDF_hCost_of_srcCap hWin hW _
        (dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5))

include hW in
theorem outerDFHCost_B_fs3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 3)) t) := by
  rw [Finset.mem_Ico] at ht
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs3_hCost hWin hW C K idA idB Dh encPt encT decT lam qep t j stage la hq ht.1 ht.2 hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs3_hCost hWin hW C K idA idB Dh encPt encT decT lam (q + 4) t j stage la le_rfl ht.1 hc hj
    · exact outerDF_hCost_of_srcCap hWin hW _
        (dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5))

include hW in
theorem outerDFHCost_B_cka_u (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u
        tL par) := by
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_cka_u_phaseLe C idA idB Dh encPt encT lam qep hq tL htL par
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_cka_u_phaseLe C idA idB Dh encPt encT lam (q + 4) le_rfl tL hc par
    · exact dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

include hW in
theorem outerDFHCost_B_prng_u (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).B_prng_u tL par t) := by
  refine outerDF_hCost_of_srcCap hWin hW _ ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_prng_u_phaseLe C idA idB Dh encPt encT lam qep hq tL htL par t ht
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_prng_u_phaseLe C idA idB Dh encPt encT lam (q + 4) le_rfl tL hc.1 par t hc.2
    · exact dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

include hW in
theorem outerDFHCost_B_fs_u (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs_u_hCost hWin hW C K idA idB Dh encPt encT decT lam qep tL par t j stage la hq htL ht hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs_u_hCost hWin hW C K idA idB Dh encPt encT decT lam (q + 4) tL par t j
        stage la le_rfl hc.1 hc.2 hj
    · exact outerDF_hCost_of_srcCap hWin hW _
        (dummyFig8SmDFRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5))

/-! ## §4. Bundled `OuterDFSimHCosts` for all 7 DF families (`#53–#59`) -/

end Exports

end Computational.Proofs.WordRAM.Session.OuterDFSimHCost
