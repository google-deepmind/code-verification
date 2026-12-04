/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight and dynOuterDFCompiled appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap and SessChainBudget appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, and Red1RelocCap appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy, sessRelocBudget_tight33, red1QSites, and red1HSites appear in exported theorem signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros
import Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine
import Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceSitesOdfEngine

/-!
# Site-Aware `2 ^ 33` (`1` GiB) Relocation Caps for All 7 `OuterDF` Reductions (`TightAdviceSitesOdf`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Self-contained (zero dependency on `TightAdviceOuterDF*.lean`) standalone `(red1QSites, red1HSites)`
bounds, general parametric `Red1StaticCap b l R → Red1RelocCap relocTightPolicy capB capI R`
combiners, and `SessChainBudget.tight36 → sessRelocBudget_tight33` bundle combiners for all 7
`OuterDF` reductions on `dynOuterDFCompiled` / `dynSessionRAMRedsTight`, matching
`SessRedsRelocCapsAt` fields 28–34 verbatim:

| # | Field | `(qSites, hSites)` | `tight36 → tight33` Cost (`+ 243518`) | Sharpest Cost (`+ 243518`) | Tier Cap |
|---|---|---|---|---|---|
| 1 | `challSimDF` | `(86, 89)` | `162,812,813` | `105,394,950` | `XS`: `170,000,000` |
| 2 | `B_cka tL t` | `(340, 343)` | `1,593,482,665` | `1,275,110,632` | `M1`: `1,620,000,000` |
| 3 | `B_prng tL t` | `(255, 258)` | `1,592,943,935` | `1,153,327,595` | `M1`: `1,620,000,000` |
| 4 | `B_fs stage la j tL t` | `(2000, 2003)` | `2,564,723,745` | `2,045,138,758` | `M2`: `2,600,000,000` |
| 5 | `B_cka_u tL par` | `(235, 238)` | `1,592,817,175` | `961,230,793` | `M1`: `1,620,000,000` |
| 6 | `B_prng_u tL par t` | `(300, 303)` | `1,593,229,145` | `1,183,924,214` | `M1`: `1,620,000,000` |
| 7 | `B_fs_u stage la j tL par t` | `(3250, 3253)` | `3,160,596,245` | `3,072,780,118` | `L`: `3,200,000,000` |
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (PtPrfG SessionRAMReds sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow ramTime ramTimeK)
open ReductionDsl (Comp Iface Ops Sig Ty atomicPureOps bits ckaTargetIface extractPtPrfBaseIface
  fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg dummyPrngStage2AtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey defaultIdOf elimDynRed
  pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (bFsURawExt compileFsMultiDFAtomicExt
  dummyFsStage2AtomicProgExt dynBFs dynBFsExt dynBFsU dynBFsUExt liftStaticRed
  redFSAuthDFCasePaperMultiAtomicProgExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynOuterDFCompiled)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap SessRelocBudget
  StageRelocPolicy)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (qfCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (smDFQueryL smSampL)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine (challSimDF'PaperProg_tight)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (red1HSites red1QSites
  red1RelocCap_relocTight_of_sites relocTightPolicy sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core (compQCount
  compileDynOuterDFRed_sites_le fig8RedQCount fig8RedQCount_compileCkaDFAtomic_le
  fig8RedQCount_compilePrngDFAtomic_le fig8RedQCount_compileSmDFAtomic_le
  fig8RedQCount_dummyFig8SmDFRed_eq fig8RedQCount_dynFig8SingleRed_le
  fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_le
  fig8RedQCount_elimDynRed_dummyFsStage2AtomicProgExt_eq
  fig8RedQCount_elimDynRed_liftStaticRed_dummyFig8SmDFRed_eq queryCountsOK_ckaSessQueryCode_opCap
  queryCountsOK_dfSessQueryCode_opCap queryCountsOK_fsSessQueryCode_opCap
  queryCountsOK_prngSessQueryCode_opCap smOpQ smQCount_le_qfCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesOdfEngine (
  dummyPrngDFShallowProg_qCount_eq_zero redCKAAuthDFPaperBucketProgGen_qCount_le
  redCKAAuthDFPaperProg_qCount_le redCKAAuthDFShiftedPaperGenProg_qCount_le
  redFSAuthDFPaperMultiBucketCoin_qCount_le redFSAuthDFPaperMultiProg_qCount_le
  redFSAuthDFShiftedPaperMultiGenProg_qCount_le redPRNGAuthDFPaperBucketSplitProgGen_qCount_le
  redPRNGAuthDFPaperProg_qCount_le redPRNGAuthDFShiftedPaperGenProg_qCount_le)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesOdf

/-- Record packaging the 7 `OuterDF` site-aware relocation cap fields of
`SessRedsRelocCapsAt P B qep q` (`TightAdviceChainPolicy.lean:1109-1126`) on `D : SessionRAMReds`. -/
structure OuterDFRedsRelocCapsAt (P : StageRelocPolicy) (B : SessRelocBudget P) (qep q : ℕ)
    (D : SessionRAMReds) : Prop where
  challSimDF : Red1RelocCap P B.tierXS_B B.tierXS_I D.challSimDF
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_cka tL t)
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_prng tL t)
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM2_B B.tierM2_I (D.B_fs stage la j tL t)
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_cka_u tL par)
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_prng_u tL par t)
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j < q → Red1RelocCap P B.tierL_B B.tierL_I (D.B_fs_u stage la j tL par t)

/-! ## §1. Arithmetic & Branch Helpers -/

private theorem ite_true_eq {α : Sort _} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_false_eq {α : Sort _} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem q_add_three_lt_pow75 {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    q + 3 < 2 ^ 75 := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hK : ramTimeK = 65536 := rfl
  have hTime : 65536 * ratchetCostBudgetN (q + 2) (qep + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    simp only [sessionRAMTimeMax, ramTime, hK]
    omega
  have hRat : 2 ^ 26 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    have hEq : ratchetCostBudgetN (q + 2) (qep + 1) =
        2 ^ 12 * (q + 3) ^ 2 * (maxForwardJumps + bits (qep + 1)) := rfl
    rw [hEq]
    have hM : 2 ^ 14 ≤ maxForwardJumps + bits (qep + 1) := by
      dsimp only [maxForwardJumps]; omega
    have h1 : 2 ^ 12 * (q + 3) ^ 2 * 2 ^ 14 ≤
        2 ^ 12 * (q + 3) ^ 2 * (maxForwardJumps + bits (qep + 1)) :=
      Nat.mul_le_mul_left _ hM
    have h2 : 2 ^ 26 * (q + 3) ^ 2 = 2 ^ 12 * (q + 3) ^ 2 * 2 ^ 14 := by ring
    omega
  have hSq : 2 ^ 43 * (q + 3) ^ 2 < 2 ^ 192 := by
    have h1 : 2 * (65536 * (2 ^ 26 * (q + 3) ^ 2)) = 2 ^ 43 * (q + 3) ^ 2 := by ring
    have h2 : 2 * (65536 * (2 ^ 26 * (q + 3) ^ 2)) ≤ 2 * (65536 * ratchetCostBudgetN (q + 2) (qep + 1)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 65536 hRat)
    omega
  by_contra hge
  have hle : 2 ^ 75 ≤ q + 3 := Nat.le_of_not_lt hge
  have hsq_le : (2 ^ 75) ^ 2 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left hle 2
  have hpow : 2 ^ 43 * (2 ^ 75) ^ 2 ≤ 2 ^ 43 * (q + 3) ^ 2 := Nat.mul_le_mul_left _ hsq_le
  have hbig : 2 ^ 192 ≤ 2 ^ 43 * (2 ^ 75) ^ 2 := by norm_num
  omega

private theorem bits_le_200_of_lt_pow76 {x : ℕ} (hx : x < 2 ^ 76) : bits x ≤ 200 :=
  bits_le_of_lt_two_pow (by decide) (by
    have h : 2 ^ 76 ≤ 2 ^ 200 := by norm_num
    omega)

private theorem smRedQCount_le_of_qfLen {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {C : ReductionDsl.GameCodec S G} {inT aInT aOutT outT : Ty S}
    (hOpEq : O.Op = CryptoGames.SM.SMOp) (sL : I.smp.Samp → ℕ) (qL : I.Tag → ℕ)
    (hqL : ∀ g, 1115 ≤ qL g) (R : ReductionDsl.CostedReduction O I G C inT aInT aOutT outT)
    (L : ℕ)
    (hL : qfCompLen (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smQOp (hOpEq ▸ o))
        (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smTOpL (hOpEq ▸ o))
        (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smMOpL (hOpEq ▸ o))
        sL qL R.init +
      qfCompLen (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smQOp (hOpEq ▸ o))
        (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smTOpL (hOpEq ▸ o))
        (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smMOpL (hOpEq ▸ o))
        sL qL R.handle +
      qfCompLen (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smQOp (hOpEq ▸ o))
        (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smTOpL (hOpEq ▸ o))
        (fun o => Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros.smMOpL (hOpEq ▸ o))
        sL qL R.finish ≤ L) :
    compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.init +
      compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.handle +
      compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.finish ≤ L / 1115 := by
  have h1 := smQCount_le_qfCompLen hOpEq sL qL hqL R.init
  have h2 := smQCount_le_qfCompLen hOpEq sL qL hqL R.handle
  have h3 := smQCount_le_qfCompLen hOpEq sL qL hqL R.finish
  have hSum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [← Nat.mul_add, ← Nat.mul_add] at hSum
  have hTot := hSum.trans hL
  omega

/-! ## §2. Standalone `(red1QSites, red1HSites)` Bounds on `dynOuterDFCompiled` (All 7 Fields) -/

section OuterDFSites

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-! ### #1 `challSimDF` (`XS`: `qS ≤ 86, hS ≤ 89`) -/

/-- **1. `challSimDF` site-count bound**: `red1QSites ≤ 86 ∧ red1HSites ≤ 89`. -/
theorem dynOuterDFCompiled_challSimDF_sites_le
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    let T := (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).challSimDF
    red1QSites T ≤ 86 ∧ red1HSites T ≤ 89 := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbq : bits q ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
  dsimp only [dynOuterDFCompiled]
  refine compileDynOuterDFRed_sites_le hWin hw0 C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) _
    (queryCountsOK_dfSessQueryCode_opCap hw0 _ _) _ ?_
  have hCore : ∀ qep', qep' ≤ q + 5 →
      fig8RedQCount (I := fig8SmIfaceDF ℓ Pt)
        (dynFig8SingleRed (I₂ := fig8SmIfaceDF ℓ Pt)
          (challSimDF'PaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q)) ≤ 86 := by
    intro qep' hqep'
    have hbqep : bits qep' ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
    dsimp only [challSimDF'PaperAtomicProg]
    refine (fig8RedQCount_dynFig8SingleRed_le (I := fig8SmIfaceDF ℓ Pt) _).trans
      ((fig8RedQCount_compileSmDFAtomic_le _ _).trans ?_)
    exact (smRedQCount_le_of_qfLen rfl smSampL smDFQueryL (fun g => by cases g <;> decide) _ 97000
      (challSimDF'PaperProg_tight q qep' hbq hbqep).1).trans (by decide)
  dsimp only [dynChallSimDF]
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hqep : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam hqep, v1SessionRedsHaltedRaw_eq]
    exact hCore (qep + 1) (by omega)
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
    exact hCore ((q + 4) + 1) (by omega)

/-! ### #2 `B_cka` (`M1`: `qS ≤ 340, hS ≤ 343`) -/

/-- **2. `B_cka tL t` site-count bound**: `red1QSites ≤ 340 ∧ red1HSites ≤ 343` (unconditional in
`tL, t`). -/
theorem dynOuterDFCompiled_B_cka_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (t : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    let T := (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka tL t
    red1QSites T ≤ 340 ∧ red1HSites T ≤ 343 := by
  dsimp only [dynOuterDFCompiled]
  refine compileDynOuterDFRed_sites_le hWin hw0 C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) _
    (queryCountsOK_ckaSessQueryCode_opCap hw0 _ _) _ ?_
  have hRaw : ∀ qep',
      fig8RedQCount (I := ckaTargetIface ℓ Pt)
        (dynFig8SingleRed (I₂ := ckaTargetIface ℓ Pt)
          (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)) ≤ 340 := by
    intro qep'
    by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
    · have hEq : redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t =
          Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT
            (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
            (CryptoGames.SM.Construction.redCKAAuthDFShiftedDir2PaperProg
              (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep' maxForwardJumps (t - 1) t) := by
        dsimp only [redCKAAuthDFCasePaperAtomicProg]; rw [ite_true_eq h1]
      rw [hEq]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compileCkaDFAtomic_le _ _ _).trans
          (redCKAAuthDFShiftedPaperGenProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
            0 qep' maxForwardJumps (t - 1) 0 t))
    · by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
      · have hEq : redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL t =
            Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT
              (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
              (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps (t - 2) t) := by
          dsimp only [redCKAAuthDFCasePaperAtomicProg]; rw [ite_false_eq h1, ite_true_eq h2]
        rw [hEq]
        exact (fig8RedQCount_dynFig8SingleRed_le _).trans
          ((fig8RedQCount_compileCkaDFAtomic_le _ _ _).trans
            (redCKAAuthDFShiftedPaperGenProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qep' maxForwardJumps (t - 2) t t))
      · have hEq : redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL t =
            Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT
              (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
              (CryptoGames.SM.Construction.redCKAAuthDFPaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL t) := by
          dsimp only [redCKAAuthDFCasePaperAtomicProg]; rw [ite_false_eq h1, ite_false_eq h2]
        rw [hEq]
        exact (fig8RedQCount_dynFig8SingleRed_le _).trans
          ((fig8RedQCount_compileCkaDFAtomic_le _ _ _).trans
            ((redCKAAuthDFPaperProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qep' maxForwardJumps tL t).trans (by decide)))
  by_cases hqep : qep ≤ q + 4
  · have hEq : dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t =
        dynFig8SingleRed (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam (qep + 1) q tL t) := by
      dsimp only [dynBCka]
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
          decT lam hqep, v1SessionRedsHaltedRaw_eq]
      rfl
    rw [hEq]; exact hRaw (qep + 1)
  · by_cases hlt : t < (q + 4 + 1) + 2
    · have hEq : dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t =
          dynFig8SingleRed (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam (q + 4 + 1) q tL t) := by
        dsimp only [dynBCka]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions, clampDFRed]
        simp only [hlt, ↓reduceIte]; rfl
      rw [hEq]; exact hRaw (q + 4 + 1)
    · have hEq : dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t =
          dynFig8SingleRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt)) := by
        dsimp only [dynBCka]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions, clampDFRed]
        simp only [hlt, ↓reduceIte]
      rw [hEq]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmDFRed_eq]; exact Nat.zero_le _)

/-! ### #3 `B_prng` (`M1`: `qS ≤ 255, hS ≤ 258`) -/

/-- **3. `B_prng tL t` site-count bound**: `red1QSites ≤ 255 ∧ red1HSites ≤ 258` (unconditional in
`tL, t`). -/
theorem dynOuterDFCompiled_B_prng_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (t : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    let T := (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng tL t
    red1QSites T ≤ 255 ∧ red1HSites T ≤ 258 := by
  dsimp only [dynOuterDFCompiled]
  refine compileDynOuterDFRed_sites_le hWin hw0 C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) _
    (queryCountsOK_prngSessQueryCode_opCap hw0 _ _) _ ?_
  have hRaw : ∀ qep',
      fig8RedQCount (I := prngTargetIface ℓ Pt)
        (dynFig8SingleRed (I₂ := prngTargetIface ℓ Pt)
          (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)) ≤ 255 := by
    intro qep'
    by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
    · have hEq : redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t =
          Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT
            (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
            (CryptoGames.SM.Construction.redPRNGAuthDFShiftedDir2PaperProg
              (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep' maxForwardJumps (t - 1) t) := by
        dsimp only [redPRNGAuthDFCasePaperAtomicProg]; rw [ite_true_eq h1]
      rw [hEq]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compilePrngDFAtomic_le _ _ _).trans
          (redPRNGAuthDFShiftedPaperGenProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
            0 qep' maxForwardJumps (t - 1) t false))
    · by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
      · have hEq : redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL t =
            Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT
              (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
              (CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps (t - 2) t) := by
          dsimp only [redPRNGAuthDFCasePaperAtomicProg]; rw [ite_false_eq h1, ite_true_eq h2]
        rw [hEq]
        exact (fig8RedQCount_dynFig8SingleRed_le _).trans
          ((fig8RedQCount_compilePrngDFAtomic_le _ _ _).trans
            (redPRNGAuthDFShiftedPaperGenProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qep' maxForwardJumps (t - 2) t true))
      · have hEq : redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL t =
            Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT
              (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
              (CryptoGames.SM.Construction.redPRNGAuthDFPaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL t) := by
          dsimp only [redPRNGAuthDFCasePaperAtomicProg]; rw [ite_false_eq h1, ite_false_eq h2]
        rw [hEq]
        exact (fig8RedQCount_dynFig8SingleRed_le _).trans
          ((fig8RedQCount_compilePrngDFAtomic_le _ _ _).trans
            (redPRNGAuthDFPaperProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qep' maxForwardJumps tL t))
  by_cases hqep : qep ≤ q + 4
  · have hEq : dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t =
        dynFig8SingleRed (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam (qep + 1) q tL t) := by
      dsimp only [dynBPrng]
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
          decT lam hqep, v1SessionRedsHaltedRaw_eq]
      rfl
    rw [hEq]; exact hRaw (qep + 1)
  · by_cases hlt : t < (q + 4 + 1) + 2
    · have hEq : dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t =
          dynFig8SingleRed (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam (q + 4 + 1) q tL t) := by
        dsimp only [dynBPrng]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions, clampDFRed]
        simp only [hlt, ↓reduceIte]; rfl
      rw [hEq]; exact hRaw (q + 4 + 1)
    · have hEq : dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t =
          dynFig8SingleRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (prngTargetIface ℓ Pt)) := by
        dsimp only [dynBPrng]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions, clampDFRed]
        simp only [hlt, ↓reduceIte]
      rw [hEq]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmDFRed_eq]; exact Nat.zero_le _)

/-! ### #4 `B_fs` (`M2`: `qS ≤ 2000, hS ≤ 2003`) -/

/-- **4. `B_fs stage la j tL t` site-count bound**: `red1QSites ≤ 2000 ∧ red1HSites ≤ 2003`
(unconditional in `stage, la, j, tL, t`). -/
theorem dynOuterDFCompiled_B_fs_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    let T := (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs
      stage la j tL t
    red1QSites T ≤ 2000 ∧ red1HSites T ≤ 2003 := by
  dsimp only [dynOuterDFCompiled]
  refine compileDynOuterDFRed_sites_le hWin hw0 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    _ (queryCountsOK_fsSessQueryCode_opCap hw0 _ _) _ ?_
  have hRaw : ∀ qepR,
      fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
        (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage la j
            (min (2 * q) (q + 2)) q qepR tL t)) ≤ 2000 := by
    intro qepR
    by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
    · by_cases hc1 : t ≤ qepR + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
      · have hEq : redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage la
            j (min (2 * q) (q + 2)) q qepR tL t =
            compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR
              (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
              (Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedDir2PaperMultiProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) qepR maxForwardJumps (t - 1) t la) := by
          dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]; rw [ite_true_eq h1, ite_true_eq hc1]
        rw [hEq]
        exact (fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_le _ _ _ _ _ _ _).trans
          (redFSAuthDFShiftedPaperMultiGenProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
            0 qepR maxForwardJumps (t - 1) t false la)
      · have hEq : redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage la
            j (min (2 * q) (q + 2)) q qepR tL t =
            dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam := by
          dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]; rw [ite_true_eq h1, ite_false_eq hc1]
        rw [hEq, fig8RedQCount_elimDynRed_dummyFsStage2AtomicProgExt_eq]; exact Nat.zero_le _
    · by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
      · by_cases hc2 : t ≤ qepR + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
        · have hEq : redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage
              la j (min (2 * q) (q + 2)) q qepR tL t =
              compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR
                (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
                (Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiProg
                  (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qepR maxForwardJumps (t - 2) t la) := by
            dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
            rw [ite_false_eq h1, ite_true_eq h2, ite_true_eq hc2]
          rw [hEq]
          exact (fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_le _ _ _ _ _ _ _).trans
            (redFSAuthDFShiftedPaperMultiGenProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qepR maxForwardJumps (t - 2) t true la)
        · have hEq : redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage
              la j (min (2 * q) (q + 2)) q qepR tL t =
              dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam := by
            dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
            rw [ite_false_eq h1, ite_true_eq h2, ite_false_eq hc2]
          rw [hEq, fig8RedQCount_elimDynRed_dummyFsStage2AtomicProgExt_eq]; exact Nat.zero_le _
      · by_cases hc3 : t ≤ qepR + 3 ∧ (∀ x, tL = some x → x ≤ qepR + 3) ∧
            min (2 * q) (q + 2) ≤ 2 * q + 2
        · have hEq : redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage
              la j (min (2 * q) (q + 2)) q qepR tL t =
              compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR
                (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
                (CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg
                  (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qepR maxForwardJumps la tL t) := by
            dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
            rw [ite_false_eq h1, ite_false_eq h2, ite_true_eq hc3]
          rw [hEq]
          exact (fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_le _ _ _ _ _ _ _).trans
            (redFSAuthDFPaperMultiProg_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
              1 qepR maxForwardJumps la tL t)
        · have hEq : redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage
              la j (min (2 * q) (q + 2)) q qepR tL t =
              dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam := by
            dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
            rw [ite_false_eq h1, ite_false_eq h2, ite_false_eq hc3]
          rw [hEq, fig8RedQCount_elimDynRed_dummyFsStage2AtomicProgExt_eq]; exact Nat.zero_le _
  by_cases hqep : qep ≤ q + 4
  · have hEq : dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t =
        elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage la j
            (min (2 * q) (q + 2)) q (qep + 1) tL t) := by
      dsimp only [dynBFs, dynBFsExt]; rw [ite_true_eq hqep]
    rw [hEq]; exact hRaw (qep + 1)
  · by_cases hlt : t < (q + 4 + 1) + 2
    · have hEq : dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t =
          elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
            (redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage la j
              (min (2 * q) (q + 2)) q (q + 4 + 1) tL t) := by
        dsimp only [dynBFs, dynBFsExt]; rw [ite_false_eq hqep, ite_true_eq hlt]
      rw [hEq]; exact hRaw (q + 4 + 1)
    · have hEq : dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t =
          elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
            (liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))) := by
        dsimp only [dynBFs, dynBFsExt]; rw [ite_false_eq hqep, ite_false_eq hlt]
      rw [hEq, fig8RedQCount_elimDynRed_liftStaticRed_dummyFig8SmDFRed_eq]; exact Nat.zero_le _

/-! ### #5 `B_cka_u` (`M1`: `qS ≤ 235, hS ≤ 238`) -/

/-- **5. `B_cka_u tL par` site-count bound**: `red1QSites ≤ 235 ∧ red1HSites ≤ 238` (unconditional
in `tL, par`). -/
theorem dynOuterDFCompiled_B_cka_u_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (par : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    let T := (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka_u
      tL par
    red1QSites T ≤ 235 ∧ red1HSites T ≤ 238 := by
  dsimp only [dynOuterDFCompiled]
  refine compileDynOuterDFRed_sites_le hWin hw0 C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) _
    (queryCountsOK_ckaSessQueryCode_opCap hw0 _ _) _ ?_
  have hRaw : ∀ qep',
      fig8RedQCount (I := ckaTargetIface ℓ Pt)
        (dynFig8SingleRed (I₂ := ckaTargetIface ℓ Pt)
          (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL par)) ≤ 235 := by
    intro qep'
    dsimp only [redCKAAuthDFPaperBucketAtomicProg]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compileCkaDFAtomic_le _ _ _).trans
        (redCKAAuthDFPaperBucketProgGen_qCount_le (q + 1) ((q + 1) * (maxForwardJumps + 1))
          1 (3 + 1) qep' maxForwardJumps tL par))
  by_cases hqep : qep ≤ q + 4
  · have hEq : dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par =
        dynFig8SingleRed (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam (qep + 1) q tL par) := by
      dsimp only [dynBCkaU]
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
          decT lam hqep, v1SessionRedsHaltedRaw_eq]
      rfl
    rw [hEq]; exact hRaw (qep + 1)
  · by_cases hcl : tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1)
    · have hEq : dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par =
          dynFig8SingleRed (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam (q + 4 + 1) q tL par) := by
        dsimp only [dynBCkaU]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions]
        simp only [hcl, ↓reduceIte]; rfl
      rw [hEq]; exact hRaw (q + 4 + 1)
    · have hEq : dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par =
          dynFig8SingleRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt)) := by
        dsimp only [dynBCkaU]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions]
        simp only [hcl, ↓reduceIte]
      rw [hEq]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmDFRed_eq]; exact Nat.zero_le _)

/-! ### #6 `B_prng_u` (`M1`: `qS ≤ 300, hS ≤ 303`) -/

/-- **6. `B_prng_u tL par t` site-count bound**: `red1QSites ≤ 300 ∧ red1HSites ≤ 303`
(unconditional in `tL, par, t`). -/
theorem dynOuterDFCompiled_B_prng_u_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (par : Bool) (t : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    let T := (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng_u
      tL par t
    red1QSites T ≤ 300 ∧ red1HSites T ≤ 303 := by
  dsimp only [dynOuterDFCompiled]
  refine compileDynOuterDFRed_sites_le hWin hw0 C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) _
    (queryCountsOK_prngSessQueryCode_opCap hw0 _ _) _ ?_
  have hRaw : ∀ qep',
      fig8RedQCount (I := prngTargetIface ℓ Pt)
        (dynFig8SingleRed (I₂ := prngTargetIface ℓ Pt)
          (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t)) ≤ 300 := by
    intro qep'
    by_cases h1 : CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t =
        true
    · have hEq : redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t =
          Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT
            (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
            (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
              (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL par false t) := by
        dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg]; rw [ite_true_eq h1]
      rw [hEq]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compilePrngDFAtomic_le _ _ _).trans
          (redPRNGAuthDFPaperBucketSplitProgGen_qCount_le (q + 1)
            ((q + 1) * (maxForwardJumps + 1)) 1 (3 + 1) qep' maxForwardJumps tL par false t))
    · by_cases h2 : (decide (healEpoch tL < t) &&
          CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1)) =
          true
      · have hEq : redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t =
            Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT
              (idsOf defaultIdKey defaultIdKey) lam ((q + 1) * (maxForwardJumps + 1))
              (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL par true
                (t - 1)) := by
          dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg]; rw [ite_false_eq h1, ite_true_eq h2]
        rw [hEq]
        exact (fig8RedQCount_dynFig8SingleRed_le _).trans
          ((fig8RedQCount_compilePrngDFAtomic_le _ _ _).trans
            (redPRNGAuthDFPaperBucketSplitProgGen_qCount_le (q + 1)
              ((q + 1) * (maxForwardJumps + 1)) 1 (3 + 1) qep' maxForwardJumps tL par true (t - 1)))
      · have hEq : redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t =
            Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT
              (idsOf defaultIdKey defaultIdKey) lam 0
              (Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.dummyPrngDFShallowProg
                Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam) := by
          dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg, dummyPrngStage2AtomicProg]
          rw [ite_false_eq h1, ite_false_eq h2]
        rw [hEq]
        exact (fig8RedQCount_dynFig8SingleRed_le _).trans
          ((fig8RedQCount_compilePrngDFAtomic_le _ _ _).trans
            (by rw [dummyPrngDFShallowProg_qCount_eq_zero]; exact Nat.zero_le _))
  by_cases hqep : qep ≤ q + 4
  · have hEq : dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t =
        dynFig8SingleRed (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam (qep + 1) q tL par t) := by
      dsimp only [dynBPrngU]
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
          decT lam hqep, v1SessionRedsHaltedRaw_eq]
      rfl
    rw [hEq]; exact hRaw (qep + 1)
  · by_cases hcl : tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧
        t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2)
    · have hEq : dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t =
          dynFig8SingleRed (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ
            encT (idsOf defaultIdKey defaultIdKey) lam (q + 4 + 1) q tL par t) := by
        dsimp only [dynBPrngU]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions]
        rw [ite_true_eq hcl]; rfl
      rw [hEq]; exact hRaw (q + 4 + 1)
    · have hEq : dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t =
          dynFig8SingleRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (prngTargetIface ℓ Pt)) := by
        dsimp only [dynBPrngU]
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
            decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
        dsimp only [clampSessionCostedReductions]
        rw [ite_false_eq hcl]
      rw [hEq]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmDFRed_eq]; exact Nat.zero_le _)

/-! ### #7 `B_fs_u` (`L`: `qS ≤ 3250, hS ≤ 3253`) -/

/-- **7. `B_fs_u stage la j tL par t` site-count bound**: `red1QSites ≤ 3250 ∧ red1HSites ≤ 3253`
(unconditional in `stage, la, j, tL, par, t`). -/
theorem dynOuterDFCompiled_B_fs_u_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    let T := (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs_u
      stage la j tL par t
    red1QSites T ≤ 3250 ∧ red1HSites T ≤ 3253 := by
  dsimp only [dynOuterDFCompiled]
  refine compileDynOuterDFRed_sites_le hWin hw0 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    _ (queryCountsOK_fsSessQueryCode_opCap hw0 _ _) _ ?_
  have hRaw : ∀ qepR,
      fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
        (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam qepR q stage la j tL par t)) ≤ 3250 := by
    intro qepR
    by_cases hc1 : healEpoch tL ≤ t ∧ t ≤ min qepR (q + 11) + 3 ∧ j < q
    · by_cases hc2 : (∀ x, tL = some x → x ≤ min qepR (q + 11) + 3) ∧
          min (2 * q) (q + 2) ≤ 2 * q + 2
      · have hEq : bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam qepR q stage la j tL par t =
            compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la
              (q * (t - healEpoch tL) + j) (min qepR (q + 11)) (min (2 * q) (q + 2))
              ((q + 1) * (maxForwardJumps + 1))
              (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
                ℓ Pt C Dh encPt encT defaultIdOf lam ((q + 1) * (maxForwardJumps + 1))
                (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg
                  (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 (min qepR (q + 11))
                  maxForwardJumps true la tL par)
                (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg
                  (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 (min qepR (q + 11))
                  maxForwardJumps false la tL par)) := by
          dsimp only [bFsURawExt]; rw [ite_true_eq hc1, ite_true_eq hc2]
        rw [hEq]
        exact (fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_le _ _ _ _ _ _ _).trans
          (redFSAuthDFPaperMultiBucketCoin_qCount_le C Dh encPt encT defaultIdOf lam
            (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 (min qepR (q + 11))
            maxForwardJumps la tL par)
      · have hEq : bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam qepR q stage la j tL par t =
            dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam := by
          dsimp only [bFsURawExt]; rw [ite_true_eq hc1, ite_false_eq hc2]
        rw [hEq, fig8RedQCount_elimDynRed_dummyFsStage2AtomicProgExt_eq]; exact Nat.zero_le _
    · have hEq : bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam qepR q stage la j tL par t =
          dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam := by
        dsimp only [bFsURawExt]; rw [ite_false_eq hc1]
      rw [hEq, fig8RedQCount_elimDynRed_dummyFsStage2AtomicProgExt_eq]; exact Nat.zero_le _
  by_cases hqep : qep ≤ q + 4
  · have hEq : dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t =
        elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam (qep + 1) q stage la j tL par t) := by
      dsimp only [dynBFsU, dynBFsUExt]; rw [ite_true_eq hqep]
    rw [hEq]; exact hRaw (qep + 1)
  · by_cases hcl : tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧
        t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2)
    · have hEq : dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t =
          elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
            (bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam (q + 4 + 1) q stage la j tL par t) := by
        dsimp only [dynBFsU, dynBFsUExt]; rw [ite_false_eq hqep, ite_true_eq hcl]
      rw [hEq]; exact hRaw (q + 4 + 1)
    · have hEq : dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t =
          elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
            (liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))) := by
        dsimp only [dynBFsU, dynBFsUExt]; rw [ite_false_eq hqep, ite_false_eq hcl]
      rw [hEq, fig8RedQCount_elimDynRed_liftStaticRed_dummyFig8SmDFRed_eq]; exact Nat.zero_le _

/-! ## §3. Parametric `Red1StaticCap → Red1RelocCap relocTightPolicy` Combiners (All 7 Fields) -/

/-- **1. Parametric `challSimDF` combiner**: lifts any `Red1StaticCap b l` to `Red1RelocCap`
at `(qS = 86, hS = 89)`. -/
theorem dynOuterDFCompiled_challSimDF_relocCap_of_static
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    {b l capB capI : ℕ}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hSt : Red1StaticCap b l
      (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).challSimDF)
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * 86 + 1409 * 89 + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).challSimDF := by
  have hSi := dynOuterDFCompiled_challSimDF_sites_le hWin hW C K Dh encPt encT decT lam hw0 extraTbl
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2 hbCap hFit

/-- **2. Parametric `B_cka` combiner**: lifts any `Red1StaticCap b l` to `Red1RelocCap`
at `(qS = 340, hS = 343)`. -/
theorem dynOuterDFCompiled_B_cka_relocCap_of_static
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (t : ℕ) {b l capB capI : ℕ}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hSt : Red1StaticCap b l
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka tL t))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * 340 + 1409 * 343 + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka tL t) := by
  have hSi := dynOuterDFCompiled_B_cka_sites_le (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL t extraTbl
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2 hbCap hFit

/-- **3. Parametric `B_prng` combiner**: lifts any `Red1StaticCap b l` to `Red1RelocCap`
at `(qS = 255, hS = 258)`. -/
theorem dynOuterDFCompiled_B_prng_relocCap_of_static
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (t : ℕ) {b l capB capI : ℕ}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hSt : Red1StaticCap b l
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng tL t))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * 255 + 1409 * 258 + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng tL t) := by
  have hSi := dynOuterDFCompiled_B_prng_sites_le (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL t extraTbl
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2 hbCap hFit

/-- **4. Parametric `B_fs` combiner**: lifts any `Red1StaticCap b l` to `Red1RelocCap`
at `(qS = 2000, hS = 2003)`. -/
theorem dynOuterDFCompiled_B_fs_relocCap_of_static
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) {b l capB capI : ℕ}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hSt : Red1StaticCap b l
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs
        stage la j tL t))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * 2000 + 1409 * 2003 + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs
        stage la j tL t) := by
  have hSi := dynOuterDFCompiled_B_fs_sites_le (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 stage la j tL t extraTbl
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2 hbCap hFit

/-- **5. Parametric `B_cka_u` combiner**: lifts any `Red1StaticCap b l` to `Red1RelocCap`
at `(qS = 235, hS = 238)`. -/
theorem dynOuterDFCompiled_B_cka_u_relocCap_of_static
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (par : Bool) {b l capB capI : ℕ}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hSt : Red1StaticCap b l
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka_u
        tL par))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * 235 + 1409 * 238 + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka_u
        tL par) := by
  have hSi := dynOuterDFCompiled_B_cka_u_sites_le (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL par extraTbl
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2 hbCap hFit

/-- **6. Parametric `B_prng_u` combiner**: lifts any `Red1StaticCap b l` to `Red1RelocCap`
at `(qS = 300, hS = 303)`. -/
theorem dynOuterDFCompiled_B_prng_u_relocCap_of_static
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (par : Bool) (t : ℕ) {b l capB capI : ℕ}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hSt : Red1StaticCap b l
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng_u
        tL par t))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * 300 + 1409 * 303 + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng_u
        tL par t) := by
  have hSi := dynOuterDFCompiled_B_prng_u_sites_le (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL par t extraTbl
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2 hbCap hFit

/-- **7. Parametric `B_fs_u` combiner**: lifts any `Red1StaticCap b l` to `Red1RelocCap`
at `(qS = 3250, hS = 3253)`. -/
theorem dynOuterDFCompiled_B_fs_u_relocCap_of_static
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) {b l capB capI : ℕ}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hSt : Red1StaticCap b l
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs_u
        stage la j tL par t))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * 3250 + 1409 * 3253 + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs_u
        stage la j tL par t) := by
  have hSi := dynOuterDFCompiled_B_fs_u_sites_le (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 stage la j tL par t extraTbl
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2 hbCap hFit

/-! ## §4. `SessChainBudget.tight36 → sessRelocBudget_tight33` Combiners on `dynSessionRAMRedsTight` -/

/-- **1. `XS` `tight33` combiner (`162,812,813 ≤ 170,000,000`)** for `challSimDF`. -/
theorem dynSessionRAMRedsTight_challSimDF_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (hSt : Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).challSimDF) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).challSimDF :=
  dynOuterDFCompiled_challSimDF_relocCap_of_static hWin hW C K Dh encPt encT decT lam hw0
    (atomicSpqrStateSplitTbl ℓ Pt w) hSt (by decide) (by decide)

/-- **2. `M1` `tight33` combiner (`1,593,482,665 ≤ 1,620,000,000`)** for `B_cka tL t`. -/
theorem dynSessionRAMRedsTight_B_cka_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) (tL : Option ℕ) (t : ℕ)
    (hSt : Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_cka tL t)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_cka tL t) :=
  dynOuterDFCompiled_B_cka_relocCap_of_static (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL t (atomicSpqrStateSplitTbl ℓ Pt w) hSt
    (by decide) (by decide)

/-- **3. `M1` `tight33` combiner (`1,592,943,935 ≤ 1,620,000,000`)** for `B_prng tL t`. -/
theorem dynSessionRAMRedsTight_B_prng_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) (tL : Option ℕ) (t : ℕ)
    (hSt : Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_prng tL t)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_prng tL t) :=
  dynOuterDFCompiled_B_prng_relocCap_of_static (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL t (atomicSpqrStateSplitTbl ℓ Pt w) hSt
    (by decide) (by decide)

/-- **4. `M2` `tight33` combiner (`2,564,723,745 ≤ 2,600,000,000`)** for `B_fs stage la j tL t`. -/
theorem dynSessionRAMRedsTight_B_fs_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (hSt : Red1StaticCap SessChainBudget.tight36.tierM2_B SessChainBudget.tight36.tierM2_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_fs stage la j tL t)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM2_B sessRelocBudget_tight33.tierM2_I
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_fs stage la j tL t) :=
  dynOuterDFCompiled_B_fs_relocCap_of_static (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 stage la j tL t (atomicSpqrStateSplitTbl ℓ Pt w) hSt
    (by decide) (by decide)

/-- **5. `M1` `tight33` combiner (`1,592,817,175 ≤ 1,620,000,000`)** for `B_cka_u tL par`. -/
theorem dynSessionRAMRedsTight_B_cka_u_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) (tL : Option ℕ) (par : Bool)
    (hSt : Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_cka_u tL par)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_cka_u tL par) :=
  dynOuterDFCompiled_B_cka_u_relocCap_of_static (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL par (atomicSpqrStateSplitTbl ℓ Pt w) hSt
    (by decide) (by decide)

/-- **6. `M1` `tight33` combiner (`1,593,229,145 ≤ 1,620,000,000`)** for `B_prng_u tL par t`. -/
theorem dynSessionRAMRedsTight_B_prng_u_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (hSt : Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_prng_u tL par t)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_prng_u tL par t) :=
  dynOuterDFCompiled_B_prng_u_relocCap_of_static (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 tL par t (atomicSpqrStateSplitTbl ℓ Pt w) hSt
    (by decide) (by decide)

/-- **7. `L` `tight33` combiner (`3,160,596,245 ≤ 3,200,000,000`)** for `B_fs_u stage la j tL par t`. -/
theorem dynSessionRAMRedsTight_B_fs_u_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (hSt : Red1StaticCap SessChainBudget.tight36.tierL_B SessChainBudget.tight36.tierL_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_fs_u stage la j tL par t)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierL_B sessRelocBudget_tight33.tierL_I
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_fs_u stage la j tL par t) :=
  dynOuterDFCompiled_B_fs_u_relocCap_of_static (n := n) (qep := qep) (q := q)
    hWin C K Dh encPt encT decT lam hw0 stage la j tL par t (atomicSpqrStateSplitTbl ℓ Pt w) hSt
    (by decide) (by decide)

/-- **Complete `7 / 7` `OuterDF` site-aware `2 ^ 33` (`1` GiB) bundle combiner**:
accepts the exact 7-conjunction returned by `TightAdviceOuterDF.dynOuterDFReds_tight36` and
produces `OuterDFRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33 qep q
(dynSessionRAMRedsTight ...)` in 1 line. -/
theorem dynOuterDFReds_tight33_of_tight36
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (hStatic :
      let B := SessChainBudget.tight36
      let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8
      Red1StaticCap B.tierXS_B B.tierXS_L D.challSimDF ∧
      (∀ (tL : Option ℕ) (t : ℕ),
        t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
        Red1StaticCap B.tierM1_B B.tierM1_L (D.B_cka tL t)) ∧
      (∀ (tL : Option ℕ) (t : ℕ),
        t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
        Red1StaticCap B.tierM1_B B.tierM1_L (D.B_prng tL t)) ∧
      (∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
        j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
        Red1StaticCap B.tierM2_B B.tierM2_L (D.B_fs stage la j tL t)) ∧
      (∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
        Red1StaticCap B.tierM1_B B.tierM1_L (D.B_cka_u tL par)) ∧
      (∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
        tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
        Red1StaticCap B.tierM1_B B.tierM1_L (D.B_prng_u tL par t)) ∧
      (∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
        tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
        j < q → Red1StaticCap B.tierL_B B.tierL_L (D.B_fs_u stage la j tL par t))) :
    OuterDFRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33 qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8) where
  challSimDF :=
    dynSessionRAMRedsTight_challSimDF_tight33_of_tight36 hWin hW C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8 hStatic.1
  B_cka tL t ht htL :=
    dynSessionRAMRedsTight_B_cka_tight33_of_tight36 hWin C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8 tL t (hStatic.2.1 tL t ht htL)
  B_prng tL t ht htL :=
    dynSessionRAMRedsTight_B_prng_tight33_of_tight36 hWin C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8 tL t (hStatic.2.2.1 tL t ht htL)
  B_fs stage la j tL t hj ht htL :=
    dynSessionRAMRedsTight_B_fs_tight33_of_tight36 hWin C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8 stage la j tL t (hStatic.2.2.2.1 stage la j tL t hj ht htL)
  B_cka_u tL par htL :=
    dynSessionRAMRedsTight_B_cka_u_tight33_of_tight36 hWin C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8 tL par (hStatic.2.2.2.2.1 tL par htL)
  B_prng_u tL par t htL ht :=
    dynSessionRAMRedsTight_B_prng_u_tight33_of_tight36 hWin C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8 tL par t (hStatic.2.2.2.2.2.1 tL par t htL ht)
  B_fs_u stage la j tL par t htL ht hj :=
    dynSessionRAMRedsTight_B_fs_u_tight33_of_tight36 hWin C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8 stage la j tL par t
      (hStatic.2.2.2.2.2.2 stage la j tL par t htL ht hj)

end OuterDFSites

end Computational.Proofs.WordRAM.Session.TightAdviceSitesOdf
