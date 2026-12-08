/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight and dynOuterDFCompiled appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap and SessChainBudget appear in exported theorems
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros
import Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFBucketEngine
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsEngine
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros
import Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-!
# Tight Static `(ramProgramBits, length)` Caps for All 7 `OuterDF` Reductions (`TightAdviceOuterDF`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open MainSecurity (BitCodec RAMWordWindow RAMWidthOK)
open SessionPrim (sessPrimSpec)
open ReductionDsl (bits atomicPureOps atomicFig8Ops atomicSig fig8SmIfaceDF ckaTargetIface
  prngTargetIface fsaeadHeaderIface extractPtPrfBaseIface fig8SmCodecDF CostedReduction Iface Ty)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedRaw v1SessionRedsHaltedClamped
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedClamped_bounded
  v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG CkaG PrngG FsG PtPrfG sessionRAMTimeMax)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductions clampDFRed dummyFig8SmDFRed)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg dummyPrngStage2AtomicProg)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps compOpW)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey defaultIdOf elimDynRed
  pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8SingleRed dynChallSimDF dynBCka
  dynBPrng dynBCkaU dynBPrngU)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt
  dynBFsExt_inst redFSAuthDFCasePaperMultiAtomicProgExt compileFsMultiDFAtomicExt
  dummyFsStage2AtomicProgExt liftStaticRed dynBFsU dynBFsUExt dynBFsUExt_inst bFsURawExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterDFRed
  dynOuterDFCompiled)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessCoinBaseRedParams SessBaseRedParams)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp ptStbl fig8ToSessOps)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (prngQC fsQC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDF_hWidth outerHB outerDFDelta
  outerDFTD outerDFTS outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap dfSessQueryCode_opCap)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (liftCompLen sessOpLenTight sessOpWTight)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (dfChalTagLen)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp
  dfSessQueryCode_opCap_clamp_queryLBy_sharp ckaSessQueryCode_opCap_clamp_queryLBy_sharp
  prngSessQueryCode_opCap_clamp_queryLBy_sharp fsSessQueryCode_opCap_clamp_queryLBy_sharp)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (compileDynOuterDFRed_tight
  compileDynOuterDFRed_cw_tight dfQC_caps_tight ckaOpCapQC_caps_tight prngQC_caps_tight
  fsQC_caps_tight dynFig8SingleRed_litW_le_211M elimDynRed_fig8_litW_le_211M)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (
  redOps_dynFig8SingleRed_smallHmac redOps_compileSmDFAtomic_smallHmac
  redOps_compileCkaDFAtomic_smallHmac redOps_compilePrngDFAtomic_smallHmac
  redOps_dummyFig8SmDFRed_smallHmac dynFig8SingleRed_compileSmDFAtomic_tight
  dynFig8SingleRed_compileCkaDFAtomic_cw_le dynFig8SingleRed_compilePrngDFAtomic_cw_le
  dynFig8SingleRed_dummyFig8SmDFRed_cw_le)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine (challSimDF'PaperProg_tight)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks (redCKAAuthDFPaperProg_cw_le
  redCKAAuthDFShiftedPaperGenProg_cw_le redPRNGAuthDFPaperProg_cw_le
  redPRNGAuthDFShiftedPaperGenProg_cw_le)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (
  elimDynRed_dummyFsStage2AtomicProgExt_tight_le
  elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le)
open Computational.Proofs.WordRAM.Session.TightAdviceOuterDFBucketEngine (
  redCKAAuthDFPaperBucketProgGen_cw_le redPRNGAuthDFPaperBucketSplitProgGen_cw_le
  dummyPrngDFShallowProg_cw_le)
open Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter (
  elimDynRed_compileFsMultiDFAtomicExt_sharp_le)
open Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsEngine (
  redFSAuthDFPaperMultiProg_multiFsSharp redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp
  redFSAuthDFPaperMultiBucketCoin_multiFsSharp)

namespace Computational.Proofs.WordRAM.Session.TightAdviceOuterDF

/-! ## §1. Arithmetic, Branch & Shared Static-Cap Helpers -/

private theorem ite_true_eq {α : Sort _} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_false_eq {α : Sort _} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem hWidth_bits_le_200 {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ k ≤ q + 5, bits k ≤ 200 := by
  have hfit := outerDF_hWidth (qep := qep) hWin hℓ hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le hfit hw2).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by
    unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hpow : 2 ^ 192 + 5 < 2 ^ 200 := by norm_num
  have hq : q + 5 < 2 ^ 200 := by
    have hmul : q + 2 ≤ 35 * (2 ^ 40 * (q + 2)) := by
      have : 1 ≤ 35 * 2 ^ 40 := by norm_num
      simpa only [Nat.one_mul, Nat.mul_assoc] using Nat.mul_le_mul_right (q + 2) this
    omega
  intro k hk
  exact bits_le_of_lt_two_pow (by decide : 0 < 200) (by omega)

/-- Shared weighted-cost + `RedOps` certificate shape for `B_cka`, `B_prng`, `B_cka_u`, `B_prng_u`. -/
private abbrev SingleCWSpec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool) (M : ℕ) : Prop :=
  let RS := fig8ToSessOps K decT R₀
  RedOps (fun o => fig8SmallHmacOpB o = true) R₀ ∧
  434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish) +
    (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish) ≤ M

/-- Shared `(len, opW, RedOps)` certificate shape for `B_fs` and `B_fs_u`. -/
private abbrev FsMultiSpec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      rIn .unit .bool .bool) (Lcap WopCap : ℕ) : Prop :=
  let RS := fig8ToSessOps K decT R₀
  liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ Lcap ∧
  compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
    compOpW (sessOpWTight ℓ) RS.finish ≤ WopCap ∧
  RedOps (fun o => fig8SmallHmacOpB o = true) R₀

private theorem dummySingleCW {ℓ M : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hM : 200000 ≤ M) :
    SingleCWSpec W C K Dh encPt encT decT lam I
      (dynFig8SingleRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I))) M :=
  ⟨redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmDFRed_smallHmac _),
   (dynFig8SingleRed_dummyFig8SmDFRed_cw_le (K := K) (decT := decT) (W := W) hℓ I
     (fun _ => 1100)).trans hM⟩

private theorem dummyFsMultiSpec {ℓ Lcap WopCap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hL : 1000 ≤ Lcap) :
    FsMultiSpec C K Dh encPt encT decT lam
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))))
      Lcap WopCap := by
  have h := elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le (ℓ := ℓ) (Pt := Pt) (C := C)
    (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  exact ⟨h.1.trans hL, h.2.1.le.trans (Nat.zero_le _), h.2.2⟩

private theorem dummyStage2FsMultiSpec {ℓ Lcap WopCap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hL : 6000 ≤ Lcap) :
    FsMultiSpec C K Dh encPt encT decT lam
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam)) Lcap WopCap := by
  have h := elimDynRed_dummyFsStage2AtomicProgExt_tight_le (ℓ := ℓ) (Pt := Pt) (C := C)
    (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  exact ⟨h.1.trans hL, h.2.1.le.trans (Nat.zero_le _), h.2.2⟩

private theorem clampedSingleCW {ℓ qep q M : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {R_clamped : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    {rawOf : ℕ → CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    (Pcl : Prop) [Decidable Pcl]
    (hLe : qep ≤ q + 4 → R_clamped = rawOf (qep + 1))
    (hGtIn : ¬ qep ≤ q + 4 → Pcl → R_clamped = rawOf (q + 4 + 1))
    (hGtOut : ¬ qep ≤ q + 4 → ¬ Pcl →
      R_clamped = dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I))
    (hRaw : ∀ qep', SingleCWSpec W C K Dh encPt encT decT lam I (dynFig8SingleRed (rawOf qep')) M)
    (hM : 200000 ≤ M) :
    SingleCWSpec W C K Dh encPt encT decT lam I (dynFig8SingleRed R_clamped) M := by
  by_cases hqep : qep ≤ q + 4
  · rw [hLe hqep]; exact hRaw (qep + 1)
  · by_cases hcl : Pcl
    · rw [hGtIn hqep hcl]; exact hRaw (q + 4 + 1)
    · rw [hGtOut hqep hcl]; exact dummySingleCW hℓ C K Dh encPt encT decT lam I hM

/-! ## §2. Sharpest Numeric Static Caps on `dynOuterDFCompiled` (All 7 Fields) -/

/-- **1. `challSimDF` sharpest static cap** (`51,928,108` bits, `118,903` instrs ≪ `XS`: `100M / 140k`). -/
theorem dynOuterDFCompiled_challSimDF_sharp {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 51928108 118903
      (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).challSimDF := by
  have hbits := hWidth_bits_le_200 hWin hℓ hW
  have hRaw : ∀ qep', qep' ≤ q + 5 →
      Red1StaticCap 51928108 118903
        (compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
          (pos_of_ramWordWindow hWin) n q
          (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
            (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (dynFig8SingleRed
            (challSimDF'PaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
              (idsOf defaultIdKey defaultIdKey) lam qep' q))) := by
    intro qep' hqep'
    dsimp only [challSimDF'PaperAtomicProg]
    have hM := dynFig8SingleRed_compileSmDFAtomic_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ
      (idsOf defaultIdKey defaultIdKey)
      (CryptoGames.SM.challSimDF'PaperProg q (2 + 1) qep')
    exact compileDynOuterDFRed_tight (Lcap := 101800) (WopCap := 215000) (litCap := 108000)
      (capB := 51928108) (capL := 118903) hWin hℓ hW hPt C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) _ dfChalTagLen (fun g => by cases g <;> decide) _
      (redOps_dynFig8SingleRed_smallHmac
        (redOps_compileSmDFAtomic_smallHmac (idsOf defaultIdKey defaultIdKey) _))
      (dfQC_caps_tight (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)
      (dfSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n))
      ((hM.1.trans (Nat.add_le_add_right
        (challSimDF'PaperProg_tight q qep' (hbits q (by omega)) (hbits qep' hqep')).1 4800)).trans
        (by norm_num))
      ((hM.2.1.trans (Nat.add_le_add_right
        (challSimDF'PaperProg_tight q qep' (hbits q (by omega)) (hbits qep' hqep')).2.1 15000)).trans
        (by norm_num))
      ((hM.2.2.trans (Nat.mul_le_mul_left 3
        (challSimDF'PaperProg_tight q qep' (hbits q (by omega)) (hbits qep' hqep')).2.2)).trans
        (by norm_num))
      (by norm_num) (by norm_num) (by norm_num)
  dsimp only [dynOuterDFCompiled, dynChallSimDF]
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hqep : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam hqep, v1SessionRedsHaltedRaw_eq]
    exact hRaw (qep + 1) (by omega)
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam (Nat.lt_of_not_ge hqep), v1SessionRedsHaltedRaw_eq]
    exact hRaw ((q + 4) + 1) (by omega)

/-- **2. `B_cka tL t` sharpest static cap** (`736,287,684` bits, `1,210,881` instrs ≪ `M1`: `900M / 1,560k`). -/
theorem dynOuterDFCompiled_B_cka_sharp {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 736287684 1210881
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka tL t) := by
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hB : GRedBounded
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_cka tL t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q)
      (ratchetCostBudget q (qep + 1)) := by
    rcases htL with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h2, by omega⟩)).1
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h3, by omega⟩)).1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := CkaG Pt)
    (I := ckaTargetIface ℓ Pt) le_rfl hWin hW hB
  have hRaw : ∀ qep', SingleCWSpec (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (dynFig8SingleRed (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
        (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)) 518100000 := by
    intro qep'
    have hOf : ∀ prog, (∀ _ : Unit, _ ≤ 515000000) →
        SingleCWSpec (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
          (dynFig8SingleRed (Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt
            C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
            ((q + 1) * (maxForwardJumps + 1)) prog)) 518100000 := fun prog hP =>
      ⟨redOps_dynFig8SingleRed_smallHmac
        (redOps_compileCkaDFAtomic_smallHmac (idsOf defaultIdKey defaultIdKey) _ _),
       (dynFig8SingleRed_compileCkaDFAtomic_cw_le (K := K) (decT := decT) hℓ
        (idsOf defaultIdKey defaultIdKey) _ _).trans
        ((Nat.add_le_add_right (hP ()) 3100000).trans (by norm_num))⟩
    dsimp only [redCKAAuthDFCasePaperAtomicProg]
    by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
    · rw [ite_true_eq h1]
      exact hOf _ fun _ => (redCKAAuthDFShiftedPaperGenProg_cw_le
        (q + 1) ((q + 1) * (maxForwardJumps + 1)) 0 qep' maxForwardJumps (t - 1) 0 t).trans (by norm_num)
    · rw [ite_false_eq h1]
      by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
      · rw [ite_true_eq h2]
        exact hOf _ fun _ => (redCKAAuthDFShiftedPaperGenProg_cw_le
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps (t - 2) t t).trans (by norm_num)
      · rw [ite_false_eq h2]
        exact hOf _ fun _ => (redCKAAuthDFPaperProg_cw_le
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL t).trans (by norm_num)
  have hMain := clampedSingleCW (qep := qep) (q := q) (M := 518100000) hℓ C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt)
    (R_clamped := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
      encT decT lam qep q).B_cka tL t)
    (rawOf := fun qep' => redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
      (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)
    (t < (q + 4 + 1) + 2)
    (fun hqep => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_le ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_eq]; rfl)
    (fun hqep hlt => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed]; simp only [hlt, ↓reduceIte]; rfl)
    (fun hqep hlt => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed]; simp only [hlt, ↓reduceIte])
    hRaw (by norm_num)
  exact compileDynOuterDFRed_cw_tight (M := 518100000) (litCap := 210763776)
    (capB := 736287684) (capL := 1210881) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) _ (fun _ => 1100) (fun _ => by decide) _
    hMain.1
    (ckaOpCapQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam)
    (ckaSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ))
    hMain.2 hLit (by norm_num) (by norm_num) (by norm_num)

/-- **3. `B_prng tL t` sharpest static cap** (`676,287,684` bits, `1,072,632` instrs ≪ `M1`: `900M / 1,560k`). -/
theorem dynOuterDFCompiled_B_prng_sharp {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 676287684 1072632
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng tL t) := by
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hB : GRedBounded
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_prng tL t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q)
      (ratchetCostBudget q (qep + 1)) := by
    rcases htL with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h2, by omega⟩)).2.1
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h3, by omega⟩)).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := PrngG Pt)
    (I := prngTargetIface ℓ Pt) le_rfl hWin hW hB
  have hRaw : ∀ qep', SingleCWSpec (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (dynFig8SingleRed (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
        (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)) 458100000 := by
    intro qep'
    have hOf : ∀ prog, (∀ _ : Unit, _ ≤ 455000000) →
        SingleCWSpec (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
          (dynFig8SingleRed (Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt
            C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
            ((q + 1) * (maxForwardJumps + 1)) prog)) 458100000 := fun prog hP =>
      ⟨redOps_dynFig8SingleRed_smallHmac
        (redOps_compilePrngDFAtomic_smallHmac (idsOf defaultIdKey defaultIdKey) _ _),
       (dynFig8SingleRed_compilePrngDFAtomic_cw_le (K := K) (decT := decT) hℓ
        (idsOf defaultIdKey defaultIdKey) _ _).trans
        ((Nat.add_le_add_right (hP ()) 3100000).trans (by norm_num))⟩
    dsimp only [redPRNGAuthDFCasePaperAtomicProg]
    by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
    · rw [ite_true_eq h1]
      exact hOf _ fun _ => (redPRNGAuthDFShiftedPaperGenProg_cw_le
        (q + 1) ((q + 1) * (maxForwardJumps + 1)) 0 qep' maxForwardJumps (t - 1) t false).trans (by norm_num)
    · rw [ite_false_eq h1]
      by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
      · rw [ite_true_eq h2]
        exact hOf _ fun _ => (redPRNGAuthDFShiftedPaperGenProg_cw_le
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps (t - 2) t true).trans (by norm_num)
      · rw [ite_false_eq h2]
        exact hOf _ fun _ => (redPRNGAuthDFPaperProg_cw_le
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL t).trans (by norm_num)
  have hMain := clampedSingleCW (qep := qep) (q := q) (M := 458100000) hℓ C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt)
    (R_clamped := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
      encT decT lam qep q).B_prng tL t)
    (rawOf := fun qep' => redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
      (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)
    (t < (q + 4 + 1) + 2)
    (fun hqep => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_le ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_eq]; rfl)
    (fun hqep hlt => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed]; simp only [hlt, ↓reduceIte]; rfl)
    (fun hqep hlt => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampDFRed]; simp only [hlt, ↓reduceIte])
    hRaw (by norm_num)
  exact compileDynOuterDFRed_cw_tight (M := 458100000) (litCap := 210763776)
    (capB := 676287684) (capL := 1072632) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt) (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fun _ => 1100) (fun _ => by decide) _
    hMain.1
    (prngQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam)
    (prngSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ))
    hMain.2 hLit (by norm_num) (by norm_num) (by norm_num)

/-- **4. `B_fs stage la j tL t` sharpest static cap** (`1,114,672,084` bits, `2,071,203` instrs ≪ `M2`: `1,400M / 2,600k`). -/
theorem dynOuterDFCompiled_B_fs_sharp {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 1114672084 2071203
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs
        stage la j tL t) := by
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hB : GRedBounded
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_fs stage la j tL t) (fun _ => 1) (fun _ => 0) q (2 * q)
      (ratchetCostBudget q (qep + 1)) := by
    rcases htL with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h2, by omega⟩)).2.2 j hj stage la
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t (Finset.mem_Ico.mpr ⟨h3, by omega⟩)).2.2 j hj stage la
  rw [← dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL
    t] at hB
  have hLit := elimDynRed_fig8_litW_le_211M (K := K) (decT := decT) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) le_rfl hWin hW defaultIdKey defaultIdKey hB
  have hRaw : ∀ qepR, FsMultiSpec C K Dh encPt encT decT lam
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam stage la j
          (min (2 * q) (q + 2)) q qepR tL t)) 2054100 5005000 := by
    intro qepR
    have hDum := dummyStage2FsMultiSpec (ℓ := ℓ) (Lcap := 2054100) (WopCap := 5005000) C K Dh
      encPt encT decT lam (by norm_num)
    dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
    by_cases h1 : 2 ≤ t ∧ tL = some (t - 2)
    · rw [ite_true_eq h1]
      by_cases hc1 : t ≤ qepR + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
      · rw [ite_true_eq hc1]
        have hS := elimDynRed_compileFsMultiDFAtomicExt_sharp_le (ℓ := ℓ) (Pt := Pt) (C := C)
          (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ
          stage la j qepR (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1)) _
          (redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp (q + 1)
            ((q + 1) * (maxForwardJumps + 1)) 0 qepR maxForwardJumps (t - 1) t false la)
        exact ⟨hS.1.trans (by norm_num), hS.2.1.trans (by norm_num), hS.2.2⟩
      · rw [ite_false_eq hc1]; exact hDum
    · rw [ite_false_eq h1]
      by_cases h2 : 3 ≤ t ∧ tL = some (t - 3)
      · rw [ite_true_eq h2]
        by_cases hc2 : t ≤ qepR + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2
        · rw [ite_true_eq hc2]
          have hS := elimDynRed_compileFsMultiDFAtomicExt_sharp_le (ℓ := ℓ) (Pt := Pt) (C := C)
            (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ
            stage la j qepR (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1)) _
            (redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp (q + 1)
              ((q + 1) * (maxForwardJumps + 1)) 1 qepR maxForwardJumps (t - 2) t true la)
          exact ⟨hS.1.trans (by norm_num), hS.2.1.trans (by norm_num), hS.2.2⟩
        · rw [ite_false_eq hc2]; exact hDum
      · rw [ite_false_eq h2]
        by_cases hc3 : t ≤ qepR + 3 ∧ (∀ x, tL = some x → x ≤ qepR + 3) ∧
            min (2 * q) (q + 2) ≤ 2 * q + 2
        · rw [ite_true_eq hc3]
          have hS := elimDynRed_compileFsMultiDFAtomicExt_sharp_le (ℓ := ℓ) (Pt := Pt) (C := C)
            (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ
            stage la j qepR (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1)) _
            (redFSAuthDFPaperMultiProg_multiFsSharp (q + 1)
              ((q + 1) * (maxForwardJumps + 1)) 1 qepR maxForwardJumps la tL t)
          exact ⟨hS.1.trans (by norm_num), hS.2.1.trans (by norm_num), hS.2.2⟩
        · rw [ite_false_eq hc3]; exact hDum
  have hMain : FsMultiSpec C K Dh encPt encT decT lam
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) 2054100 5005000 := by
    dsimp only [dynBFs, dynBFsExt]
    by_cases hqep : qep ≤ q + 4
    · rw [ite_true_eq hqep]; exact hRaw (qep + 1)
    · rw [ite_false_eq hqep]
      by_cases hlt : t < (q + 4 + 1) + 2
      · rw [ite_true_eq hlt]; exact hRaw (q + 4 + 1)
      · rw [ite_false_eq hlt]
        exact dummyFsMultiSpec (ℓ := ℓ) C K Dh encPt encT decT lam (by norm_num)
  exact compileDynOuterDFRed_tight (Lcap := 2054100) (WopCap := 5005000) (litCap := 210763776)
    (capB := 1114672084) (capL := 2071203) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt)
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fun _ => 1100) (fun _ => by decide) _
    hMain.2.2
    (fsQC_caps_tight (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (fsSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin)
      (sessOpAnsCap ℓ) (fsAnsCap ℓ q n))
    hMain.1 hMain.2.1 hLit (by norm_num) (by norm_num) (by norm_num)

/-- **5. `B_cka_u tL par` sharpest static cap** (`581,287,684` bits, `853,738` instrs ≪ `M1`: `900M / 1,560k`). -/
theorem dynOuterDFCompiled_B_cka_u_sharp {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (par : Bool) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 581287684 853738
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_cka_u
        tL par) := by
  have hB := ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := CkaG Pt)
    (I := ckaTargetIface ℓ Pt) le_rfl hWin hW hB
  have hRaw : ∀ qep', SingleCWSpec (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (dynFig8SingleRed (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
        (idsOf defaultIdKey defaultIdKey) lam qep' q tL par)) 363100000 := fun qep' => by
    dsimp only [redCKAAuthDFPaperBucketAtomicProg]
    exact ⟨redOps_dynFig8SingleRed_smallHmac
        (redOps_compileCkaDFAtomic_smallHmac (idsOf defaultIdKey defaultIdKey) _ _),
      (dynFig8SingleRed_compileCkaDFAtomic_cw_le (K := K) (decT := decT) hℓ
        (idsOf defaultIdKey defaultIdKey) _ _).trans
        ((Nat.add_le_add_right (redCKAAuthDFPaperBucketProgGen_cw_le
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (3 + 1) qep' maxForwardJumps tL par)
          3100000).trans (by norm_num))⟩
  have hMain := clampedSingleCW (qep := qep) (q := q) (M := 363100000) hℓ C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt)
    (R_clamped := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
      encT decT lam qep q).B_cka_u tL par)
    (rawOf := fun qep' => redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
      (idsOf defaultIdKey defaultIdKey) lam qep' q tL par)
    (tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1))
    (fun hqep => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_le ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_eq]; rfl)
    (fun hqep hcl => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions]; simp only [hcl, ↓reduceIte]; rfl)
    (fun hqep hcl => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions]; simp only [hcl, ↓reduceIte])
    hRaw (by norm_num)
  exact compileDynOuterDFRed_cw_tight (M := 363100000) (litCap := 210763776)
    (capB := 581287684) (capL := 853738) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) _ (fun _ => 1100) (fun _ => by decide) _
    hMain.1
    (ckaOpCapQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam)
    (ckaSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ))
    hMain.2 hLit (by norm_num) (by norm_num) (by norm_num)

/-- **6. `B_prng_u tL par t` sharpest static cap** (`691,287,684` bits, `1,107,195` instrs ≪ `M1`: `900M / 1,560k`). -/
theorem dynOuterDFCompiled_B_prng_u_sharp {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 691287684 1107195
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_prng_u
        tL par t) := by
  have hB := (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := PrngG Pt)
    (I := prngTargetIface ℓ Pt) le_rfl hWin hW hB
  have hRaw : ∀ qep', SingleCWSpec (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (dynFig8SingleRed (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
        (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t)) 473100000 := by
    intro qep'
    have hOf : ∀ B0 prog, (∀ _ : Unit, _ ≤ 470000000) →
        SingleCWSpec (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
          (dynFig8SingleRed (Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt
            C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 prog)) 473100000 := fun B0 prog hP =>
      ⟨redOps_dynFig8SingleRed_smallHmac
        (redOps_compilePrngDFAtomic_smallHmac (idsOf defaultIdKey defaultIdKey) _ _),
       (dynFig8SingleRed_compilePrngDFAtomic_cw_le (K := K) (decT := decT) hℓ
        (idsOf defaultIdKey defaultIdKey) _ _).trans
        ((Nat.add_le_add_right (hP ()) 3100000).trans (by norm_num))⟩
    dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg, dummyPrngStage2AtomicProg]
    by_cases h1 : CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t = true
    · rw [ite_true_eq h1]
      exact hOf _ _ fun _ => (redPRNGAuthDFPaperBucketSplitProgGen_cw_le
        (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (3 + 1) qep' maxForwardJumps tL par false t).trans (by norm_num)
    · rw [ite_false_eq h1]
      by_cases h2 : (decide (healEpoch tL < t) &&
          CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1)) = true
      · rw [ite_true_eq h2]
        exact hOf _ _ fun _ => (redPRNGAuthDFPaperBucketSplitProgGen_cw_le
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (3 + 1) qep' maxForwardJumps tL par true (t - 1)).trans (by norm_num)
      · rw [ite_false_eq h2]
        exact hOf _ _ fun _ => (dummyPrngDFShallowProg_cw_le (ℓ := ℓ) (Pt := Pt) Dh encPt C
          encT (idsOf defaultIdKey defaultIdKey) lam).trans (by norm_num)
  have hMain := clampedSingleCW (qep := qep) (q := q) (M := 473100000) hℓ C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt)
    (R_clamped := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
      encT decT lam qep q).B_prng_u tL par t)
    (rawOf := fun qep' => redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
      (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t)
    (tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧
      t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2))
    (fun hqep => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_le ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_eq]; rfl)
    (fun hqep hcl => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions]; rw [ite_true_eq hcl]; rfl)
    (fun hqep hcl => by
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_gt ℓ _ C K
        defaultIdKey defaultIdKey Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
        v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions]; rw [ite_false_eq hcl])
    hRaw (by norm_num)
  exact compileDynOuterDFRed_cw_tight (M := 473100000) (litCap := 210763776)
    (capB := 691287684) (capL := 1107195) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt) (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fun _ => 1100) (fun _ => by decide) _
    hMain.1
    (prngQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam)
    (prngSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ))
    hMain.2 hLit (by norm_num) (by norm_num) (by norm_num)

/-- **7. `B_fs_u stage la j tL par t` sharpest static cap** (`1,620,785,604` bits, `3,230,583` instrs ≪ `L`: `1,700M / 3,250k`). -/
theorem dynOuterDFCompiled_B_fs_u_sharp {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (hj : j < q)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w) :
    Red1StaticCap 1620785604 3230583
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl).B_fs_u
        stage la j tL par t) := by
  have hB := (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la
  rw [← dynBFsUExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL
    par t] at hB
  have hLit := elimDynRed_fig8_litW_le_211M (K := K) (decT := decT) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) le_rfl hWin hW defaultIdKey defaultIdKey hB
  have hRaw : ∀ qepR, FsMultiSpec C K Dh encPt encT decT lam
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam qepR q stage la j tL par t))
      3213480 7947600 := by
    intro qepR
    have hDum := dummyStage2FsMultiSpec (ℓ := ℓ) (Lcap := 3213480) (WopCap := 7947600) C K Dh
      encPt encT decT lam (by norm_num)
    dsimp only [bFsURawExt]
    by_cases hc1 : healEpoch tL ≤ t ∧ t ≤ min qepR (q + 11) + 3 ∧ j < q
    · rw [ite_true_eq hc1]
      by_cases hc2 : (∀ x, tL = some x → x ≤ min qepR (q + 11) + 3) ∧
          min (2 * q) (q + 2) ≤ 2 * q + 2
      · rw [ite_true_eq hc2]
        have hS := elimDynRed_compileFsMultiDFAtomicExt_sharp_le (ℓ := ℓ) (Pt := Pt) (C := C)
          (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ
          stage la (q * (t - healEpoch tL) + j) (min qepR (q + 11)) (min (2 * q) (q + 2))
          ((q + 1) * (maxForwardJumps + 1)) _
          (redFSAuthDFPaperMultiBucketCoin_multiFsSharp (q + 1)
            ((q + 1) * (maxForwardJumps + 1)) 1 4 (min qepR (q + 11)) maxForwardJumps la tL par)
        exact ⟨hS.1.trans (by norm_num), hS.2.1.trans (by norm_num), hS.2.2⟩
      · rw [ite_false_eq hc2]; exact hDum
    · rw [ite_false_eq hc1]; exact hDum
  have hMain : FsMultiSpec C K Dh encPt encT decT lam
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) 3213480 7947600 := by
    dsimp only [dynBFsU, dynBFsUExt]
    by_cases hqep : qep ≤ q + 4
    · rw [ite_true_eq hqep]; exact hRaw (qep + 1)
    · rw [ite_false_eq hqep]
      by_cases hcl : tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧
          t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2)
      · rw [ite_true_eq hcl]; exact hRaw (q + 4 + 1)
      · rw [ite_false_eq hcl]
        exact dummyFsMultiSpec (ℓ := ℓ) C K Dh encPt encT decT lam (by norm_num)
  exact compileDynOuterDFRed_tight (Lcap := 3213480) (WopCap := 7947600) (litCap := 210763776)
    (capB := 1620785604) (capL := 3230583) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt)
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fun _ => 1100) (fun _ => by decide) _
    hMain.2.2
    (fsQC_caps_tight (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (fsSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin)
      (sessOpAnsCap ℓ) (fsAnsCap ℓ q n))
    hMain.1 hMain.2.1 hLit (by norm_num) (by norm_num) (by norm_num)

/-! ## §3. Exported `SessChainBudget.tight36` Theorems for `dynSessionRAMRedsTight` -/

/-- **1. `XS` tight static cap** (`100M` bits, `140k` instrs) for `challSimDF`. -/
theorem dynSessionRAMRedsTight_challSimDF_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).challSimDF :=
  (dynOuterDFCompiled_challSimDF_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0).mono
    (by decide) (by decide)

/-- **2. `M1` tight static cap** (`900M` bits, `1,560k` instrs) for `B_cka tL t`. -/
theorem dynSessionRAMRedsTight_B_cka_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_cka tL t) :=
  (dynOuterDFCompiled_B_cka_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 tL t ht htL).mono
    (by decide) (by decide)

/-- **3. `M1` tight static cap** (`900M` bits, `1,560k` instrs) for `B_prng tL t`. -/
theorem dynSessionRAMRedsTight_B_prng_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_prng tL t) :=
  (dynOuterDFCompiled_B_prng_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 tL t ht htL).mono
    (by decide) (by decide)

/-- **4. `M2` tight static cap** (`1,400M` bits, `2,600k` instrs) for `B_fs stage la j tL t`. -/
theorem dynSessionRAMRedsTight_B_fs_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) (hj : j < q) (ht : t < qep + 3)
    (htL : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    Red1StaticCap SessChainBudget.tight36.tierM2_B SessChainBudget.tight36.tierM2_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_fs stage la j tL t) :=
  (dynOuterDFCompiled_B_fs_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    stage la j hj tL t ht htL).mono (by decide) (by decide)

/-- **5. `M1` tight static cap** (`900M` bits, `1,560k` instrs) for `B_cka_u tL par`. -/
theorem dynSessionRAMRedsTight_B_cka_u_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (tL : Option ℕ) (par : Bool) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2)) :
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_cka_u tL par) :=
  (dynOuterDFCompiled_B_cka_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 tL par htL).mono
    (by decide) (by decide)

/-- **6. `M1` tight static cap** (`900M` bits, `1,560k` instrs) for `B_prng_u tL par t`. -/
theorem dynSessionRAMRedsTight_B_prng_u_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) :
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_prng_u tL par t) :=
  (dynOuterDFCompiled_B_prng_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    tL par t htL ht).mono (by decide) (by decide)

/-- **7. `L` tight static cap** (`1,700M` bits, `3,250k` instrs) for `B_fs_u stage la j tL par t`. -/
theorem dynSessionRAMRedsTight_B_fs_u_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (hj : j < q) :
    Red1StaticCap SessChainBudget.tight36.tierL_B SessChainBudget.tight36.tierL_L
      ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).B_fs_u stage la j tL par t) :=
  (dynOuterDFCompiled_B_fs_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    stage la j tL par t htL ht hj).mono (by decide) (by decide)

/-- **Combined 7-field `OuterDF` static-cap bundle matching `SessRedsStaticCapsAt
SessChainBudget.tight36` (`TightAdviceBudget.lean:313-330`) verbatim.** -/
theorem dynOuterDFReds_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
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
      j < q → Red1StaticCap B.tierL_B B.tierL_L (D.B_fs_u stage la j tL par t)) :=
  ⟨dynSessionRAMRedsTight_challSimDF_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8,
   fun tL t ht htL =>
     dynSessionRAMRedsTight_B_cka_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
       hop2PrgParams hop2PrfParams xSFig8 tL t ht htL,
   fun tL t ht htL =>
     dynSessionRAMRedsTight_B_prng_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
       hop2PrgParams hop2PrfParams xSFig8 tL t ht htL,
   fun stage la j tL t hj ht htL =>
     dynSessionRAMRedsTight_B_fs_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
       hop2PrgParams hop2PrfParams xSFig8 stage la j tL t hj ht htL,
   fun tL par htL =>
     dynSessionRAMRedsTight_B_cka_u_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
       hop2PrgParams hop2PrfParams xSFig8 tL par htL,
   fun tL par t htL ht =>
     dynSessionRAMRedsTight_B_prng_u_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
       hop2PrgParams hop2PrfParams xSFig8 tL par t htL ht,
   fun stage la j tL par t htL ht hj =>
     dynSessionRAMRedsTight_B_fs_u_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
       hop2PrgParams hop2PrfParams xSFig8 stage la j tL par t htL ht hj⟩

end Computational.Proofs.WordRAM.Session.TightAdviceOuterDF
