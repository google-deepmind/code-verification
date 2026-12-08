/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.FsSpkIoFacts
import Computational.Proofs.Tactics.RdslBoundTactic
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.FSAEAD.PubCosted
import Computational.Proofs.ReductionDsl.FsAtomicMacrosCost
import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core
import Computational.Proofs.SessionCostedBase
import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.CostedTables
import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound
import Init.Data.List.Control
import Init.Data.Range.Basic
import Init.Data.String.Defs
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.String
import Init.Data.String.Slice
import Init.Data.String.TakeDrop
import Lean
import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM
import LibsignalBinary.Specifications.LibsignalE2E.PqxdhInputs
import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import VCVio.EvalDist.EvalDistEq
import VCVio.EvalDist.Monad.Bool
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.AnswerMeasure
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.Prelude.Core
import VCVio.ProgramLogic.Unary.HoareTriple

/-! # Two-stage reduction bounds for `FsAtomicBounds` -/

public section

set_option autoImplicit false

open ReductionDsl (Sig Ty Var Env Expr Comp Samplers Ops Iface GameCodec CostedReduction
  TwoStageCostedReduction UniformSamplerTag OpsSizeHonest SampSizeHonest bits reductionSizeBudget
  unifSamplers unifSamplers0 atomicSig AtomicBaseUnif atomicBaseSamplers atomicFsOps
  atomicFsOps_sizeHonest atomicBaseSamplers_sizeHonest B U8 U32 U64 BV128 BV256 PK IdKey PlainT PtT
  wireSignalHdrT lpubT wireSaltCtT lctT fig8HdrT fig8PubAdT slotAdT fsSendStT fsRecvStT
  fsRrT derivedMsgKeysT OTCCATag FSAEADTag coinOnlyBaseIface saltPrfTargetIface
  wireOtccaTargetIface slotOtccaTargetIface fsaeadPubTargetIface fsaeadPubCodec fsaeadRatchetCodec)
open ReductionDsl (atomicSig_ioCapSound atomicFsOps_noTbl fsPub_ioHonest fsPrg_ioHonest
  fsMulti_ioHonest)

namespace Computational.Proofs.ReductionDsl.FsAtomicBounds

open OracleSpec OracleComp
open CryptoGames (Party AEADScheme MACScheme WireAEAD)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.Ratchet.LibsignalInst (Salt32 LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lPubOf lChainPRG lAeadR lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalHeader
  SignalMessageProtoCodec maxForwardJumps)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt fsSlotCount ratchetCostBudget
  ratchetFsAdapterBudget fsRatchetCostBudget GRedBounded GTwoStageBounded
  FsCostedReds fsCostedBounds gredBounded_of_bounds)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy gTwoStageBounded_of_bounds
  dummyTwoStageRed dummyTwoStageRed_totalCost dummyTwoStageRed_size dummyTwoStageRed_totalQueries
  guardTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle exprCostBound compCostBound
  castHandle compilePureRed compilePureRed_totalCost_le compilePureRed_size_le
  compilePureRed_size_le_nodes compilePureRed_totalQueries_le
  compilePureTwoStageRed compilePureTwoStageRed_totalCost_le_UB compilePureTwoStageRed_size_le
  compilePureTwoStageRed_size_le_nodes compilePureTwoStageRed_totalQueries_le)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec
  opPure opPtEncPk opSym pkLitExpr idKeyLitExpr optBytesEqExpr optPtEqExpr eqLpubExpr
  lPubOfExpr lPubOfExpr_cost chainGenExpr chainGenExpr_cost lIdsExpr lIdsExpr_cost
  lHeaderExpr lHeaderExpr_cost eqWireSignalHdrExpr eqWireSignalHdrExpr_cost
  fitPlainExpr fitPlainExpr_cost eqPlainExpr eqPlainExpr_cost eqSaltExpr eqSaltExpr_cost
  saltOfSlotAdExpr saltOfSlotAdExpr_cost eqFig8PubAdExpr eqFig8PubAdExpr_cost
  eqSlotAdExpr eqSlotAdExpr_cost eqWireSaltCtExpr eqWireSaltCtExpr_cost exprWkTop1
  aeadKEncExpr aeadKEncExpr_cost aeadKDecExpr aeadKDecExpr_cost aeadREncExpr aeadREncExpr_cost
  aeadRDecExpr aeadRDecExpr_cost signalEncodeSerOnlyExpr
  sampleU64Comp sampleMsgKeyComp sampleMsgKeyComp_cost
  sampleIdealComp sampleIdealComp_cost)
open Computational.Proofs.ReductionDsl.FsAtomicBundles

local macro "unfold_vars" : tactic =>
  `(tactic| try dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7])

private lemma sum_elim_zero {α β : Type} (x : α ⊕ β) :
    Sum.elim (fun _ : α => (0 : ℕ)) (fun _ : β => 0) x = 0 := by cases x <;> rfl

section HybProgBounds

open CryptoGames.FSAEAD.Thm5.Costed

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

abbrev lAE := lAeadR C clampedProtoSignalCodec ℓ encT idOf
abbrev lG := lChainPRG C.F
abbrev HSig' (Pt : Type) (ℓ : ℕ) :=
  CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt
abbrev HSamp' (Pt : Type) (ℓ : ℕ) :=
  unifSamplers (S := HSig' Pt ℓ) CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)
abbrev HybOps' :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := HSig' Pt ℓ)
      (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ss))
      (Ty.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
      (fun pw => PRGScheme.gen (lG C (Prod.fst pw)) (Prod.snd pw)) 1)
    (CryptoGames.OTCCA.Costed.otccaOps (S := HSig' Pt ℓ)
      (CryptoGames.FSAEAD.Costed.bt .rs)
      (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ad)
      (CryptoGames.FSAEAD.Costed.bt .msg)
      (CryptoGames.FSAEAD.Costed.bt .ct)
      (lAE C ℓ encT idOf) 1 Ty.unit (fun _ => ()))
abbrev PrgRedZeroIface' :=
  Iface.withSamp
    (Iface.withSamp (CryptoGames.PRG.Costed.prgIface (HSig' Pt ℓ))
      (CryptoGames.OTCCA.Costed.idealSamplers (S := HSig' Pt ℓ)
        (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (HSamp' Pt ℓ)
abbrev MultiRedIface' :=
  Iface.withSamp
    (CryptoGames.OTCCA.Costed.otccaIface (S := HSig' Pt ℓ)
      (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .msg)
      (CryptoGames.FSAEAD.Costed.bt .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    (HSamp' Pt ℓ)

lemma genUpToC_ub_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (_hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 260)
    (_hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260)
    {jPos qR : ℕ} (hj : jPos ≤ qR + 25002)
    (i : Expr _ Γ .nat) (s : Expr _ Γ stTy) :
    compCostBoundUB hybOpCU sC qC
      (genUpToC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos i s) ≤
      exprCostBoundUB hybOpCU i + exprCostBoundUB hybOpCU s + 45500000 + 5 * qR := by
  have hbJ := bits_le_qR_add_15 hj
  change compCostBoundUB hybOpCU sC qC
    (genUpToC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 25000 jPos i s) ≤ _
  rdsl_ub!

lemma chainFromC_ub_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (fuel : ℕ) (c : Expr _ Γ .nat) (w : Expr _ Γ _) (m : Expr _ Γ .nat) :
    compCostBoundUB hybOpCU sC qC
      (chainFromC (I := I₀.withSamp (HSamp' Pt ℓ))
        (lAE C ℓ encT idOf) (lG C) 1 1 fuel c w m) ≤
      exprCostBoundUB hybOpCU c + exprCostBoundUB hybOpCU w + exprCostBoundUB hybOpCU m +
        20 + 100 * fuel := by
  rdsl_ub!

lemma senderKeyBody_ub_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260) (qR : ℕ) :
    compCostBoundUB hybOpCU sC qC
      (senderKeyBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 qR (Γ := Γ)) ≤
      2000 + 150 * qR := by
  rdsl_ub!

private lemma decIdxBody_ub_le {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ} {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    {mSlot qR : ℕ} (hm : mSlot ≤ qR + 25002)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000) :
    compCostBoundUB hybOpCU sC qC
      (decIdxBody (I := I₀.withSamp (HSamp' Pt ℓ)) (lAE C ℓ encT idOf) (lG C) 1 1 mSlot specialDec (Γ := Γ)) ≤
      1000000 + 10 * qR := by
  have hbM := bits_le_qR_add_15 hm
  cases specialDec with
  | none => dsimp only [decIdxBody]; rdsl_ub!
  | some sD => dsimp only [decIdxBody]; rdsl_ub! using [hDec]

private lemma encIdxBody_ub_le {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ} {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    {mSlot qR : ℕ} (hm : mSlot ≤ qR + 25002)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _), compCostBoundUB hybOpCU sC qC (sampleIdeal ia) ≤ exprCostBoundUB hybOpCU ia + 2500000)
    (hEnc : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 2600000) :
    compCostBoundUB hybOpCU sC qC
      (encIdxBody (I := I₀.withSamp (HSamp' Pt ℓ)) (lAE C ℓ encT idOf) (lG C) 1 1 mSlot sampleIdeal specialEnc (Γ := Γ)) ≤
      8500000 + 10 * qR := by
  have hbM := bits_le_qR_add_15 hm
  cases specialEnc with
  | none => dsimp only [encIdxBody]; rdsl_ub! using [hId]
  | some sE => dsimp only [encIdxBody]; rdsl_ub! using [hId, hEnc]

private lemma receiveBody_ub_le {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ} {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 260)
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260)
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000) :
    compCostBoundUB hybOpCU sC qC
      (receiveBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot la specialDec (Γ := Γ)) ≤
      52000000 + 100 * qR := by
  have hbS : bits 25000 ≤ qR + 15 := bits_le_qR_add_15 (by omega)
  have hgu := fun {Δ} i s => genUpToC_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf hsMK hsCK hj (Γ := Δ) i s
  have hdec := fun {Δ} => decIdxBody_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf hm specialDec hDec (Γ := Δ)
  have hmfj : maxForwardJumps = 25000 := rfl
  rdsl_ub_step! keeping [genUpToC, decIdxBody] using [hgu, hdec]
  simp only [hmfj]; omega

lemma hybHandlePreC_cost_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 260)
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260)
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _),
      compCostBoundUB hybOpCU sC qC (sampleIdeal ia) ≤ exprCostBoundUB hybOpCU ia + 2500000)
    (hEnc : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _),
          compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 2600000)
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _),
          compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000) :
    compCostBound hybOpCU sC qC
      (hybHandlePreC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la
        sampleIdeal specialEnc specialDec) ≤
      60000000 + 2000 * qR := by
  have hgu := fun {Δ} i s => genUpToC_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf hsMK hsCK hj (Γ := Δ) i s
  have henc := fun {Δ} => encIdxBody_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf hm sampleIdeal specialEnc hId hEnc (Γ := Δ)
  have hrcv := fun {Δ} => receiveBody_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf hsMK hsCK hj hm la specialDec hDec (Γ := Δ)
  have hsk := fun {Δ} => senderKeyBody_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf hsCK qR (Γ := Δ)
  have htr : ∀ {Δ}, compCostBound hybOpCU sC qC
      (transmitBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 54500000 + 100 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [genUpToC, encIdxBody] using [hgu, henc])
  have hch : ∀ {Δ}, compCostBound hybOpCU sC qC
      (challengeBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 54500000 + 100 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [genUpToC, encIdxBody] using [hgu, henc])
  have hcs : ∀ {Δ}, compCostBound hybOpCU sC qC
      (corruptSenderBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 qR la (Γ := Δ)) ≤ 5000 + 200 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [senderKeyBody] using [hsk])
  have hdl : ∀ {Δ}, compCostBound hybOpCU sC qC
      (deliverBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la specialDec (Γ := Δ)) ≤ 56000000 + 1000 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [receiveBody] using [hrcv])
  have hij : ∀ {Δ}, compCostBound hybOpCU sC qC
      (injectBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la specialDec (Γ := Δ)) ≤ 56000000 + 1000 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [receiveBody] using [hrcv])
  rdsl_ub! keeping [transmitBody, challengeBody, corruptSenderBody, deliverBody, injectBody]
    using [htr, hch, hcs, hdl, hij]

lemma hybResumeC_cost_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260)
    (qR : ℕ) (la : Bool) :
    compCostBound hybOpCU sC qC
      (hybResumeC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR la) ≤
      20000 + 12000000 * qR := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hcc := fun {Δ} f c w m => chainFromC_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf f (Γ := Δ) c w m
  have hsk := fun {Δ} => senderKeyBody_ub_le (I₀ := I₀) (sC := sC) (qC := qC) C ℓ encT idOf hsCK qR (Γ := Δ)
  refine (compCostBound_le_UB _ _ _ _).trans ?_
  rdsl_ub_step! keeping [chainFromC, senderKeyBody] using [hcc, hsk]
  simp only [hmfj]; omega

private lemma genUpToC_size_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {jPos qR : ℕ} (hj : jPos ≤ qR + 25002)
    (i : Expr _ Γ .nat) (s : Expr _ Γ stTy) :
    (genUpToC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos i s).size ≤
      i.size + s.size + 800 + 2 * bits qR := by
  have hbJ := bits_le_bits_add_16 hj
  have hb25000 := bits_25000_le
  have hb25001 := bits_25001_le
  rdsl_ub_step!
  simp only [sum_elim_zero]; omega

private lemma chainFromC_size_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    (fuel : ℕ) (c : Expr _ Γ .nat) (w : Expr _ Γ _) (m : Expr _ Γ .nat) :
    (chainFromC (I := I₀.withSamp (HSamp' Pt ℓ))
      (lAE C ℓ encT idOf) (lG C) 1 1 fuel c w m).size ≤
      c.size + w.size + m.size + 120 + bits fuel := by
  rdsl_ub_step!; simp only [sum_elim_zero]; omega

private lemma senderKeyBody_size_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ} (qR : ℕ) :
    (senderKeyBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 qR (Γ := Γ)).size ≤
      250 + 2 * bits qR := by
  rdsl_ub_step!; simp only [sum_elim_zero]; omega

private lemma genUpToC_nodes_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ} (jPos : ℕ)
    (i : Expr _ Γ .nat) (s : Expr _ Γ stTy) :
    (genUpToC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos i s).nodes ≤
      i.nodes + s.nodes + 800 := by
  rdsl_ub!

private lemma chainFromC_nodes_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    (fuel : ℕ) (c : Expr _ Γ .nat) (w : Expr _ Γ _) (m : Expr _ Γ .nat) :
    (chainFromC (I := I₀.withSamp (HSamp' Pt ℓ))
      (lAE C ℓ encT idOf) (lG C) 1 1 fuel c w m).nodes ≤
      c.nodes + w.nodes + m.nodes + 120 := by
  rdsl_ub!

private lemma senderKeyBody_nodes_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ} (qR : ℕ) :
    (senderKeyBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 qR (Γ := Γ)).nodes ≤
      250 := by
  rdsl_ub!

private lemma receiveBody_size_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).size ≤ x.size + 20) :
    (receiveBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot la
      specialDec (Γ := Γ)).size ≤ 2500 + 10 * bits qR := by
  have hbM := bits_le_bits_add_16 hm
  have hbS := bits_25000_le
  have hgu := fun {Δ} i s => genUpToC_size_le (I₀ := I₀) C ℓ encT idOf hj (Γ := Δ) i s
  cases specialDec with
  | none =>
    dsimp only [receiveBody, decIdxBody]
    rdsl_ub_step! keeping [genUpToC] using [hgu]; simp only [sum_elim_zero]; omega
  | some sD =>
    dsimp only [receiveBody, decIdxBody]
    rdsl_ub_step! keeping [genUpToC] using [hgu, hDec]; simp only [sum_elim_zero]; omega

private lemma hybHandlePreC_size_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _), (sampleIdeal ia).size ≤ ia.size + 20)
    (hEnc : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).size ≤ x.size + 40)
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).size ≤ x.size + 20) :
    (hybHandlePreC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la
      sampleIdeal specialEnc specialDec).size ≤
      14000 + 60 * bits qR := by
  have hbM := bits_le_bits_add_16 hm
  have hbS := bits_25000_le
  have hgu := fun {Δ} i s => genUpToC_size_le (I₀ := I₀) C ℓ encT idOf hj (Γ := Δ) i s
  have hrcv := fun {Δ} => receiveBody_size_le (I₀ := I₀) C ℓ encT idOf hj hm la specialDec hDec (Γ := Δ)
  have hsk := fun {Δ} => senderKeyBody_size_le (I₀ := I₀) C ℓ encT idOf qR (Γ := Δ)
  cases specialEnc with
  | none =>
    dsimp only [hybHandlePreC, transmitBody, challengeBody, encIdxBody]
    rdsl_ub_step! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId]
    simp only [sum_elim_zero]; omega
  | some sE =>
    dsimp only [hybHandlePreC, transmitBody, challengeBody, encIdxBody]
    rdsl_ub_step! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId, hEnc]
    simp only [sum_elim_zero]; omega

private lemma hybResumeC_size_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    (qR : ℕ) (la : Bool) :
    (hybResumeC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR la).size ≤
      1500 + 10 * bits qR := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hbMul : bits (25001 * qR) ≤ bits qR + 16 := by
    have := Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mul_le 25001 qR
    have := bits_25001_le; omega
  have hcc := fun {Δ} f c w m => chainFromC_size_le (I₀ := I₀) C ℓ encT idOf f (Γ := Δ) c w m
  have hsk := fun {Δ} => senderKeyBody_size_le (I₀ := I₀) C ℓ encT idOf qR (Γ := Δ)
  rdsl_ub_step! keeping [chainFromC, senderKeyBody] using [hcc, hsk]
  simp only [hmfj, Nat.reduceAdd]; omega

private lemma receiveBody_nodes_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ}
    (jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).nodes ≤ x.nodes + 20) :
    (receiveBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot la
      specialDec (Γ := Γ)).nodes ≤ 2500 := by
  have hgu := fun {Δ} i s => genUpToC_nodes_le (I₀ := I₀) C ℓ encT idOf jPos (Γ := Δ) i s
  cases specialDec with
  | none => dsimp only [receiveBody, decIdxBody]; rdsl_ub! keeping [genUpToC] using [hgu]
  | some sD => dsimp only [receiveBody, decIdxBody]; rdsl_ub! keeping [genUpToC] using [hgu, hDec]

private lemma hybHandlePreC_nodes_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    (jPos mSlot qR : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _), (sampleIdeal ia).nodes ≤ ia.nodes + 20)
    (hEnc : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).nodes ≤ x.nodes + 40)
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).nodes ≤ x.nodes + 20) :
    (hybHandlePreC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la
      sampleIdeal specialEnc specialDec).nodes ≤ 14000 := by
  have hgu := fun {Δ} i s => genUpToC_nodes_le (I₀ := I₀) C ℓ encT idOf jPos (Γ := Δ) i s
  have hrcv := fun {Δ} => receiveBody_nodes_le (I₀ := I₀) C ℓ encT idOf jPos mSlot la specialDec hDec (Γ := Δ)
  have hsk := fun {Δ} => senderKeyBody_nodes_le (I₀ := I₀) C ℓ encT idOf qR (Γ := Δ)
  cases specialEnc with
  | none =>
    dsimp only [hybHandlePreC, transmitBody, challengeBody, encIdxBody]
    rdsl_ub! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId]
  | some sE =>
    dsimp only [hybHandlePreC, transmitBody, challengeBody, encIdxBody]
    rdsl_ub! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId, hEnc]

private lemma hybResumeC_nodes_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    (qR : ℕ) (la : Bool) :
    (hybResumeC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR la).nodes ≤ 1500 := by
  have hcc := fun {Δ} f c w m => chainFromC_nodes_le (I₀ := I₀) C ℓ encT idOf f (Γ := Δ) c w m
  have hsk := fun {Δ} => senderKeyBody_nodes_le (I₀ := I₀) C ℓ encT idOf qR (Γ := Δ)
  rdsl_ub! keeping [chainFromC, senderKeyBody] using [hcc, hsk]

private lemma genUpToC_queries {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ} (w : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ) (jPos : ℕ)
    (i : Expr _ Γ .nat) (s : Expr _ Γ stTy) :
    (genUpToC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos i s).queries
      w (fun _ => 0) = 0 := by
  simp [genUpToC, genUpToBody, genStepKcBody, callC, Comp.queries]

private lemma chainFromC_queries {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ} (w : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ)
    (fuel : ℕ) (c : Expr _ Γ .nat) (wk : Expr _ Γ _) (m : Expr _ Γ .nat) :
    (chainFromC (I := I₀.withSamp (HSamp' Pt ℓ))
      (lAE C ℓ encT idOf) (lG C) 1 1 fuel c wk m).queries w (fun _ => 0) = 0 := rfl

private lemma senderKeyBody_queries {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ} (w : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ) (qR : ℕ) :
    (senderKeyBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 qR (Γ := Γ)).queries
      w (fun _ => 0) = 0 := rfl

private lemma receiveBody_queries_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {Γ} (w : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ)
    (jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).queries w (fun _ => 0) ≤ 1) :
    (receiveBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot la
      specialDec (Γ := Γ)).queries w (fun _ => 0) ≤ 1 := by
  have hg := fun {Δ} i s => genUpToC_queries (I₀ := I₀) C ℓ encT idOf w jPos (Γ := Δ) i s
  cases specialDec with
  | none => simp [receiveBody, decIdxBody, prependNewSkippedBody, callC, Comp.queries, hg]
  | some sD =>
    simp only [receiveBody, decIdxBody, prependNewSkippedBody, callC, Comp.queries, hg,
      Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.zero_max, Nat.max_zero, max_le_iff]
    exact ⟨hDec _, hDec _⟩

private lemma hybHandlePreC_queries_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} (w : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ)
    (jPos mSlot qR : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _), (sampleIdeal ia).queries w (fun _ => 0) = 0)
    (hEnc : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).queries w (fun _ => 0) ≤ 1)
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _), (f x).queries w (fun _ => 0) ≤ 1) :
    (hybHandlePreC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la
      sampleIdeal specialEnc specialDec).queries w (fun _ => 0) ≤ 1 := by
  have hg := fun {Δ} i s => genUpToC_queries (I₀ := I₀) C ℓ encT idOf w jPos (Γ := Δ) i s
  have hr := fun {Δ} => receiveBody_queries_le (I₀ := I₀) C ℓ encT idOf w jPos mSlot la specialDec hDec (Γ := Δ)
  have hsk := fun {Δ} => senderKeyBody_queries (I₀ := I₀) C ℓ encT idOf w qR (Γ := Δ)
  cases specialEnc with
  | none =>
    simp only [hybHandlePreC, transmitBody, challengeBody, corruptSenderBody, deliverBody, injectBody,
      encIdxBody, callC, Comp.queries, hg, hsk, hId, Nat.add_zero, Nat.zero_add, max_le_iff,
      Nat.zero_le, true_and, and_true]
    exact ⟨hr, hr⟩
  | some sE =>
    simp only [hybHandlePreC, transmitBody, challengeBody, corruptSenderBody, deliverBody, injectBody,
      encIdxBody, callC, Comp.queries, hg, hsk, hId, Nat.add_zero, Nat.zero_add, max_le_iff,
      Nat.zero_le, true_and, and_true]
    exact ⟨hEnc _, hEnc _, hr, hr⟩

private lemma hybResumeC_queries {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T} (w : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ)
    (qR : ℕ) (la : Bool) :
    (hybResumeC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR la).queries
      w (fun _ => 0) = 0 := by
  simp [hybResumeC, corruptReceiverResumeBody, corruptReceiverDBody, callC, Comp.queries,
    chainFromC_queries, senderKeyBody_queries]

end HybProgBounds

section AllProgBounds

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

omit [DecidableEq Pt] in
theorem fsPubRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) :
    GRedBounded (fsPubRedAtomic (Pt := Pt) C ℓ encT) (fun _ => 1) (fun _ => 0) qR qR
      (ratchetFsAdapterBudget qR qep) := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  refine CryptoVerification.E2E.Costed.gRedBounded_of_bounds_const _ _ _ _ _ _ ?_ ?_ ?_
    (atomicFsOps_sizeHonest ℓ Pt C encT) (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsPub_ioHonest ℓ Pt C encT)
  · dsimp only [fsPubRedAtomic]
    refine (compilePureRed_totalCost_le_UB (fsaeadPubCodec ℓ Pt)
      (pubMacroBundle (Pt := Pt) C ℓ encT) _ rfl rfl pubOpC (fun s => nomatch s) (fun _ => 94000)
      (pubOpMacro_cost_le C ℓ encT hℓ) (fun s => nomatch s)
      (fun g => by
        cases g <;>
          (dsimp only [pubMacroBundle, CryptoGames.FSAEAD.Costed.fsaeadIface, mapTy, pubBaseTy]
           simp only [Comp.cost, Expr.cost]; omega))
      (cInit := 10) (cHandle := 1000000) (cFin := 10) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [CryptoGames.FSAEAD.Costed.pubRedProg]
      dsimp only [compCostBound, exprCostBound]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [CryptoGames.FSAEAD.Costed.pubRedProg, CryptoGames.FSAEAD.Costed.pubHandle,
        CryptoGames.FSAEAD.Costed.withPubE]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, pubOpC]; omega
    · dsimp only [CryptoGames.FSAEAD.Costed.pubRedProg]
      unfold_vars; dsimp only [compCostBound, exprCostBound]; omega
    · have hcc : (fsaeadPubCodec ℓ Pt).codecCost ≤ 200000 := by
        dsimp [fsaeadPubCodec]; omega
      have hmax : max (fsaeadPubTargetIface ℓ Pt).uCost
          (1000000 + (fsaeadPubCodec ℓ Pt).codecCost) ≤ 1500000 := by
        dsimp [fsaeadPubTargetIface]; omega
      have hmul := Nat.mul_le_mul_left qR hmax
      have hbud := fs_poly_le_ratchetFsAdapterBudget qR qep
      nlinarith
  · dsimp only [fsPubRedAtomic]
    refine (compilePureRed_size_le (fsaeadPubCodec ℓ Pt)
      (pubMacroBundle (Pt := Pt) C ℓ encT) _ rfl rfl 250 (by omega)
      (pubOpMacro_size_le C ℓ encT) (fun s => nomatch s)
      (pubQueryMacro_size_le C ℓ encT)).trans ?_
    dsimp only [CostedReduction.size, CryptoGames.FSAEAD.Costed.pubRedProg,
      CryptoGames.FSAEAD.Costed.pubHandle, CryptoGames.FSAEAD.Costed.withPubE]
    unfold_vars
    dsimp only [Comp.size, Expr.size, CryptoGames.FSAEAD.Costed.fsOps, reductionSizeBudget_eq]
    omega
  · dsimp only [fsPubRedAtomic]
    refine (compilePureRed_totalQueries_le (fsaeadPubCodec ℓ Pt)
      (pubMacroBundle (Pt := Pt) C ℓ encT) _ rfl rfl (fun _ => 1) (fun s => nomatch s)
      (fun _ => 1) (fun _ => 0) (fun s => nomatch s)
      (fun g => by cases g <;> simp [pubMacroBundle, Comp.queries]) qR).trans ?_
    simp [CostedReduction.totalQueries, CryptoGames.FSAEAD.Costed.pubRedProg,
      CryptoGames.FSAEAD.Costed.pubHandle, Comp.queries]

private lemma fsPrgRedAtomic_bounds_of_finish (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1))
    (fin : Comp (HybOps' C ℓ encT idOf) (PrgRedZeroIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hfCost : compCostBound hybOpCU prgSC Empty.elim fin ≤ 100)
    (hfSize : fin.size ≤ 100) (hfNodes : fin.nodes ≤ 50) :
    GTwoStageBounded
      (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
        (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        { CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps j with
          finish := fin }
        rfl rfl)
      Empty.elim (fun _ => 0) qR 0 (fsRatchetCostBudget qR qep) := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hmfj : maxForwardJumps = 25000 := rfl
  have hj2 : j / 2 ≤ qR + 25002 := by omega
  have hbJ := bits_le_qR_add_15 hj2
  have hbitsJ := bits_le_bits_add_16 hj2
  have hb0 : bits 0 = 1 := rfl
  let I₀' := Iface.withSamp (CryptoGames.PRG.Costed.prgIface (HSig' Pt ℓ))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  refine gTwoStageBounded_of_bounds _ _ _ _ _ _ ?_ ?_ ?_ (atomicFsOps_sizeHonest ℓ Pt C encT)
    (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsPrg_ioHonest ℓ Pt C encT)
  · have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf
      (I₀ := I₀') (sC := prgSC) (qC := Empty.elim)
      (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (mSlot := 0) hj2 (Nat.zero_le _)
      (CryptoGames.FSAEAD.Thm5.isLookaheadHop j)
      (fun {Δ} ia =>
        Comp.sample (O := HybOps' C ℓ encT idOf)
          (I := PrgRedZeroIface' C ℓ encT)
          (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
      none none
      (fun {Δ} ia => by
        change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000
        omega)
      trivial trivial
    have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf
      (I₀ := I₀') (sC := prgSC) (qC := Empty.elim)
      (by dsimp [prgSC]; omega) qR (CryptoGames.FSAEAD.Thm5.isLookaheadHop j)
    refine (compilePureTwoStageRed_totalCost_le_UB (fsaeadRatchetCodec ℓ Pt)
      (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl hybOpCU prgSC Empty.elim
      (hybOpMacro_cost_le C ℓ encT idOf hℓ) (prgSampMacro_cost_le C ℓ encT idOf hℓ)
      (fun e => nomatch e)
      (cInit := 500 + qR) (cHandlePre := 60000000 + 2000 * qR) (cHandlePost := 20)
      (cChDone := 10) (cResume := 20000 + 12000000 * qR) (cFin := 100)
      ?_ ?_ ?_ ?_ ?_ ?_ qR).trans ?_
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS]
      unfold_vars
      dsimp only [compCostBound, exprCostBound, prgSC]
      simp only [hb0]; omega
    · exact hh
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC]
      unfold_vars; dsimp only [compCostBound, exprCostBound]; omega
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC]
      dsimp only [compCostBound, exprCostBound]; omega
    · exact hr
    · exact hfCost
    · have hcc : (fsaeadRatchetCodec ℓ Pt).codecCost ≤ 200000 := by
        dsimp [fsaeadRatchetCodec]; omega
      have hmPre : max (60000000 + 2000 * qR) 20 = 60000000 + 2000 * qR := by omega
      have hmCh : max 10 (20000 + 12000000 * qR) = 20000 + 12000000 * qR := by omega
      rw [hmPre, hmCh]
      have hmax : max (coinOnlyBaseIface ℓ Pt).uCost
          (60000000 + 2000 * qR + (fsaeadRatchetCodec ℓ Pt).codecCost) ≤
          61000000 + 2000 * qR := by dsimp [coinOnlyBaseIface]; omega
      have hmul := Nat.mul_le_mul_left qR hmax
      have hbud := fs_poly_le_fsRatchetCostBudget qR qep
      nlinarith
  · refine (compilePureTwoStageRed_size_le_nodes (fsaeadRatchetCodec ℓ Pt)
      (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl 650
      (fun o => by dsimp only [prgZeroMacroBundle]; have := hybOpMacro_size_le C ℓ encT idOf o; omega)
      (fun s => by have := prgSampMacro_size_le C ℓ encT idOf hℓ s; omega)
      (fun e => nomatch e)).trans ?_
    refine size_le_fs_budget_of_qR (C₀ := 15000000) (C₁ := 3000) (by omega) (by omega) ?_
    let p0 := CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps j
    have hhs : p0.handlePre.size ≤ 14000 + 60 * bits qR :=
      hybHandlePreC_size_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
        (mSlot := 0) hj2 (Nat.zero_le _) (CryptoGames.FSAEAD.Thm5.isLookaheadHop j)
        (fun {Δ} ia =>
          Comp.sample (O := HybOps' C ℓ encT idOf)
            (I := PrgRedZeroIface' C ℓ encT)
            (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
        none none
        (fun {Δ} ia => by change ia.size + 1 ≤ ia.size + 20; omega) trivial trivial
    have hrs : p0.resume.size ≤ 1500 + 10 * bits qR :=
      hybResumeC_size_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
        qR (CryptoGames.FSAEAD.Thm5.isLookaheadHop j)
    have hhn : p0.handlePre.nodes ≤ 14000 :=
      hybHandlePreC_nodes_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
        (j / 2) 0 qR (CryptoGames.FSAEAD.Thm5.isLookaheadHop j)
        (fun {Δ} ia =>
          Comp.sample (O := HybOps' C ℓ encT idOf)
            (I := PrgRedZeroIface' C ℓ encT)
            (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
        none none
        (fun {Δ} ia => by change ia.nodes + 1 ≤ ia.nodes + 20; omega) trivial trivial
    have hrn : p0.resume.nodes ≤ 1500 :=
      hybResumeC_nodes_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
        qR (CryptoGames.FSAEAD.Thm5.isLookaheadHop j)
    have his : p0.init.size ≤ 200 + bits (j / 2) := by
      dsimp only [p0, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS]
      unfold_vars; dsimp only [Comp.size, Expr.size]; simp only [hb0]; omega
    have hin : p0.init.nodes ≤ 50 := by
      dsimp only [p0, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS]
      unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega
    have hchs : p0.chDone.size ≤ 20 := by
      dsimp only [p0, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, Comp.size, Expr.size]; omega
    have hchn : p0.chDone.nodes ≤ 20 := by
      dsimp only [p0, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, Comp.nodes, Expr.nodes]; omega
    have hhps : p0.handlePost.size ≤ 20 := by
      dsimp only [p0, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC]
      unfold_vars; dsimp only [Comp.size, Expr.size]; omega
    have hhpn : p0.handlePost.nodes ≤ 20 := by
      dsimp only [p0, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC]
      unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega
    have hfSize' : ({ p0 with finish := fin }).finish.size ≤ 100 := hfSize
    have hfNodes' : ({ p0 with finish := fin }).finish.nodes ≤ 50 := hfNodes
    change ({ p0 with finish := fin }).size + 650 * ({ p0 with finish := fin }).nodes ≤
      15000000 + 3000 * bits qR
    dsimp only [TwoStageCostedReduction.size, TwoStageCostedReduction.nodes] at hfSize' hfNodes' ⊢
    omega
  · dsimp only [TwoStageCostedReduction.totalQueries]
    have hz : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
        c.queries Empty.elim (fun _ => 0) = 0 := by
      intro Γ t c
      induction c with
      | query g _ => exact nomatch g
      | _ => simp_all [Comp.queries]
    rw [hz, hz, hz, hz, hz, hz]
    simp

theorem fsPrgRedZeroAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) :
    GTwoStageBounded (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf qR j)
      Empty.elim (fun _ => 0) qR 0 (fsRatchetCostBudget qR qep) := by
  refine fsPrgRedAtomic_bounds_of_finish C ℓ encT idOf hℓ qR qep j hj _ ?_ ?_ ?_
  · refine (compCostBound_le_UB _ _ _ _).trans ?_
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin]
    unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin]
    unfold_vars; dsimp only [Comp.size, Expr.size]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin]
    unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega

private lemma fsMultiRedAtomic_bounds_of_finish (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) (la : Bool)
    (fin : Comp (HybOps' C ℓ encT idOf) (MultiRedIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hfCost : compCostBound hybOpCU multiSC multiQC fin ≤ 100)
    (hfSize : fin.size ≤ 100) (hfNodes : fin.nodes ≤ 50)
    (hfQ : fin.queries (fun _ => 1) (fun _ => 0) = 0) :
    GTwoStageBounded
      (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
        (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        { CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps
            (if la then qR + (maxForwardJumps + 1) else qR) la with
          finish := fin }
        rfl rfl)
      (fun _ => 1) (fun _ => 0) qR qR (fsRatchetCostBudget qR qep) := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN : (if la then qR + (maxForwardJumps + 1) else qR) ≤ qR + 25002 := by
    split_ifs <;> omega
  have hb0 : bits 0 = 1 := rfl
  let I₀' := CryptoGames.OTCCA.Costed.otccaIface (S := HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  refine gTwoStageBounded_of_bounds _ _ _ _ _ _ ?_ ?_ ?_ (atomicFsOps_sizeHonest ℓ Pt C encT)
    (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsMulti_ioHonest ℓ Pt C encT)
  · have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf
      (I₀ := I₀') (sC := multiSC) (qC := multiQC)
      (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega) hN hN la
      (fun {Δ} ia =>
        Comp.sample (O := HybOps' C ℓ encT idOf)
          (I := MultiRedIface' C ℓ encT)
          (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (fun {Δ} ia => by
        change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000
        omega)
      (fun {Δ} x => by
        dsimp only [I₀', CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC,
          CryptoGames.FSAEAD.Thm5.Costed.callC, HybOps', MultiRedIface',
          Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
          CryptoGames.OTCCA.Costed.otccaIface, Iface.withSamp]
        unfold_vars
        dsimp only [compCostBoundUB, exprCostBoundUB, multiSC, multiQC]; omega)
      (fun {Δ} x => by
        change exprCostBoundUB hybOpCU x + 63000 ≤ exprCostBoundUB hybOpCU x + 70000
        omega)
    have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf
      (I₀ := I₀') (sC := multiSC) (qC := multiQC)
      (by dsimp [multiSC]; omega) qR la
    refine (compilePureTwoStageRed_totalCost_le_UB (fsaeadRatchetCodec ℓ Pt)
      (multiMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl hybOpCU multiSC multiQC
      (hybOpMacro_cost_le C ℓ encT idOf hℓ) (multiSampMacro_cost_le C ℓ encT idOf hℓ)
      (multiQueryMacro_cost_le C ℓ encT idOf hℓ)
      (cInit := 500) (cHandlePre := 60000000 + 2000 * qR) (cHandlePost := 20)
      (cChDone := 10) (cResume := 20000 + 12000000 * qR) (cFin := 100)
      ?_ ?_ ?_ ?_ ?_ ?_ qR).trans ?_
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS]
      unfold_vars
      dsimp only [compCostBound, exprCostBound, multiSC]
      simp only [hb0]; omega
    · exact hh
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC]
      unfold_vars; dsimp only [compCostBound, exprCostBound]; omega
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC]
      dsimp only [compCostBound, exprCostBound]; omega
    · exact hr
    · exact hfCost
    · have hcc : (fsaeadRatchetCodec ℓ Pt).codecCost ≤ 200000 := by
        dsimp [fsaeadRatchetCodec]; omega
      have hmPre : max (60000000 + 2000 * qR) 20 = 60000000 + 2000 * qR := by omega
      have hmCh : max 10 (20000 + 12000000 * qR) = 20000 + 12000000 * qR := by omega
      rw [hmPre, hmCh]
      have hmax : max (slotOtccaTargetIface ℓ Pt).uCost
          (60000000 + 2000 * qR + (fsaeadRatchetCodec ℓ Pt).codecCost) ≤
          61000000 + 2000 * qR := by dsimp [slotOtccaTargetIface]; omega
      have hmul := Nat.mul_le_mul_left qR hmax
      have hbud := fs_poly_le_fsRatchetCostBudget qR qep
      nlinarith
  · refine (compilePureTwoStageRed_size_le_nodes (fsaeadRatchetCodec ℓ Pt)
      (multiMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl 650
      (fun o => by dsimp only [multiMacroBundle]; have := hybOpMacro_size_le C ℓ encT idOf o; omega)
      (fun s => by have := multiSampMacro_size_le C ℓ encT idOf hℓ s; omega)
      (fun g => by have := multiQueryMacro_size_le C ℓ encT idOf g; omega)).trans ?_
    refine size_le_fs_budget_of_qR (C₀ := 15000000) (C₁ := 3000) (by omega) (by omega) ?_
    let m0 := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps
      (if la then qR + (maxForwardJumps + 1) else qR) la
    have hhs : m0.handlePre.size ≤ 14000 + 60 * bits qR :=
      hybHandlePreC_size_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
        hN hN la
        (fun {Δ} ia =>
          Comp.sample (O := HybOps' C ℓ encT idOf)
            (I := MultiRedIface' C ℓ encT)
            (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (fun {Δ} ia => by change ia.size + 1 ≤ ia.size + 20; omega)
        (fun {Δ} x => by
          dsimp only [I₀', CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC,
            CryptoGames.FSAEAD.Thm5.Costed.callC, HybOps', MultiRedIface',
            Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
            CryptoGames.OTCCA.Costed.otccaIface, Iface.withSamp]
          unfold_vars; dsimp only [Comp.size, Expr.size]; omega)
        (fun {Δ} x => by
          change x.size + 1 ≤ x.size + 20
          omega)
    have hrs : m0.resume.size ≤ 1500 + 10 * bits qR :=
      hybResumeC_size_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') qR la
    have hhn : m0.handlePre.nodes ≤ 14000 :=
      hybHandlePreC_nodes_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
        (if la then qR + (maxForwardJumps + 1) else qR)
        (if la then qR + (maxForwardJumps + 1) else qR) qR la
        (fun {Δ} ia =>
          Comp.sample (O := HybOps' C ℓ encT idOf)
            (I := MultiRedIface' C ℓ encT)
            (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (fun {Δ} ia => by change ia.nodes + 1 ≤ ia.nodes + 20; omega)
        (fun {Δ} x => by
          dsimp only [I₀', CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC,
            CryptoGames.FSAEAD.Thm5.Costed.callC]
          unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega)
        (fun {Δ} x => by
          change x.nodes + 1 ≤ x.nodes + 20
          omega)
    have hrn : m0.resume.nodes ≤ 1500 :=
      hybResumeC_nodes_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') qR la
    have his : m0.init.size ≤ 200 := by
      dsimp only [m0, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS]
      unfold_vars; dsimp only [Comp.size, Expr.size]; simp only [hb0]; omega
    have hin : m0.init.nodes ≤ 50 := by
      dsimp only [m0, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS]
      unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega
    have hchs : m0.chDone.size ≤ 20 := by
      dsimp only [m0, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, Comp.size, Expr.size]; omega
    have hchn : m0.chDone.nodes ≤ 20 := by
      dsimp only [m0, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, Comp.nodes, Expr.nodes]; omega
    have hhps : m0.handlePost.size ≤ 20 := by
      dsimp only [m0, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC]
      unfold_vars; dsimp only [Comp.size, Expr.size]; omega
    have hhpn : m0.handlePost.nodes ≤ 20 := by
      dsimp only [m0, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC]
      unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega
    have hfSize' : ({ m0 with finish := fin }).finish.size ≤ 100 := hfSize
    have hfNodes' : ({ m0 with finish := fin }).finish.nodes ≤ 50 := hfNodes
    change ({ m0 with finish := fin }).size + 650 * ({ m0 with finish := fin }).nodes ≤
      15000000 + 3000 * bits qR
    dsimp only [TwoStageCostedReduction.size, TwoStageCostedReduction.nodes] at hfSize' hfNodes' ⊢
    omega
  · refine (compilePureTwoStageRed_totalQueries_le (fsaeadRatchetCodec ℓ Pt)
      (multiMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => 1) (fun _ => 0)
      (fun _ => 1) (fun _ => 0)
      (fun s => by
        cases s with
        | inl u =>
          cases u
          simp [multiMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]
        | inr t =>
          rcases t with _ | N | (_ | _) <;> simp [multiMacroBundle, Comp.queries])
      (fun g => by cases g <;> simp [multiMacroBundle, Comp.queries]) qR).trans ?_
    let m0 := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps
      (if la then qR + (maxForwardJumps + 1) else qR) la
    have hhq : m0.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ 1 :=
      hybHandlePreC_queries_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (fun _ => 1)
        (if la then qR + (maxForwardJumps + 1) else qR)
        (if la then qR + (maxForwardJumps + 1) else qR) qR la
        (fun {Δ} ia =>
          Comp.sample (O := HybOps' C ℓ encT idOf)
            (I := MultiRedIface' C ℓ encT)
            (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (fun {Δ} _ => rfl)
        (fun {Δ} x => by
          dsimp only [I₀', CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC,
            CryptoGames.FSAEAD.Thm5.Costed.callC, Comp.queries]; omega)
        (fun {Δ} x => by
          dsimp only [I₀', CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC, Comp.queries]; omega)
    have hrq : m0.resume.queries (fun _ => 1) (fun _ => 0) = 0 :=
      hybResumeC_queries (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (fun _ => 1) qR la
    have hiq : m0.init.queries (fun _ => 1) (fun _ => 0) = 0 := rfl
    have hcdq : m0.chDone.queries (fun _ => 1) (fun _ => 0) = 0 := rfl
    have hhpq : m0.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 := rfl
    have hfQ' : ({ m0 with finish := fin }).finish.queries (fun _ => 1) (fun _ => 0) = 0 := hfQ
    change ({ m0 with finish := fin }).totalQueries (fun _ => 1) (fun _ => 0) qR ≤ qR
    dsimp only [TwoStageCostedReduction.totalQueries] at hfQ' ⊢
    rw [hiq, hcdq, hrq, hhpq, hfQ']
    have hmul := Nat.mul_le_mul_left qR (max_le hhq (Nat.zero_le _))
    omega

theorem fsMultiRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) (la : Bool) :
    GTwoStageBounded (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la)
      (fun _ => 1) (fun _ => 0) qR qR (fsRatchetCostBudget qR qep) := by
  refine fsMultiRedAtomic_bounds_of_finish C ℓ encT idOf hℓ qR qep la _ ?_ ?_ ?_ ?_
  · refine (compCostBound_le_UB _ _ _ _).trans ?_
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin]
    unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin]
    unfold_vars; dsimp only [Comp.size, Expr.size]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin]
    unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega
  · rfl

theorem fsPrgRedAuthAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) :
    GTwoStageBounded (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR j)
      Empty.elim (fun _ => 0) qR 0 (fsRatchetCostBudget qR qep) := by
  refine fsPrgRedAtomic_bounds_of_finish C ℓ encT idOf hℓ qR qep j hj _ ?_ ?_ ?_
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, compCostBound, exprCostBound]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, Comp.size, Expr.size]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, Comp.nodes, Expr.nodes]; omega

theorem fsMultiRedAuthAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) (la : Bool) :
    GTwoStageBounded (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la)
      (fun _ => 1) (fun _ => 0) qR qR (fsRatchetCostBudget qR qep) := by
  refine fsMultiRedAtomic_bounds_of_finish C ℓ encT idOf hℓ qR qep la _ ?_ ?_ ?_ ?_
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, compCostBound, exprCostBound]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, Comp.size, Expr.size]; omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, Comp.nodes, Expr.nodes]; omega
  · rfl

end AllProgBounds

end Computational.Proofs.ReductionDsl.FsAtomicBounds
