/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.DFProgBoundsBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
public import Computational.Proofs.SessionCostedFig8.ProgSizeBounds -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.ReductionDsl.Fig8WeightedParts
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.ReductionDsl.PubRed
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Weighted Program Bounds and `GRedBounded` Wrappers for `(tL, par)`-Bucket `DeliverForge` Reductions

Establishes weighted step-cost, excess-cost, and description-size bounds together with compiled
atomic `CostedReduction` programs and `GRedBounded` certificates (plus `0`-query out-of-range
fallbacks) for the Stage-2 `(tL, par)`-bucket CKA and ascending `t`-hybrid PRF-PRNG reductions
`redCKAAuthDF{,Paper}BucketProg` and `redPRNGAuthDF{,Paper}BucketHybridProg`.-/

namespace Computational.Proofs.SessionCostedFig8.DFProgBucketBounds

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction bits reductionSizeBudget
  bits_le_succ atomicFig8Ops fig8SmCodecDF ckaTargetIface prngTargetIface)
open scoped Computational.Proofs.ReductionDsl.Notation
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded bits_succ_le
  bits_le_bits_qep_add cInTransitE_cost_le cCompContainsE_cost_le vRecvC_cost_le
  commitEC_cost_le hooksCKAC_costBounded initCKAEStateC_cost_le)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC ckaQueryC prngQueryC fsQueryC
  exprExcessUB compExcessUB compCostW_le_cost_add_excessUB HooksExcessBounded
  cInTransitE_excessUB vSendC_excessUB_le vRecvC_excessUB_le commitEC_excessUB_le
  hooksCKAC_excessBounded initCKAEStateC_excessUB_le optNatLit_excessUB exprExcessUB_bool)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound compCostW_le_of_parts
  bits_le_add_one)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_B0_le_ratchetCostBudget bits_le_ratchetCostBudget_of_le_linear
  bits_qep_le_ratchetCostBudget cInTransitE_sizeW_le
  vSendC_sizeW_le vRecvC_sizeW_le commitEC_sizeW_le compSizeW_caseSum compSizeW_ret
  exprSizeW_bool exprSizeW_inl exprSizeW_inr exprSizeW_none exprSizeW_pair exprSizeW_unit
  exprSizeW_v0 exprSizeW_v1 hooksCKAC_sizeBounded initCKAEStateC_sizeW_le optNatLit_sizeW
  size_le_ratchetSizeBudget)

/-! ## 1. Dummy `0`-Query `SM.specDF` → `fsaeadHeaderIface` Fallback (`[B4]` / `[B7]`) -/

section DummyFsStage2

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

@[expose] def dummyFsDFShallowProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) :
    CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam 0)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool where
  σ := .unit
  init := .ret (.pair .unit .unit)
  handle :=
    .caseSum .v1
      (.caseSum .v0
        (.caseSum .v0
          (.caseSum .v0
            (.caseSum .v0
              (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
              (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
            (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
          (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
        (.ret (.pair (.inl (.inr .none)) .unit)))
      (.ret (.pair (.inr .none) .unit))
  finish := .ret (.bool false)

@[expose] def dummyFsStage2AtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) :=
  Bundles.compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam 0
    (dummyFsDFShallowProg Dh encPt C ℓ encT idOf lam)

theorem dummyFsStage2AtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q qOut : ℕ) :
    GRedBounded (dummyFsStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  dsimp only [dummyFsStage2AtomicProg]
  refine DFProgBoundsBase.compileFsDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam 0
    (dummyFsDFShallowProg Dh encPt C ℓ encT idOf lam) q qep qOut ⟨?_, ?_⟩ ?_ ?_
  · simp only [dummyFsDFShallowProg, fig8AtomicStepBound, compCostW, exprCostW, Expr.v0, Expr.v1]
    omega
  · simp only [dummyFsDFShallowProg, fig8AtomicStepBound, compCostW, exprCostW, Expr.v0, Expr.v1]
    omega
  · simp only [dummyFsDFShallowProg, compSizeW_ret, compSizeW_caseSum, exprSizeW_pair,
      exprSizeW_unit, exprSizeW_bool, exprSizeW_inl, exprSizeW_inr, exprSizeW_none,
      exprSizeW_v0, exprSizeW_v1, reductionSizeBudget]
    omega
  · simp [CostedReduction.totalQueries, dummyFsDFShallowProg, Comp.queries]

@[expose] def dummyCkaDFShallowProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) :
    CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam 0)
      (CryptoGames.CKA.ckaIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.CKA.ckaSMCodecDF (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool where
  σ := .unit
  init := .ret (.pair .unit .unit)
  handle :=
    .caseSum .v1
      (.caseSum .v0
        (.caseSum .v0
          (.caseSum .v0
            (.caseSum .v0
              (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
              (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
            (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
          (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
        (.ret (.pair (.inl (.inr .none)) .unit)))
      (.ret (.pair (.inr .none) .unit))
  finish := .ret (.bool false)

@[expose] def dummyCkaStage2AtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) :=
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam 0
    (dummyCkaDFShallowProg Dh encPt C ℓ encT idOf lam)

theorem dummyCkaStage2AtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q qOut : ℕ) :
    GRedBounded (dummyCkaStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  dsimp only [dummyCkaStage2AtomicProg]
  refine DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam 0
    (dummyCkaDFShallowProg Dh encPt C ℓ encT idOf lam) q qep qOut ⟨?_, ?_⟩ ?_ ?_
  · simp only [dummyCkaDFShallowProg, fig8AtomicStepBound, compCostW, exprCostW, Expr.v0, Expr.v1]; omega
  · simp only [dummyCkaDFShallowProg, fig8AtomicStepBound, compCostW, exprCostW, Expr.v0, Expr.v1]; omega
  · simp only [dummyCkaDFShallowProg, compSizeW_ret, compSizeW_caseSum, exprSizeW_pair,
      exprSizeW_unit, exprSizeW_bool, exprSizeW_inl, exprSizeW_inr, exprSizeW_none,
      exprSizeW_v0, exprSizeW_v1, reductionSizeBudget]; omega
  · simp [CostedReduction.totalQueries, dummyCkaDFShallowProg, Comp.queries]

@[expose] def dummyPrngDFShallowProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) :
    CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam 0)
      (CryptoGames.PRFPRNG.prngIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool where
  σ := .unit
  init := .ret (.pair .unit .unit)
  handle :=
    .caseSum .v1
      (.caseSum .v0
        (.caseSum .v0
          (.caseSum .v0
            (.caseSum .v0
              (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
              (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
            (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
          (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
        (.ret (.pair (.inl (.inr .none)) .unit)))
      (.ret (.pair (.inr .none) .unit))
  finish := .ret (.bool false)

@[expose] def dummyPrngStage2AtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) :=
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam 0
    (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam)

theorem dummyPrngStage2AtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q qOut : ℕ) :
    GRedBounded (dummyPrngStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  dsimp only [dummyPrngStage2AtomicProg]
  refine DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam 0
    (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam) q qep qOut ⟨?_, ?_⟩ ?_ ?_
  · simp only [dummyPrngDFShallowProg, fig8AtomicStepBound, compCostW, exprCostW, Expr.v0, Expr.v1]; omega
  · simp only [dummyPrngDFShallowProg, fig8AtomicStepBound, compCostW, exprCostW, Expr.v0, Expr.v1]; omega
  · simp only [dummyPrngDFShallowProg, compSizeW_ret, compSizeW_caseSum, exprSizeW_pair,
      exprSizeW_unit, exprSizeW_bool, exprSizeW_inl, exprSizeW_inr, exprSizeW_none,
      exprSizeW_v0, exprSizeW_v1, reductionSizeBudget]; omega
  · simp [CostedReduction.totalQueries, dummyPrngDFShallowProg, Comp.queries]

end DummyFsStage2

/-! ## 2. Generic `ConfigEC` & Arbitrary-`Δ ≤ 4` Engine Helpers -/

section GenericEngineBounds

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "ckaHdrCtT" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

local syntax:max "cka!" ident : term
local macro_rules
  | `(cka! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

private theorem optNatLit_cost_le {O' : Ops S_cka} (tL : Option ℕ) {Γ'} :
    (CryptoGames.SM.Engine.optNatLit (O' := O') (Γ' := Γ') tL).cost ≤ bits (tL.getD 0) + 3 := by
  cases tL <;> (simp [CryptoGames.SM.Engine.optNatLit, Expr.cost]; try omega)

private theorem optNatLit_sizeW_le {O' : Ops S_cka} (opS : O'.Op → ℕ) (tL : Option ℕ) {Γ'} :
    Bundles.exprSizeW opS (CryptoGames.SM.Engine.optNatLit (O' := O') (Γ' := Γ') tL) ≤
      bits (tL.getD 0) + 4 := by
  cases tL <;> (simp [CryptoGames.SM.Engine.optNatLit, Bundles.exprSizeW]; try omega)

private theorem hdrEqE_cost_le {Γ'} (c₁ c₂ : Expr OO_cka Γ' ckaHdrCtT) :
    (CryptoGames.SM.Engine.hdrEqE c₁ c₂).cost ≤ c₁.cost + c₂.cost + 40 := by
  rdsl_ub!

private theorem hdrEqE_excessUB (B0 : ℕ) {Γ'} (c₁ c₂ : Expr OO_cka Γ' ckaHdrCtT) :
    exprExcessUB (ckaOpC B0) (CryptoGames.SM.Engine.hdrEqE c₁ c₂) ≤
      exprExcessUB (ckaOpC B0) c₁ + exprExcessUB (ckaOpC B0) c₂ + 20 := by
  rdsl_ub!

private theorem hdrEqE_sizeW_le (B0 : ℕ) {Γ'} (c₁ c₂ : Expr OO_cka Γ' ckaHdrCtT) :
    Bundles.exprSizeW (Bundles.ckaOpS B0) (CryptoGames.SM.Engine.hdrEqE c₁ c₂) ≤
      Bundles.exprSizeW (Bundles.ckaOpS B0) c₁ + Bundles.exprSizeW (Bundles.ckaOpS B0) c₂ + 400 := by
  rdsl_ub!

theorem cSafeInjE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (Δ : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) :
    (CryptoGames.SM.Engine.cSafeInjE Δ s).cost ≤ s.cost + 80 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem cEpMgmtE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (Δ qep : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p bad : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cEpMgmtE Δ qep s p bad).cost ≤
      s.cost + p.cost + bad.cost + 5 * bits qep + 750 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem cRecordE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L Δ : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool)
    (st' : Expr O' Γ' vpT) (r : Expr O' Γ' CryptoGames.SM.Engine.cRecTy)
    (isChall : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cRecordE L Δ s p st' r isChall).cost ≤
      s.cost + p.cost + st'.cost + r.cost + isChall.cost + 750 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem cTrivialE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L Δ : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (pos : Expr O' Γ' CryptoGames.SM.posTy) :
    (CryptoGames.SM.Engine.cTrivialE L Δ s pos).cost ≤ s.cost + pos.cost + 150 * L + 360 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem cCorrAllowedPaperE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cCorrAllowedPaperE L s p).cost ≤ s.cost + p.cost + 300 * L + 150 := by
  rdsl_ub!

theorem cCorrAllowedE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cCorrAllowedE L s p).cost ≤ s.cost + p.cost + 300 * L + 150 := by
  rdsl_ub!

theorem cAfterCorrE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cAfterCorrE L s p).cost ≤ s.cost + p.cost + 5500 * L + 4000 := by
  rdsl_ub!

theorem cAuthOKE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L Δ : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (tLStar : Expr O' Γ' (.opt .nat)) (tStar : Expr O' Γ' .nat)
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) :
    (CryptoGames.SM.Engine.cAuthOKE L Δ tLStar tStar s).cost ≤
      tLStar.cost + tStar.cost + s.cost + 100 * L + 250 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem vSendC_any_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H : ℕ)
    (hhk : HooksCostBounded hk H)
    {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ'
      (CryptoGames.SM.Engine.cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool)
    (s : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (m : Expr OO_cka Γ' (.base .msg))
    (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    (CryptoGames.SM.Engine.vSendC hk h ctx p s m pair r).cost ≤
      2 * (h.cost + ctx.cost + p.cost + s.cost + m.cost + pair.cost + r.cost) + 2 * H + 900 := by
  have hss := @hhk.startSend_le; have hfs := @hhk.fsSend_le
  rdsl_ub! using [hss, hfs]

theorem deliverEC_any_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L maxSkip : ℕ)
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka) (hhk : HooksCostBounded hk H)
    {Γ'} (es : Expr OO_cka Γ'
      (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    (CryptoGames.SM.Engine.deliverEC hk L maxSkip cfg es arg).cost ≤
      2 * (es.cost + arg.cost) + 3 * H + 800 * L + 2 * (maxSkip + 1) + 5500 := by
  have hms := bits_le_succ maxSkip
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hms, cInTransitE_cost_le L, vRecvC_cost_le hk H hhk, commitEC_cost_le hk H L hhk]

theorem deliverEC_any_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L maxSkip : ℕ)
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ'
      (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.deliverEC hk L maxSkip cfg es arg) ≤
      6 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) + 2 * Ho + Hr + 150 * L + 32000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [cka! cInTransitE_excessUB B0 L, vRecvC_excessUB_le hk Ho Hs Hr hhk,
      commitEC_excessUB_le hk Ho Hs Hr L hhk]

theorem deliverEC_any_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L maxSkip : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ'
      (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    Bundles.compSizeW (Bundles.ckaOpS B0) sS qS (CryptoGames.SM.Engine.deliverEC hk L maxSkip cfg es arg) ≤
      6 * (Bundles.exprSizeW (Bundles.ckaOpS B0) es + Bundles.exprSizeW (Bundles.ckaOpS B0) arg) + 2 * Ho + Hr + 9 * bits L + 5 * bits maxSkip + 6000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [cka! cInTransitE_sizeW_le B0 L, vRecvC_sizeW_le hk Ho Hs Hr hhk,
      commitEC_sizeW_le hk Ho Hs Hr L hhk]

theorem injectEC_anyCfg_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L Δ qep C_inj : ℕ)
    (hΔ : Δ ≤ 4) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hhk : HooksCostBounded hk H)
    {Γ'} (es : Expr OO_cka Γ'
      (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    (CryptoGames.SM.Engine.injectEC hk L Δ qep cfg es arg).cost ≤
      2 * (es.cost + arg.cost) + 3 * H + 800 * L + bits qep + C_inj + 4700 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.cSafeInjE,
      CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.cTrivialE, CryptoGames.SM.Engine.commitEC]
    using [hqep1, hcfg, cInTransitE_cost_le L, cSafeInjE_any_cost_le (O' := OO_cka) Δ hΔ,
      vRecvC_cost_le hk H hhk, cTrivialE_any_cost_le (O' := OO_cka) L Δ hΔ, commitEC_cost_le hk H L hhk]

theorem injectEC_anyCfg_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L Δ qep : ℕ)
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ'
      (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.injectEC hk L Δ qep cfg es arg) ≤
      6 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) + 2 * Ho + Hr + 150 * L + 500 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hcfg, cka! cInTransitE_excessUB B0 L, vRecvC_excessUB_le hk Ho Hs Hr hhk,
      commitEC_excessUB_le hk Ho Hs Hr L hhk]

theorem injectEC_anyCfg_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep S_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), Bundles.exprSizeW (Bundles.ckaOpS B0) (cfg.injectFullE e) ≤ 4 * Bundles.exprSizeW (Bundles.ckaOpS B0) e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ'
      (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    Bundles.compSizeW (Bundles.ckaOpS B0) sS qS (CryptoGames.SM.Engine.injectEC hk L Δ qep cfg es arg) ≤
      6 * (Bundles.exprSizeW (Bundles.ckaOpS B0) es + Bundles.exprSizeW (Bundles.ckaOpS B0) arg) + 2 * Ho + Hr + 8 * bits L + 4 * bits qep + 3 * S_inj + 6200 := by
  have hqep1 := bits_succ_le qep
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hqep1, hΔb, hcfg, cka! cInTransitE_sizeW_le B0 L, vRecvC_sizeW_le hk Ho Hs Hr hhk,
      commitEC_sizeW_le hk Ho Hs Hr L hhk]

theorem deliverForgeEC_anyCfg_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L Δ qep C_inj : ℕ)
    (hΔ : Δ ≤ 4) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hhk : HooksCostBounded hk H)
    {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    (CryptoGames.SM.Engine.deliverForgeEC hk L Δ qep cfg es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L + bits qep + C_inj + 5100 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.cCompContainsE,
      CryptoGames.SM.Engine.hdrEqE, CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.cTrivialE,
      CryptoGames.SM.Engine.commitEC]
    using [hqep1, hcfg, cInTransitE_cost_le L, cCompContainsE_cost_le (O' := OO_cka) L,
      cka! hdrEqE_cost_le, vRecvC_cost_le hk H hhk, cTrivialE_any_cost_le (O' := OO_cka) L Δ hΔ,
      commitEC_cost_le hk H L hhk]

theorem deliverForgeEC_anyCfg_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L Δ qep : ℕ)
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.deliverForgeEC hk L Δ qep cfg es arg) ≤
      60 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) + 2 * Ho + Hr + 300 * L + 1000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.hdrEqE,
      CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.commitEC]
    using [hcfg, cka! cInTransitE_excessUB B0 L, cka! hdrEqE_excessUB B0,
      vRecvC_excessUB_le hk Ho Hs Hr hhk, commitEC_excessUB_le hk Ho Hs Hr L hhk]

theorem deliverForgeEC_anyCfg_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L Δ qep S_inj : ℕ)
    (hΔ : Δ ≤ 4) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), Bundles.exprSizeW (Bundles.ckaOpS B0) (cfg.injectFullE e) ≤ 4 * Bundles.exprSizeW (Bundles.ckaOpS B0) e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    Bundles.compSizeW (Bundles.ckaOpS B0) sS qS (CryptoGames.SM.Engine.deliverForgeEC hk L Δ qep cfg es arg) ≤
      10 * (Bundles.exprSizeW (Bundles.ckaOpS B0) es + Bundles.exprSizeW (Bundles.ckaOpS B0) arg) + 2 * Ho + Hr + 20 * bits L + 5 * bits qep + 5 * S_inj + 10500 := by
  have hqep1 := bits_succ_le qep
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.hdrEqE,
      CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.commitEC]
    using [hqep1, hΔb, hcfg, cka! cInTransitE_sizeW_le B0 L, cka! hdrEqE_sizeW_le B0,
      vRecvC_sizeW_le hk Ho Hs Hr hhk, commitEC_sizeW_le hk Ho Hs Hr L hhk]

/-! ## 3. Shared `(tL, par)`-Bucket `bucketHandleC`, `ckaBucketFinishC`, and Paper Bucket CKA Bounds -/

@[expose, reducible] def corrAllowedChoiceE {vpT : Ty S_cka}
    (paper : Bool) (L : ℕ) {Γ'} (s0 : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p0 : Expr OO_cka Γ' .bool) : Expr OO_cka Γ' .bool :=
  match paper with
  | true => CryptoGames.SM.Engine.cCorrAllowedPaperE (O' := OO_cka) L s0 p0
  | false => CryptoGames.SM.Engine.cCorrAllowedE (O' := OO_cka) L s0 p0

@[expose] def bucketHandleC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool)
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka) :
    Comp OO_cka I'
      [.prod (CryptoGames.SM.Engine.esTy
        (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT)
        (.opt .nat),
       (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).Q]
      (.prod (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).R
        (.prod (CryptoGames.SM.Engine.esTy
          (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT)
          (.opt .nat))) :=
  rdsl [st, q] do
    (es0, winEp0, q0) ← return (st.1, st.2, q)
    match q0 with
    | .inl qBase =>
      match qBase with
      | .inl (.inl (.inl (.inl x))) =>
        (p0, m0, r0) ← return x
        if CryptoGames.SM.orE (CryptoGames.SM.Engine.esAbort es0)
            (CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)) then
          return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
        else
          match CryptoGames.SM.Engine.cEpMgmtE (raw Δ) (raw qep) (CryptoGames.SM.Engine.esG es0) p0
              (CryptoGames.SM.isSomeE r0) with
          | none => return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
          | some s1 =>
            (res, h') ← CryptoGames.SM.Engine.vSendC (raw hk)
              (CryptoGames.SM.Engine.esH es0) s1 p0
              (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt s1) p0) m0 none r0
            match res with
            | none =>
              return (.inl (inl (inl (inl (inl none)))),
                (CryptoGames.SM.Engine.esMk (CryptoGames.SM.Engine.esG es0) h' true, winEp0))
            | some (st', ct) =>
              let recE :=
                ((p0, CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch s1) p0,
                  CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsIdx s1) p0 + 1), m0, ct)
              let g' := CryptoGames.SM.Engine.cRecordE (raw L) (raw Δ) s1 p0 st' recE false
              return (.inl (inl (inl (inl (inl (some ct))))),
                (CryptoGames.SM.Engine.esMk g' h' (CryptoGames.SM.Engine.esAbort es0), winEp0))
      | .inl (.inl (.inl (.inr _))) =>
        return (.inl (inl (inl (inl (inr none)))), (es0, winEp0))
      | .inl (.inl (.inr x)) =>
        (out, es') ← CryptoGames.SM.Engine.deliverEC (raw hk) L maxSkip (raw cfg) es0 x
        return (.inl (inl (inl (inr out))), (es', winEp0))
      | .inl (.inr x) =>
        let wasWin := CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)
        (out, es') ← CryptoGames.SM.Engine.injectEC (raw hk) L (raw Δ) qep (raw cfg) es0 x
        let winEp' :=
          if !wasWin && CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es') then
            some x.2.1.1
          else winEp0
        return (.inl (inl (inr out)), (es', winEp'))
      | .inr p0 =>
        let s0 := CryptoGames.SM.Engine.esG es0
        if CryptoGames.SM.orE (CryptoGames.SM.Engine.esAbort es0)
            (CryptoGames.SM.orE (CryptoGames.SM.Engine.cGsWin s0)
              (!(corrAllowedChoiceE (raw paper) (raw L) s0 p0))) then
          return (.inl (inr none), (es0, winEp0))
        else
          let s1 := CryptoGames.SM.Engine.cAfterCorrE (raw L) s0 p0
          (res, h') ← CryptoGames.SM.Engine.HooksC.reveal (raw hk)
            (CryptoGames.SM.Engine.esH es0) s0 p0
            (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt s0) p0)
          match res with
          | none =>
            return (.inl (inr none), (CryptoGames.SM.Engine.esMk s0 h' true, winEp0))
          | some stOut =>
            return (.inl (inr (some stOut)),
              (CryptoGames.SM.Engine.esMk s1 h' (CryptoGames.SM.Engine.esAbort es0), winEp0))
    | .inr x =>
      let wasWin := CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)
      (out, es') ← CryptoGames.SM.Engine.deliverForgeEC (raw hk) L (raw Δ) qep (raw cfg) es0 x
      let winEp' :=
        if !wasWin && CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es') then
          some x.2.2.1.1
        else winEp0
      return (.inr out, (es', winEp'))

@[expose] def ckaBucketFinishC {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka Spec'} {vpT hsT : Ty S_cka}
    (L Δ : ℕ) (tL : Option ℕ) :
    Comp OO_cka I' [.prod (CryptoGames.SM.Engine.esTy vpT hsT) (.opt .nat), .unit] .bool :=
  rdsl [st, _] do
    (es0, winEp0) ← return (st.1, st.2)
    match winEp0 with
    | none => return false
    | some tWin =>
      return ((!(CryptoGames.SM.Engine.esAbort es0) &&
        CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)) &&
        CryptoGames.SM.Engine.cAuthOKE (raw L) (raw Δ)
          (CryptoGames.SM.Engine.optNatLit (raw tL)) tWin (CryptoGames.SM.Engine.esG es0))

private def bucketFinish0C {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    (I' : Iface S_cka Spec') (vpT hsT : Ty S_cka) (L Δ : ℕ) (tL : Option ℕ) :
    Comp OO_cka I' [.prod (CryptoGames.SM.Engine.esTy vpT hsT) (.opt .nat), .bool] .bool :=
  rdsl [st, _] do
    (es0, winEp0) ← return (st.1, st.2)
    match winEp0 with
    | none => return false
    | some tWin =>
      return ((!(CryptoGames.SM.Engine.esAbort es0) &&
        CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)) &&
        CryptoGames.SM.Engine.cAuthOKE (raw L) (raw Δ)
          (CryptoGames.SM.Engine.optNatLit (raw tL)) tWin (CryptoGames.SM.Engine.esG es0))

theorem redCKAAuthDFPaperBucketProgGen_handle_eq (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) :
    (CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProgGen
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka Δbucket qep maxSkip tL par).handle =
    bucketHandleC true
      (CryptoGames.SM.Construction.hooksCKABucketParPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B Δcka Δbucket tL par)
      L (2 + Δcka) qep maxSkip
      (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC Δbucket tL par) := rfl

private theorem corrAllowedChoiceE_cost_le {vpT : Ty S_cka} (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    (corrAllowedChoiceE paper L s0 p0).cost ≤ s0.cost + p0.cost + 300 * L + 150 := by
  cases paper <;> (dsimp only [corrAllowedChoiceE]; rdsl_ub!)

private theorem corrAllowedChoiceE_excessUB {vpT : Ty S_cka} (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    exprExcessUB (ckaOpC B0) (corrAllowedChoiceE paper L s0 p0) ≤
      2 * (exprExcessUB (ckaOpC B0) s0 + exprExcessUB (ckaOpC B0) p0) := by
  cases paper <;> (dsimp only [corrAllowedChoiceE]; rdsl_ub!)

private theorem corrAllowedChoiceE_sizeW_le {vpT : Ty S_cka} (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    Bundles.exprSizeW (Bundles.ckaOpS B0) (corrAllowedChoiceE paper L s0 p0) ≤
      2 * (Bundles.exprSizeW (Bundles.ckaOpS B0) s0 + Bundles.exprSizeW (Bundles.ckaOpS B0) p0) +
        4 * bits L + 200 := by
  cases paper <;> (dsimp only [corrAllowedChoiceE]; rdsl_ub!)

theorem ckaBucketFinishC_cost_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka Spec'} {vpT hsT : Ty S_cka} (L Δ : ℕ) (hΔ : Δ ≤ 4) (tL : Option ℕ) :
    (ckaBucketFinishC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (I' := I') (vpT := vpT) (hsT := hsT) L Δ tL).cost ≤
      240 * L + 2 * bits (tL.getD 0) + 350 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cAuthOKE, CryptoGames.SM.Engine.optNatLit]
    using [cAuthOKE_any_cost_le (O' := OO_cka) L Δ hΔ, optNatLit_cost_le (O' := OO_cka) tL]

theorem ckaBucketFinishC_excessUB_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka Spec'} {vpT hsT : Ty S_cka}
    (B0 : ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ) (L Δ : ℕ) (tL : Option ℕ) :
    compExcessUB (ckaOpC B0) sC qC
      (ckaBucketFinishC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (I' := I') (vpT := vpT) (hsT := hsT) L Δ tL) ≤ 20 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
    using [optNatLit_excessUB (O' := OO_cka) (ckaOpC B0) tL]

theorem ckaBucketFinishC_sizeW_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka Spec'} {vpT hsT : Ty S_cka}
    (B0 : ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ) (L Δ : ℕ) (hΔ : Δ ≤ 4) (tL : Option ℕ) :
    Bundles.compSizeW (Bundles.ckaOpS B0) sS qS
      (ckaBucketFinishC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (I' := I') (vpT := vpT) (hsT := hsT) L Δ tL) ≤
      10 * bits L + 4 * bits (tL.getD 0) + 600 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
    using [hΔb, optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]

theorem bucketHandleC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (H L Δ qep maxSkip C_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hhk : HooksCostBounded hk H) :
    (bucketHandleC paper hk L Δ qep maxSkip cfg).cost ≤
      3 * H + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 8000 := by
  have hrv := @hhk.reveal_le
  rdsl_ub! keeping [CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.vSendC,
      CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.deliverEC,
      CryptoGames.SM.Engine.injectEC, corrAllowedChoiceE, CryptoGames.SM.Engine.cAfterCorrE,
      CryptoGames.SM.Engine.deliverForgeEC]
    using [cEpMgmtE_any_cost_le (O' := OO_cka) Δ qep hΔ, vSendC_any_cost_le hk H hhk,
      cRecordE_any_cost_le (O' := OO_cka) L Δ hΔ, deliverEC_any_cost_le hk H L maxSkip cfg hhk,
      injectEC_anyCfg_cost_le hk H L Δ qep C_inj hΔ cfg hcfg hhk,
      cka! corrAllowedChoiceE_cost_le paper L, cAfterCorrE_cost_le (O' := OO_cka) L, hrv,
      deliverForgeEC_anyCfg_cost_le hk H L Δ qep C_inj hΔ cfg hcfg hhk]

theorem bucketHandleC_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep maxSkip : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) :
    compExcessUB (ckaOpC B0) sC qC (bucketHandleC paper hk L Δ qep maxSkip cfg) ≤
      8 * Ho + Hs + 3 * Hr + 600 * L + 35000 := by
  have hrv := @hhk.reveal_le
  rdsl_ub! keeping [CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.deliverEC,
      CryptoGames.SM.Engine.injectEC, corrAllowedChoiceE, CryptoGames.SM.Engine.deliverForgeEC]
    using [vSendC_excessUB_le hk Ho Hs Hr hhk, deliverEC_any_excessUB_le hk Ho Hs Hr L maxSkip cfg hhk,
      injectEC_anyCfg_excessUB_le hk Ho Hs Hr L Δ qep cfg hcfg hhk,
      cka! corrAllowedChoiceE_excessUB B0 paper L, hrv,
      deliverForgeEC_anyCfg_excessUB_le hk Ho Hs Hr L Δ qep cfg hcfg hhk]

theorem bucketHandleC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep maxSkip S_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      Bundles.exprSizeW (Bundles.ckaOpS B0) (cfg.injectFullE e) ≤
        4 * Bundles.exprSizeW (Bundles.ckaOpS B0) e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) :
    Bundles.compSizeW (Bundles.ckaOpS B0) sS qS (bucketHandleC paper hk L Δ qep maxSkip cfg) ≤
      10 * Ho + 2 * Hs + 4 * Hr + 60 * bits L + 20 * bits qep + 10 * bits maxSkip + 8 * S_inj + 40000 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  have hqep1 := bits_succ_le qep
  have hrv := @hhk.reveal_le
  rdsl_ub! keeping [CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.deliverEC,
      CryptoGames.SM.Engine.injectEC, corrAllowedChoiceE, CryptoGames.SM.Engine.deliverForgeEC]
    using [hΔb, hqep1, vSendC_sizeW_le hk Ho Hs Hr hhk, deliverEC_any_sizeW_le hk Ho Hs Hr L maxSkip cfg hhk,
      injectEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk,
      cka! corrAllowedChoiceE_sizeW_le B0 paper L, hrv,
      deliverForgeEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk]

private theorem bind_ret_bucketInit_costW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opC : O'.Op → ℕ}
    {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) :
    compCostW opC sC qC (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      compCostW opC sC qC c + 10 := by rdsl_ub!

private theorem bind_ret_bucketInit_sizeW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opS : O'.Op → ℕ}
    {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) :
    Bundles.compSizeW opS sS qS (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      Bundles.compSizeW opS sS qS c + 10 := by rdsl_ub!

private theorem hdrEqE_costW_le (B0 : ℕ) {Γ'} (c₁ c₂ : Expr OO_cka Γ' ckaHdrCtT) :
    exprCostW (ckaOpC B0) (CryptoGames.SM.Engine.hdrEqE c₁ c₂) ≤
      exprCostW (ckaOpC B0) c₁ + exprCostW (ckaOpC B0) c₂ + 60 := by rdsl_ub!

private theorem validGuessBucketParPaperE_costW_le (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    exprCostW (ckaOpC B0) (CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprCostW (ckaOpC B0) e + 3 * bits (tL.getD 0) + 120 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
    using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem validGuessBucketParPaperE_sizeW_le (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    Bundles.exprSizeW (Bundles.ckaOpS B0)
      (CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * Bundles.exprSizeW (Bundles.ckaOpS B0) e + (4 * bits (tL.getD 0) + 150) := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
    using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]

private theorem corrAllowedChoiceE_costW_le {vpT : Ty S_cka} (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    exprCostW (ckaOpC B0) (corrAllowedChoiceE paper L s0 p0) ≤
      exprCostW (ckaOpC B0) s0 + exprCostW (ckaOpC B0) p0 + 250 * L + 100 := by
  cases paper
  · exact (CostWEngine.cCorrAllowedE_costW_le (vpT := vpT) B0 L s0 p0).trans (by omega)
  · dsimp only [corrAllowedChoiceE]; rdsl_ub!

private theorem deliverEC_cfg_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L maxSkip : ℕ)
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compCostW (ckaOpC B0) sC qC (CryptoGames.SM.Engine.deliverEC hk L maxSkip cfg es arg) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) arg +
        W_o + W_r + W_cm + 700 * L + bits maxSkip + 40000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.cMustBeCorrectE, CryptoGames.SM.Engine.commitEC,
      CryptoGames.SM.Engine.cChallContainsE]
    using [cka! CostWEngine.cInTransitE_costW_le B0 L, CostWEngine.vRecvC_costW_le hk hhk,
      cka! CostWEngine.cMustBeCorrectE_costW_le B0 L maxSkip, CostWEngine.commitEC_costW_le hk L hhk,
      cka! CostWEngine.cChallContainsE_costW_le B0 L]

private theorem injectEC_cfg_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L qep C_inj : ℕ)
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprCostW (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprCostW (ckaOpC B0) e + C_inj)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compCostW (ckaOpC B0) sC qC (CryptoGames.SM.Engine.injectEC hk L (2 + 1) qep cfg es arg) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) arg +
        W_o + W_r + W_cm + 700 * L + bits qep + C_inj + 8000 := by
  have hbq1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.cTrivialE, CryptoGames.SM.Engine.commitEC]
    using [hbq1, hcfg, cka! CostWEngine.cInTransitE_costW_le B0 L, CostWEngine.vRecvC_costW_le hk hhk,
      cka! CostWEngine.cTrivialE3_costW_le B0 L, CostWEngine.commitEC_costW_le hk L hhk]

private theorem deliverForgeEC_cfg_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L qep C_inj : ℕ)
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprCostW (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprCostW (ckaOpC B0) e + C_inj)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    compCostW (ckaOpC B0) sC qC (CryptoGames.SM.Engine.deliverForgeEC hk L (2 + 1) qep cfg es arg) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) arg +
        W_o + W_r + W_cm + 900 * L + bits qep + C_inj + 10000 := by
  have hbq1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.hdrEqE,
      CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.cTrivialE,
      CryptoGames.SM.Engine.cChallContainsE, CryptoGames.SM.Engine.commitEC]
    using [hbq1, hcfg, cka! CostWEngine.cInTransitE_costW_le B0 L, cka! hdrEqE_costW_le B0,
      CostWEngine.vRecvC_costW_le hk hhk, cka! CostWEngine.cTrivialE3_costW_le B0 L,
      cka! CostWEngine.cChallContainsE_costW_le B0 L, CostWEngine.commitEC_costW_le hk L hhk]

private theorem bucketFinish0C_costW_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    (I' : Iface S_cka Spec') (vpT hsT : Ty S_cka) (B0 : ℕ)
    (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ) (L : ℕ) (tL : Option ℕ) :
    compCostW (ckaOpC B0) sC qC (cka! bucketFinish0C I' vpT hsT L (2 + 1) tL) ≤
      160 * L + bits (tL.getD 0) + 320 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cAuthOKE, CryptoGames.SM.Engine.optNatLit]
    using [cka! CostWEngine.cAuthOKE3_costW_le B0 L,
      CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem bucketFinish0C_sizeW_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    (I' : Iface S_cka Spec') (vpT hsT : Ty S_cka) (B0 : ℕ)
    (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ) (L : ℕ) (tL : Option ℕ) :
    Bundles.compSizeW (Bundles.ckaOpS B0) sS qS
      (cka! bucketFinish0C I' vpT hsT L (2 + 1) tL) ≤
      10 * bits L + 4 * bits (tL.getD 0) + 700 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
    using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]

private theorem bucketHandleC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L qep maxSkip C_inj : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprCostW (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprCostW (ckaOpC B0) e + C_inj)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv) :
    compCostW (ckaOpC B0) sC qC (bucketHandleC paper hk L (2 + 1) qep maxSkip cfg) ≤
      W_o + W_s + W_r + W_cm + W_rv + 7000 * L + 3 * bits qep + bits maxSkip + C_inj + 55000 := by
  have hrv := @hhk.reveal_le
  have h1 : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
  have h2 : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
  rdsl_ub_step! keeping [CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.vSendC,
      CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.deliverEC,
      CryptoGames.SM.Engine.injectEC, corrAllowedChoiceE, CryptoGames.SM.Engine.cAfterCorrE,
      CryptoGames.SM.Engine.deliverForgeEC]
    using [cka! CostWEngine.cEpMgmtE3_costW_le B0 qep, CostWEngine.vSendC_costW_le hk hhk,
      cka! CostWEngine.cRecordE3_costW_le B0 L, deliverEC_cfg_costW_le hk L maxSkip cfg hhk,
      injectEC_cfg_costW_le hk L qep C_inj cfg hcfg hhk, cka! corrAllowedChoiceE_costW_le B0 paper L,
      cka! CostWEngine.cAfterCorrE_costW_le B0 L, hrv,
      deliverForgeEC_cfg_costW_le hk L qep C_inj cfg hcfg hhk]
  simp only [h1, h2, max_le_iff]
  repeat' constructor <;> omega

private theorem bucketHandleC_compCostW_le_fig8AtomicStepBound {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cka (unifSpec + TSpec)} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (q qep : ℕ) (tL : Option ℕ) (par : Bool) (htL : tL.getD 0 ≤ qep + 2)
    {W_o W_s W_r W_cm W_rv : ℕ}
    (hhk : CostWEngine.HooksCostWBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk W_o W_s W_r W_cm W_rv)
    (hSum : W_o + W_s + W_r + W_cm + W_rv ≤ 100 * ((q + 1) * (maxForwardJumps + 1)) + 100 * bits qep + 5000000) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) + 200000 ≤
      fig8AtomicStepBound q qep := by
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have hmfj : maxForwardJumps = 25000 := rfl
  have hbm : bits maxForwardJumps = 15 := by decide
  have hW := bucketHandleC_costW_le paper hk (q + 1) qep maxForwardJumps (3 * bits (tL.getD 0) + 120)
    (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)
    (fun e => cka! validGuessBucketParPaperE_costW_le _ tL par e) hhk
  unfold fig8AtomicStepBound; dsimp only
  generalize (q + 1) * (maxForwardJumps + 1) = Bv at hW hSum ⊢
  generalize (q + 1) * (3 * bits qep + 60) = Lbq at ⊢
  omega

private theorem bucketHandleC_sizeW_le_ratchet {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (q qep : ℕ) (tL : Option ℕ) (par : Bool) (htL : tL.getD 0 ≤ qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) sS qS hk
      (30 * bits (ratchetCostBudget q qep) + 18000) 2000
      (5 * bits (ratchetCostBudget q qep) + 2000)) :
    Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) sS qS
      (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) ≤
      500 * bits (ratchetCostBudget q qep) + 240000 := by
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hS := bucketHandleC_sizeW_le (B0 := (q + 1) * (maxForwardJumps + 1)) (sS := sS) (qS := qS)
    paper hk (30 * bits (ratchetCostBudget q qep) + 18000) 2000
    (5 * bits (ratchetCostBudget q qep) + 2000) (q + 1) (2 + 1) qep maxForwardJumps
    (4 * bits (tL.getD 0) + 150) (by omega)
    (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)
    (fun e => cka! validGuessBucketParPaperE_sizeW_le _ tL par e) hhk
  exact hS.trans (by
    generalize bits (ratchetCostBudget q qep) = bR at hbL hbqep hbm hbtL ⊢
    generalize bits (q + 1) = bL at hbL ⊢; generalize bits qep = bq at hbqep ⊢
    generalize bits maxForwardJumps = bm at hbm ⊢; generalize bits (tL.getD 0) = btL at hbtL ⊢; omega)

private theorem hooksCKABucketParPaperC_costWBounded (B0 B : ℕ) (tL : Option ℕ) (par : Bool) :
    CostWEngine.HooksCostWBounded B0 ckaSampC ckaQueryC
      (ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B 1 (3 + 1) tL par)
      (3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 2000) 380500
      (20 * B0 + 3 * bits B + 2710500) (3 * bits (healEpoch tL) + 2000) 1500 where
  startSend_le h ctx p t γv σ r := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    have htH1 := bits_succ_le (healEpoch tL)
    rdsl_ub_step!; dsimp only [CryptoGames.SM.Construction.Mode.tH]; omega
  startRecv_le h ctx p t γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le h ctx p t ss hdr m pair := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]; rdsl_ub!
  fsRecv_le h ctx p t rs hdr e rec_ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]; rdsl_ub!
  commit_le h ctx p old new := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    have htH1 := bits_succ_le (healEpoch tL)
    rdsl_ub_step!; dsimp only [CryptoGames.SM.Construction.Mode.tH]; omega
  reveal_le h ctx p vp := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]; rdsl_ub!

private theorem hooksCKABucketParPaperC_sizeBounded (B0 B : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksSizeBounded B0 Bundles.ckaSampS Bundles.ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B 1 (3 + 1) tL par)
      (5 * bits (healEpoch tL) + 5 * bits (tL.getD 0) + 6000) 2000
      (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le h ctx p t γv σ r :=
    ((ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).startSend_le h ctx p t γv σ r).trans (by
      dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)
  startRecv_le h ctx p t γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]
  fsSend_le h ctx p t ss hdr m pair := (ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsSend_le h ctx p t ss hdr m pair
  fsRecv_le h ctx p t rs hdr e rec_ := (ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsRecv_le h ctx p t rs hdr e rec_
  commit_le h ctx p old new :=
    ((ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).commit_le h ctx p old new).trans (by
      dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)
  reveal_le h ctx p vp :=
    ((ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).reveal_le h ctx p vp).trans (by
      dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)

private theorem redCKAAuthDFBucketCommon_parts_le (paper : Bool) (B0 q qep : ℕ)
    (tL : Option ℕ) (par : Bool) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (htL : tL.getD 0 ≤ qep + 2) :
    let initC := Comp.bind (Γ := [.unit])
      (ckas! CryptoGames.SM.Construction.initCKAEStateC ⟨true, tL, 0⟩ (.bool false))
      (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))
    let hk := ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B0 1 (3 + 1) tL par
    let finC := cka! bucketFinish0C
      (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
      (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E) (q + 1) (2 + 1) tL
    compCostW (ckaOpC B0) ckaSampC ckaQueryC initC +
      compCostW (ckaOpC B0) ckaSampC ckaQueryC finC + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC ckaQueryC
      (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) + 200000 ≤
      fig8AtomicStepBound q qep := by
  subst hB0; intro initC hk finC
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := CostWEngine.bits_healEpoch_le_getD tL
  constructor
  · have hiC := ckas! initCKAEStateC_cost_le (Γ' := [.unit]) ⟨true, tL, 0⟩ (.bool false)
    have hiE := ckas! initCKAEStateC_excessUB_le ((q + 1) * (maxForwardJumps + 1)) ⟨true, tL, 0⟩ (.bool (Γ := [.unit]) false)
    have hiW : compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC ckaQueryC initC ≤
        (ckas! CryptoGames.SM.Construction.initCKAEStateC (Γ' := [.unit]) ⟨true, tL, 0⟩ (.bool false)).cost +
        compExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC ckaQueryC
          (ckas! CryptoGames.SM.Construction.initCKAEStateC (Γ' := [.unit]) ⟨true, tL, 0⟩ (.bool false)) + 10 :=
      (bind_ret_bucketInit_costW_le _).trans
        (Nat.add_le_add_right (compCostW_le_cost_add_excessUB (O := OO_cka)
          (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC ckaQueryC _) 10)
    have hfW := cka! bucketFinish0C_costW_le
      (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
      (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E)
      ((q + 1) * (maxForwardJumps + 1)) ckaSampC ckaQueryC (q + 1) tL
    simp only [Expr.cost, exprExcessUB_bool, Nat.reduceAdd] at hiC hiE
    unfold fig8AtomicStepBound; dsimp only [initC, finC] at hiC hiE hiW hfW ⊢; omega
  · have hbB := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
    refine bucketHandleC_compCostW_le_fig8AtomicStepBound paper hk q qep tL par htL
      (ckas! hooksCKABucketParPaperC_costWBounded _ _ tL par) ?_
    generalize (q + 1) * (maxForwardJumps + 1) = Bv at hbB ⊢; omega

private theorem redCKAAuthDFBucketCommon_size_le (paper : Bool) (B0 q qep : ℕ)
    (tL : Option ℕ) (par : Bool) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let initC := Comp.bind (Γ := [.unit])
      (ckas! CryptoGames.SM.Construction.initCKAEStateC ⟨true, tL, 0⟩ (.bool false))
      (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))
    let hk := ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B0 1 (3 + 1) tL par
    let finC := cka! bucketFinish0C
      (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
      (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E) (q + 1) (2 + 1) tL
    Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS initC +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS
        (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
          (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS finC + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  subst hB0; intro initC hk finC
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by cases tL <;> (simp [healEpoch] at htL ⊢; try omega))
  have hbB : bits ((q + 1) * (maxForwardJumps + 1)) ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS initC ≤ 9000 := by
    refine (bind_ret_bucketInit_sizeW_le _).trans ?_
    have h0 := ckas! initCKAEStateC_sizeW_le (Γ' := [.unit]) ((q + 1) * (maxForwardJumps + 1)) ⟨true, tL, 0⟩ (.bool false)
    simp only [exprSizeW_bool] at h0; omega
  have hh := bucketHandleC_sizeW_le_ratchet paper hk q qep tL par htL hqep
    ((ckas! hooksCKABucketParPaperC_sizeBounded _ _ tL par).mono
      (by generalize bits (ratchetCostBudget q qep) = bR at hbtH hbtL ⊢; omega) le_rfl
      (by generalize bits (ratchetCostBudget q qep) = bR at hbB ⊢
          generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hbB ⊢; omega))
  have hf := cka! bucketFinish0C_sizeW_le
    (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
    (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E)
    ((q + 1) * (maxForwardJumps + 1)) Bundles.ckaSampS Bundles.ckaQueryS (q + 1) tL
  refine size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) ?_
  dsimp only [finC] at hf ⊢
  generalize bits (ratchetCostBudget q qep) = bR at hi hh hf hbL hbtL ⊢; omega

private theorem redCKAAuthDFBucketProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (htL : tL.getD 0 ≤ qep + 2) :
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFBucketProg (q + 1) B0 1 qep maxForwardJumps tL par
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.init +
      compCostW (ckaOpC B0) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  redCKAAuthDFBucketCommon_parts_le false B0 q qep tL par hB0 htL

private theorem redCKAAuthDFBucketProg_size_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (htL : tL.getD 0 ≤ qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFBucketProg (q + 1) B0 1 qep maxForwardJumps tL par
    Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  redCKAAuthDFBucketCommon_size_le false B0 q qep tL par hB0 htL hqep

theorem redCKAAuthDFPaperBucketProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (htL : tL.getD 0 ≤ qep + 2) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B0 1 qep maxForwardJumps tL par
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.init +
      compCostW (ckaOpC B0) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  redCKAAuthDFBucketCommon_parts_le true B0 q qep tL par hB0 htL

theorem redCKAAuthDFPaperBucketProg_size_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (htL : tL.getD 0 ≤ qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B0 1 qep maxForwardJumps tL par
    Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  redCKAAuthDFBucketCommon_size_le true B0 q qep tL par hB0 htL hqep

private theorem hooksPRNGBucketParPaperC_costWBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :
    CostWEngine.HooksCostWBounded B0 ckaSampC prngQueryC
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketParPaperC L B (3 + 1) qep tL par t)
      (80 * L + 6 * bits (qep + 1) + 12 * bits (healEpoch tL) + 12 * bits (tL.getD 0) + 6 * bits t + 25000)
      380500 (20 * B0 + 3 * bits B + 2710500) 200
      (8 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + 20000) where
  startSend_le h ctx p tE γv σ r := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  startRecv_le h ctx p tE γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le h ctx p tE ss hdr m pair := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  fsRecv_le h ctx p tE rs hdr e rec_ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  commit_le h ctx p old new := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  reveal_le h ctx p vp := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem hooksPRNGBucketParPaperC_sizeBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :
    HooksSizeBounded B0 Bundles.ckaSampS Bundles.ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketParPaperC L B (3 + 1) qep tL par t)
      (bits L + 8 * bits (healEpoch tL) + 5 * bits t + 5 * bits (tL.getD 0) +
        2 * bits (qep + 1) + 17900) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le h ctx p tE γv σ r := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]
  startRecv_le h ctx p tE γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]
  fsSend_le h ctx p tE ss hdr m pair := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  fsRecv_le h ctx p tE rs hdr e rec_ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  commit_le h ctx p old new := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  reveal_le h ctx p vp := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]

private theorem initPRNGBucketHybridEStateC_costW_le (B0 L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) {Γ'}
    (bE : Expr OO_cka Γ' .bool) :
    compCostW (ckaOpC B0) ckaSampC prngQueryC
      (ckas! CryptoGames.SM.Construction.initPRNGBucketHybridEStateC L Δbucket tL par t bE) ≤
      exprCostW (ckaOpC B0) bE + 40 * L + 2 * bits t + 3 * bits Δbucket +
        3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 8000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
    using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem initPRNGBucketHybridEStateC_sizeW_le (B0 L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) {Γ'}
    (bE : Expr OO_cka Γ' .bool) :
    Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS
      (ckas! CryptoGames.SM.Construction.initPRNGBucketHybridEStateC L Δbucket tL par t bE) ≤
      Bundles.exprSizeW (Bundles.ckaOpS B0) bE + bits L + 5 * bits Δbucket + 5 * bits (healEpoch tL) +
        5 * bits (tL.getD 0) + 5 * bits t + 8000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
    using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]

private theorem redPRNGAuthDFBucketHybridProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ qep + 2) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg (q + 1) B0 1 qep maxForwardJumps tL par t
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.init +
      compCostW (ckaOpC B0) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  subst hB0; intro P
  have hqep1 := bits_succ_le qep
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := CostWEngine.bits_healEpoch_le_getD tL
  constructor
  · have hiW : compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC prngQueryC P.init ≤
        40 * (q + 1) + 2 * bits t + 3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 8025 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg,
        CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProgGen]
      refine (bind_ret_bucketInit_costW_le _).trans ?_
      have h0 := ckas! initPRNGBucketHybridEStateC_costW_le ((q + 1) * (maxForwardJumps + 1))
        (q + 1) (3 + 1) tL par t (.bool (Γ := [.unit]) false)
      have hb4 : bits (3 + 1) = 3 := rfl
      simp only [rdsl_costW, hb4] at h0; omega
    have hfW : compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC prngQueryC P.finish ≤
        160 * (q + 1) + bits (tL.getD 0) + 320 :=
      cka! bucketFinish0C_costW_le
        (CryptoGames.PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
        (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))
        (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E)
        ((q + 1) * (maxForwardJumps + 1)) ckaSampC prngQueryC (q + 1) tL
    unfold fig8AtomicStepBound; dsimp only; omega
  · have hbB := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
    refine bucketHandleC_compCostW_le_fig8AtomicStepBound false _ q qep tL par htL
      (ckas! hooksPRNGBucketParPaperC_costWBounded _ (q + 1) _ qep tL par t) ?_
    have hmfj : maxForwardJumps = 25000 := rfl
    have hLB : 2 * (q + 1) ≤ (q + 1) * (maxForwardJumps + 1) := by
      rw [hmfj]; omega
    generalize (q + 1) * (maxForwardJumps + 1) = Bv at hbB hLB ⊢; omega

private theorem redPRNGAuthDFBucketHybridProg_size_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg (q + 1) B0 1 qep maxForwardJumps tL par t
    Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  subst hB0; intro P
  have hqep1 := bits_succ_le qep
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by cases tL <;> (simp [healEpoch] at htL ⊢; try omega))
  have hbB : bits ((q + 1) * (maxForwardJumps + 1)) ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      20 * bits (ratchetCostBudget q qep) + 9000 := by
    refine (bind_ret_bucketInit_sizeW_le _).trans ?_
    have h0 := ckas! initPRNGBucketHybridEStateC_sizeW_le (Γ' := [.unit]) ((q + 1) * (maxForwardJumps + 1)) (q + 1) (3 + 1) tL par t (.bool false)
    have hb4 : bits (3 + 1) = 3 := rfl
    simp only [exprSizeW_bool, hb4] at h0
    generalize bits (ratchetCostBudget q qep) = bR at hbL hbt hbtH hbtL ⊢; omega
  have hh : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      500 * bits (ratchetCostBudget q qep) + 240000 :=
    bucketHandleC_sizeW_le_ratchet false _ q qep tL par htL hqep
      ((ckas! hooksPRNGBucketParPaperC_sizeBounded ((q + 1) * (maxForwardJumps + 1)) (q + 1)
          ((q + 1) * (maxForwardJumps + 1)) qep tL par t).mono
        (by generalize bits (ratchetCostBudget q qep) = bR at hbL hbtH hbt hbtL hbqep hqep1 ⊢; omega) le_rfl
        (by generalize bits (ratchetCostBudget q qep) = bR at hbB ⊢
            generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hbB ⊢; omega))
  have hf : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      10 * bits (q + 1) + 4 * bits (tL.getD 0) + 700 :=
    cka! bucketFinish0C_sizeW_le
      (CryptoGames.PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))
      (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E)
      ((q + 1) * (maxForwardJumps + 1)) Bundles.ckaSampS Bundles.ckaQueryS (q + 1) tL
  refine size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) ?_
  generalize bits (ratchetCostBudget q qep) = bR at hi hh hf hbL hbtL ⊢; omega

section SplitBucketBounds
set_option linter.unusedVariables false

private theorem hooksPRNGBucketSplitPaperC_costWBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) :
    CostWEngine.HooksCostWBounded B0 ckaSampC prngQueryC
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC L B (3 + 1) qep tL par gMain t0)
      (80 * L + 6 * bits (qep + 1) + 12 * bits (healEpoch tL) + 12 * bits (tL.getD 0) + 6 * bits t0 + 25000)
      380500 (20 * B0 + 3 * bits B + 2710500) 200
      (8 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + 20000) where
  startSend_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).startSend_le
  startRecv_le h ctx p tE γv σ tn := by
    cases gMain
    · exact (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).startRecv_le h ctx p tE γv σ tn
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketStartRecvSplitC]
      rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
        using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).fsSend_le
  fsRecv_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).fsRecv_le
  commit_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).commit_le
  reveal_le h ctx p vp := by
    cases gMain
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketRevealSplitC]
      rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
        using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
    · exact (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).reveal_le h ctx p vp

private theorem hooksPRNGBucketSplitPaperC_sizeBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) :
    HooksSizeBounded B0 Bundles.ckaSampS Bundles.ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC L B (3 + 1) qep tL par gMain t0)
      (bits L + 8 * bits (healEpoch tL) + 5 * bits t0 + 5 * bits (tL.getD 0) +
        2 * bits (qep + 1) + 17900) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).startSend_le
  startRecv_le h ctx p tE γv σ tn := by
    cases gMain
    · exact (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).startRecv_le h ctx p tE γv σ tn
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketStartRecvSplitC]
      rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
        using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]
  fsSend_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).fsSend_le
  fsRecv_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).fsRecv_le
  commit_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).commit_le
  reveal_le h ctx p vp := by
    cases gMain
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketRevealSplitC]
      rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
        using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B0) tL]
    · exact (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).reveal_le h ctx p vp

private theorem redPRNGAuthDFPaperBucketSplitProg_handle_costW_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) :
    compCostW (ckaOpC B0) ckaSampC prngQueryC
      (ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qep maxForwardJumps tL par gMain t0).handle ≤
      20 * B0 + 3 * bits B0 + 7100 * (q + 1) + 5 * bits qep + 6 * bits (qep + 1) +
      20 * bits (healEpoch tL) + 25 * bits (tL.getD 0) + 6 * bits t0 + bits maxForwardJumps + 2900000 := by
  have hhk0 := ckas! hooksPRNGBucketSplitPaperC_costWBounded B0 (q + 1) B0 qep tL par gMain t0
  have hrv := @hhk0.reveal_le
  dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC] at hrv
  have hca : ∀ {Γ'} {vpT : Ty S_cka} (g : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT))
      (p : Expr OO_cka Γ' .bool),
      exprCostW (ckaOpC B0) (CryptoGames.SM.Engine.cCorrAllowedPaperE (q + 1) g p) ≤
        exprCostW (ckaOpC B0) g + exprCostW (ckaOpC B0) p + 250 * (q + 1) + 100 :=
    fun g p => cka! corrAllowedChoiceE_costW_le B0 true (q + 1) g p
  have hcfg0 : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      exprCostW (ckaOpC B0) ((CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par).injectFullE e) ≤
        4 * exprCostW (ckaOpC B0) e + (3 * bits (tL.getD 0) + 120) :=
    fun e => cka! validGuessBucketParPaperE_costW_le B0 tL par e
  have h1 : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
  have h2 : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
  dsimp only [CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
    CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen]
  rdsl_ub_step! keeping [CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.vSendC,
      CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.deliverEC,
      CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.cCorrAllowedPaperE,
      CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Construction.prngBucketRevealSplitC,
      CryptoGames.SM.Engine.deliverForgeEC]
    using [cka! CostWEngine.cEpMgmtE3_costW_le B0 qep, CostWEngine.vSendC_costW_le _ hhk0,
      cka! CostWEngine.cRecordE3_costW_le B0 (q + 1),
      deliverEC_cfg_costW_le _ (q + 1) maxForwardJumps
        (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par) hhk0,
      injectEC_cfg_costW_le _ (q + 1) qep _ _ hcfg0 hhk0, hca,
      cka! CostWEngine.cAfterCorrE_costW_le B0 (q + 1), hrv,
      deliverForgeEC_cfg_costW_le _ (q + 1) qep _ _ hcfg0 hhk0]
  simp only [h1, h2, max_le_iff]
  repeat' constructor <;> omega

private theorem redPRNGAuthDFPaperBucketSplitProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht0 : t0 < qep + 2) (htL : tL.getD 0 ≤ qep + 2) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qep maxForwardJumps tL par gMain t0
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.init +
      compCostW (ckaOpC B0) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  subst hB0; intro P
  have hqep1 := bits_succ_le qep
  have ht0_bits := bits_le_bits_qep_add (x := t0) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := CostWEngine.bits_healEpoch_le_getD tL
  constructor
  · have hiW : compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC prngQueryC P.init ≤
        40 * (q + 1) + 2 * bits t0 + 3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 8025 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen]
      refine (bind_ret_bucketInit_costW_le _).trans ?_
      have h0 := ckas! initPRNGBucketHybridEStateC_costW_le ((q + 1) * (maxForwardJumps + 1))
        (q + 1) (3 + 1) tL par t0 (.bool (Γ := [.unit]) false)
      have hb4 : bits (3 + 1) = 3 := rfl
      simp only [rdsl_costW, hb4] at h0; omega
    have hfW : compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC prngQueryC P.finish ≤
        160 * (q + 1) + bits (tL.getD 0) + bits t0 + 400 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen]
      rdsl_ub! keeping [CryptoGames.SM.Engine.cAuthOKE, CryptoGames.SM.Engine.optNatLit]
        using [cka! CostWEngine.cAuthOKE3_costW_le ((q + 1) * (maxForwardJumps + 1)) (q + 1),
          CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC ((q + 1) * (maxForwardJumps + 1))) tL]
    unfold fig8AtomicStepBound; dsimp only; omega
  · have hhW := ckas! redPRNGAuthDFPaperBucketSplitProg_handle_costW_le
      ((q + 1) * (maxForwardJumps + 1)) q qep tL par gMain t0
    change compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC prngQueryC P.handle ≤ _ at hhW
    have hbB := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
    have hmfj : maxForwardJumps = 25000 := rfl
    have hbm : bits maxForwardJumps = 15 := by decide
    unfold fig8AtomicStepBound; dsimp only
    generalize (q + 1) * (maxForwardJumps + 1) = Bv at hhW hbB ⊢
    generalize (q + 1) * (3 * bits qep + 60) = Lbq at ⊢
    omega

private theorem redPRNGAuthDFPaperBucketSplitProg_size_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht0 : t0 < qep + 2) (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qep maxForwardJumps tL par gMain t0
    Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  subst hB0; intro P
  have hqep1 := bits_succ_le qep
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  have hbt0 : bits t0 ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by cases tL <;> (simp [healEpoch] at htL ⊢; try omega))
  have hbB : bits ((q + 1) * (maxForwardJumps + 1)) ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hi : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      20 * bits (ratchetCostBudget q qep) + 9000 := by
    refine (bind_ret_bucketInit_sizeW_le _).trans ?_
    have h0 := ckas! initPRNGBucketHybridEStateC_sizeW_le (Γ' := [.unit]) ((q + 1) * (maxForwardJumps + 1)) (q + 1) (3 + 1) tL par t0 (.bool false)
    have hb4 : bits (3 + 1) = 3 := rfl
    simp only [exprSizeW_bool, hb4] at h0
    generalize bits (ratchetCostBudget q qep) = bR at hbL hbt0 hbtH hbtL ⊢; omega
  have hf : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      18 * bits (ratchetCostBudget q qep) + 700 := by
    have h0 : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
        10 * bits (q + 1) + 4 * bits (tL.getD 0) + 2 * bits t0 + 650 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen]
      rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
        using [optNatLit_sizeW_le (O' := OO_cka) (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) tL]
    generalize bits (ratchetCostBudget q qep) = bR at hbL hbtL hbt0 ⊢; omega
  have hh : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      500 * bits (ratchetCostBudget q qep) + 240000 := by
    have hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) Bundles.ckaSampS Bundles.ckaQueryS
        (ckas! CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (q + 1) ((q + 1) * (maxForwardJumps + 1)) (3 + 1) qep tL par gMain t0)
        (30 * bits (ratchetCostBudget q qep) + 18000) 2000 (5 * bits (ratchetCostBudget q qep) + 2000) :=
      (ckas! hooksPRNGBucketSplitPaperC_sizeBounded ((q + 1) * (maxForwardJumps + 1)) (q + 1)
          ((q + 1) * (maxForwardJumps + 1)) qep tL par gMain t0).mono
        (by generalize bits (ratchetCostBudget q qep) = bR at hbL hbtH hbt0 hbtL hbqep hqep1 ⊢; omega) le_rfl
        (by generalize bits (ratchetCostBudget q qep) = bR at hbB ⊢
            generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hbB ⊢; omega)
    have hrv := @hhk.reveal_le
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC] at hrv
    have hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
        Bundles.exprSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1)))
          ((CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par).injectFullE e) ≤
          4 * Bundles.exprSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) e + (4 * bits (tL.getD 0) + 150) :=
      fun e => cka! validGuessBucketParPaperE_sizeW_le ((q + 1) * (maxForwardJumps + 1)) tL par e
    have hS : Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
        10 * (30 * bits (ratchetCostBudget q qep) + 18000) + 2 * 2000 +
        4 * (5 * bits (ratchetCostBudget q qep) + 2000) +
        60 * bits (q + 1) + 20 * bits qep + 10 * bits maxForwardJumps + 8 * (4 * bits (tL.getD 0) + 150) + 40000 := by
      have hca : ∀ {Γ'} {vpT : Ty S_cka} (g : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT))
          (p : Expr OO_cka Γ' .bool),
          Bundles.exprSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1)))
            (CryptoGames.SM.Engine.cCorrAllowedPaperE (q + 1) g p) ≤
            2 * (Bundles.exprSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) g +
              Bundles.exprSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) p) +
              4 * bits (q + 1) + 200 :=
        fun g p => cka! corrAllowedChoiceE_sizeW_le ((q + 1) * (maxForwardJumps + 1)) true (q + 1) g p
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen]
      rdsl_ub! keeping [CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.vSendC,
          CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.deliverEC,
          CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.cCorrAllowedPaperE,
          CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Construction.prngBucketRevealSplitC,
          CryptoGames.SM.Engine.deliverForgeEC]
        using [hqep1, cka! CostWEngine.cEpMgmtE3_sizeW_le ((q + 1) * (maxForwardJumps + 1)) qep,
          vSendC_sizeW_le _ _ _ _ hhk,
          cka! CostWEngine.cRecordE3_sizeW_le ((q + 1) * (maxForwardJumps + 1)) (q + 1),
          deliverEC_any_sizeW_le _ _ _ _ (q + 1) maxForwardJumps
            (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par) hhk,
          injectEC_anyCfg_sizeW_le _ _ _ _ (q + 1) (2 + 1) qep _ (by omega) _ hcfg hhk, hca,
          cka! CostWEngine.cAfterCorrE_sizeW_le ((q + 1) * (maxForwardJumps + 1)) (q + 1),
          hrv, deliverForgeEC_anyCfg_sizeW_le _ _ _ _ (q + 1) (2 + 1) qep _ (by omega) _ hcfg hhk]
    clear hhk hrv hcfg
    refine hS.trans ?_
    generalize bits (ratchetCostBudget q qep) = bR at hbL hbqep hbm hbtL ⊢
    generalize bits (q + 1) = bL at hbL ⊢; generalize bits qep = bq at hbqep ⊢
    generalize bits maxForwardJumps = bm at hbm ⊢; generalize bits (tL.getD 0) = btL at hbtL ⊢; omega
  refine size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) ?_
  generalize bits (ratchetCostBudget q qep) = bR at hi hh hf ⊢; omega

private theorem bucketSlotEpoch_lt_of_lt (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) {t bound : ℕ}
    (ht : t < bound) :
    CryptoGames.SM.Construction.DeliverForge.bucketSlotEpoch Δbucket tL par t < bound := by
  unfold CryptoGames.SM.Construction.DeliverForge.bucketSlotEpoch
  split_ifs <;> omega

private theorem redPRNGAuthDFPaperBucketPackedProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ qep + 2) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketPackedProg (q + 1) B0 1 qep maxForwardJumps tL par t
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.init +
      compCostW (ckaOpC B0) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  redPRNGAuthDFPaperBucketSplitProg_parts_le B0 q qep tL par
    (CryptoGames.SM.Construction.DeliverForge.bucketSlotIsMain (3 + 1) tL par t)
    (CryptoGames.SM.Construction.DeliverForge.bucketSlotEpoch (3 + 1) tL par t)
    hB0 (bucketSlotEpoch_lt_of_lt (3 + 1) tL par ht) htL

private theorem redPRNGAuthDFPaperBucketPackedProg_size_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketPackedProg (q + 1) B0 1 qep maxForwardJumps tL par t
    Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  redPRNGAuthDFPaperBucketSplitProg_size_le B0 q qep tL par
    (CryptoGames.SM.Construction.DeliverForge.bucketSlotIsMain (3 + 1) tL par t)
    (CryptoGames.SM.Construction.DeliverForge.bucketSlotEpoch (3 + 1) tL par t)
    hB0 (bucketSlotEpoch_lt_of_lt (3 + 1) tL par ht) htL hqep

end SplitBucketBounds

end GenericEngineBounds

/-! ## 4. Concrete `[B8]` `(tL, par)`-Bucket Atomic Programs & `GRedBounded` Certificates -/

section BucketConcreteAtomicProgs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local instance : Inhabited Pt := ⟨0⟩

@[expose] def redCKAAuthDFBucketAtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redCKAAuthDFBucketProg (q + 1) B0 1 qep maxForwardJumps tL par)

@[expose] def redCKAAuthDFPaperBucketAtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg (q + 1) B0 1 qep maxForwardJumps tL par)

@[expose] def redPRNGAuthDFBucketHybridAtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg (q + 1) B0 1 qep maxForwardJumps tL par t)

theorem isActiveBucketEpoch_succ_disjoint (Δbucket : ℕ) (hΔb : 4 ≤ Δbucket := by omega)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ) :
    CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch Δbucket tL par t0 = true →
      CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch Δbucket tL par (t0 + 1) = false :=
  CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch_succ_eq_false hΔb

@[expose] def redPRNGAuthDFPaperBucketSplitAtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qep maxForwardJumps tL par gMain t0)

@[expose] def redPRNGAuthDFPaperBucketPackedAtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketPackedProg (q + 1) B0 1 qep maxForwardJumps tL par t)

@[expose] def redPRNGAuthDFPaperBucketHybridAtomicProg (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let tH : ℕ := healEpoch tL
  if CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t then
    Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
      (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qep maxForwardJumps tL par false t)
  else if decide (tH < t) && CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1) then
    Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
      (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qep maxForwardJumps tL par true (t - 1))
  else
    dummyPrngStage2AtomicProg Dh encPt C ℓ encT idOf lam

theorem redCKAAuthDFBucketAtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFBucketAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redCKAAuthDFBucketAtomicProg]
  exact DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redCKAAuthDFBucketProg_parts_le _ q qep tL par rfl htL)
    (redCKAAuthDFBucketProg_size_le _ q qep tL par rfl htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAAuthDFBucketProg_totalQueries]; omega)

theorem redCKAAuthDFPaperBucketAtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redCKAAuthDFPaperBucketAtomicProg]
  exact DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redCKAAuthDFPaperBucketProg_parts_le _ q qep tL par rfl htL)
    (redCKAAuthDFPaperBucketProg_size_le _ q qep tL par rfl htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg_totalQueries]; omega)

theorem redPRNGAuthDFBucketHybridAtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (ht : t < qep + 2 := by omega) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFBucketHybridAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redPRNGAuthDFBucketHybridAtomicProg]
  exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redPRNGAuthDFBucketHybridProg_parts_le _ q qep tL par t rfl ht htL)
    (redPRNGAuthDFBucketHybridProg_size_le _ q qep tL par t rfl ht htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg_totalQueries]; omega)

theorem redPRNGAuthDFPaperBucketSplitAtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    (ht0 : t0 < qep + 2 := by omega) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFPaperBucketSplitAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par gMain t0)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redPRNGAuthDFPaperBucketSplitAtomicProg]
  exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redPRNGAuthDFPaperBucketSplitProg_parts_le _ q qep tL par gMain t0 rfl ht0 htL)
    (redPRNGAuthDFPaperBucketSplitProg_size_le _ q qep tL par gMain t0 rfl ht0 htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
            CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen_totalQueries]; omega)

theorem redPRNGAuthDFPaperBucketPackedAtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (ht : t < qep + 2 := by omega) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFPaperBucketPackedAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redPRNGAuthDFPaperBucketPackedAtomicProg]
  exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redPRNGAuthDFPaperBucketPackedProg_parts_le _ q qep tL par t rfl ht htL)
    (redPRNGAuthDFPaperBucketPackedProg_size_le _ q qep tL par t rfl ht htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketPackedProg_totalQueries]; omega)

theorem redPRNGAuthDFPaperBucketHybridAtomicProg_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (ht : t < qep + 2 := by omega) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  unfold redPRNGAuthDFPaperBucketHybridAtomicProg
  dsimp only
  split_ifs
  · exact redPRNGAuthDFPaperBucketSplitAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q tL par false t ht htL hqep
  · exact redPRNGAuthDFPaperBucketSplitAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q tL par true (t - 1) (by omega) htL hqep
  · exact dummyPrngStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 + 2 * q)

end BucketConcreteAtomicProgs

end -- public section

end Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
