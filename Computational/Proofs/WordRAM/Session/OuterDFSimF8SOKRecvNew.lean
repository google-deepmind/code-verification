/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedStepDispatchC, recvHookOfBranchesC, recvNewOfFwdC, kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, smRTFitsTS, outerSessTS appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK -- proof-setup: allow-public-import CryptoQuerySuite appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase -- proof-setup: allow-public-import spqrSiteD1600, outerSessXS, RawSnapsWF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import kemTrackReachShp, smRTFitsTS_of_arms_lt1M appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC, liftSessReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase -- proof-setup: allow-public-import F8QuerySuite, F8Reach appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame -- proof-setup: allow-public-import knownSeedBudget, semFwdHookAtomicC_sessOK, recvSameBranchAtomicC_sessOK appear in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `SessOK` Step Walk for `simFig8` New-Epoch Receive, `recvHookOfBranchesC`, & Halted Receive Arm (`OuterDFSimF8SOKRecvNew`)

**Not trusted.** Completes the `SessOK` verification of the `simFig8` receive handler and halted
receive dispatch arm for `SESS-ODF-1` (`#51`) within `outerSessXS ℓ n q = 940 * n + 2 ^ 20 * ℓ +
2 ^ 42 * (q + 2)` at `spqrSiteD1600`:

* **§1 Subroutine Call Combinators (`wkTop1Comp_sessOK`, `callSub1C_sessOK`) & Crypto Predicate
  Helpers (`injOKAtomicE_sessOK`, `isZeroPtOptAtomicE_sessOK`)**
* **§2 Receive Refusal & New-Chain Guards (`recvRefuseE_sessOK`, `recvNewEvictedE_sessOK`,
  `recvNewSaltEqE_sessOK`, `anyChainKeyNoneE_sessOK`, `mInWinE_sessOK`, `recvNewSCAmbE_sessOK`,
  `recvNewRangeBadE_sessOK`)**
* **§3 New-Epoch Branch & Full `semRecvHookS` Dispatcher (`recvNewOfFwdC_sessOK`,
  `recvHookOfBranchesC_sessOK`)**
* **§4 Halted SPQR Braid-Tracker Delivery Witness (`findRevHonestIdxE_poly_sessOK`,
  `b64Take48ToB32E_sessOK`, `listNthOptB_sessOK`, `kemTrackDeliverAtomicE_sessOK`,
  `kemOnDeliverPostAtomicE_sessOK`)**
* **§5 Halted Receive Dispatch Arm (`extractHaltedRecvOptE_sessOK`, `smRTFitsTS_recv_arm`,
  `simHaltedStepDispatchC_recv_sessOK`, `simHaltedStepDispatchC_recv_opCap_sessOK`)**
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (RecvResult boolEq isSomeE orE otherE pGet senderOfE sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp B BV256 BV512
  Comp Env Expr GhostStT Iface Ops PK PlainT PtT SMTag Sig Ty U32 U64 Var atomicCurveCheckOps
  atomicPureOps atomicSessionOps atomicSig bits e2eSessionCodec fig8CtT fig8SmIface lctT lpubT
  partyToBool recvResultDec recvResultT smQT smQenc smRT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (b64Take48ToB32E
  findRevHonestIdxE kemCoinsT kemOnDeliverPostAtomicE kemSentEntryT kemTrackDeliverAtomicE
  kemTrackT listNthOptB)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (injOKAtomicE isZeroPtOptAtomicE
  lctSaltEqOfLctAtomicE parseOutT parseRecvAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (extractHaltedRecvOptE
  isHaltedSendOrChallE simFig8HaltedRawStepC simHaltedStepDispatchC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT
  sentEntryT simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE eLet eMapOpt
  findChainIdxE mEpoch mInTransitE mInWinE mSafeInjE mWin sOpPure sOpSpqr scBase scKept scMk
  scSent scSetBase scSnaps ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssSetAmb ssStopped
  ssUnackA)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  honestLookupE mkCAtomicE noneOutE recvHookInpT recvHookOfBranchesC recvNewEvictedE
  recvNewInpT recvNewOfFwdC recvNewRangeBadE recvNewSCAmbE recvNewSaltEqE recvOutT recvRefuseE
  recvSameInpT rejOutE wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (recvSameBranchAtomicC
  semFwdHookAtomicC)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bv256
  valFitsW_bytes_of_le valFitsW_u32 valFitsW_u64)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerSessTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  f8CryptoQuerySuite_opCap parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap outerSessXS primAnsShp
  simBaseShp simFullShp simMirShp skCap smRTFitsTS_none spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (isFixedShpTy kemTrackReachShp
  liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK liftSessReE_snd_sessOK liftSessReE_some_sessOK smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_renameM liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (noGrowE noOpE)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (anyChainKeyNoneE_sessOK
  findRevHonestIdxE_poly_sessOK injOKAtomicE_poly_sessOK isZeroPtOptAtomicE_poly_sessOK
  kemOnDeliverPostAtomicE_poly_sessOK mInWinE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (f8QuerySuite_toPolyPrim F8QuerySuite F8Reach f8ReachShp f8ReachShp_mono f8SessQueryCodeAll_opCap_suite liftSessReE_grpOp_f8_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (bytesEq_honest_ioFits
  bytesEq_honest_work_le encode_opt_recvResult_len_le findChainIdxE_sessOK fits_of_le_outerSessXS
  fits_outerSessXS honestFindE_sessOK knownSeedBudget lctSaltEqOfLctAtomicE_sessOK
  len_le_of_sat_bytes32 liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK liftSessReE_and_sessOK
  liftSessReE_anyB_sessOK liftSessReE_caseSum_sessOK liftSessReE_inl_sessOK liftSessReE_not_sessOK
  liftSessReE_orE_sessOK liftSessReE_pureOp_sessOK listCap_mono mInTransitE_sessOK mSafeInjE_sessOK
  mkCE_pred_sessOK natCap_mono noGrow_sessOK qFree_of_noOpE
  recvSameBranchAtomicC_sessOK sat_bv256 sat_bytes32_of_len_le sat_optPt sat_pt768
  sat_simFullShpAmb_of_simFullShp sat_simFullShp_succ_of_simFullShpAmb sat_u32 sat_u64
  semFwdHookAtomicC_sessOK simBaseShpAmb simFullShpAmb wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

section F8RecvNew

private theorem fits64 {w n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw64)

private theorem ng {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hng : noGrowE e = true := by rfl) (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e) Q 0 :=
  noGrow_sessOK e hng hpost

private theorem ngT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hng : noGrowE e = true := by rfl) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e) (fun _ _ => True) 0 :=
  noGrow_sessOK e hng (fun _ _ _ => trivial)

private def f8PostOut (ℓ q j : ℕ) {Pt : Type} [BitCodec Pt] (out : (recvOutT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
    ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.2.2.2

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem wkTop1Comp_sessOK [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (sSig))} {a t : Ty (sSig)} {Pa : a.denote → Prop} {Qa : a.denote → t.denote → Prop}
    {P : Env (a :: Γ) → Prop} {Bc : ℕ}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp I) [a] t}
    (hc : SOKw A WD (fun ρ₀ => Pa (envHd ρ₀)) (liftSessReC C K Dh encPt encT decT lam I hw0 c)
      (fun ρ₀ y => Qa (envHd ρ₀) y) Bc)
    (hP : ∀ ρ, P ρ → Pa (envHd ρ)) :
    SOKw A WD P (liftSessReC C K Dh encPt encT decT lam I hw0 (wkTop1Comp c))
      (fun ρ y => Qa (envHd ρ) y) Bc := by
  dsimp only [wkTop1Comp]; rw [liftSessReC_renameM]
  exact hc.renameM _ fun ρ hp hρ => by
    rcases ρ with (_ | ⟨x, tl⟩)
    refine ⟨.cons x .nil, hP (.cons x tl) hp, ⟨hρ.1, trivial⟩, ?_, fun _ hy => hy⟩
    intro _ v; cases v with | zero => rfl | succ v' => exact nomatch v'

theorem callSub1C_sessOK [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (sSig))} {a t : Ty (sSig)} {P : Env Γ → Prop} {Pa : a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Barg Bc : ℕ}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp I) [a] t}
    {argE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a}
    (harg : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 argE) (fun _ va => Pa va) Barg)
    (hc : SOKw A WD (fun ρ₀ => Pa (envHd ρ₀)) (liftSessReC C K Dh encPt encT decT lam I hw0 c)
      (fun _ y => ∀ ρ, P ρ → Q ρ y) Bc) :
    SOKw A WD P (liftSessReC C K Dh encPt encT decT lam I hw0 (callSub1C c argE))
      Q (Barg + Bc) := by
  dsimp only [callSub1C]; rw [liftSessReC_bind]
  exact SessOK.bind (Qb := Q) harg
    ((wkTop1Comp_sessOK (Γ := Γ) (Qa := fun _ y => ∀ ρ, P ρ → Q ρ y)
      (P := fun ρ₁ : Env (a :: Γ) => P (envTl ρ₁) ∧ Pa (envHd ρ₁)) hc (fun _ hp => hp.2)).conseq
      (fun _ h => h) (fun ρ₁ _ hp₁ hy => hy (envTl ρ₁) hp₁.1) le_rfl)

theorem recvRefuseE_sessOK [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capTag : SMTag → ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (Lq q j W_cap : ℕ) (hLq : Fits w Lq) (hnc3 : Fits w (natCap j + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt)}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)}
    {isDelE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    (hngS : noGrowE sCE = true) (hngQ : noGrowE qBE = true)
    (hngW : noGrowE wE = true) (hngD : noGrowE isDelE = true)
    (hpre : ∀ ρ, P ρ → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sCE.eval ρ).1.1 ∧ (wE.eval ρ).length ≤ W_cap) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (recvRefuseE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) Lq sCE qBE wE isDelE))
      (fun ρ b => b = false → isDelE.eval ρ = true → (wE.eval ρ).length ≤ L_honest ℓ)
      (Lq * (150 * ℓ + 2 ^ 27) + 873 * W_cap + 2 ^ 21) := by
  have hw0 : 0 < w := by omega
  dsimp only [recvRefuseE, eLet]
  have htup := ng (A := A) (qc := qc) (P := P)
    (Q := fun ρ (x : (recvHookInpT ℓ Pt).denote) => x = (sCE.eval ρ, (qBE.eval ρ, (wE.eval ρ, isDelE.eval ρ))) ∧
      SatE (simMirT ℓ Pt) (simMirShp ℓ q j) x.1.1.1 ∧ x.2.2.1.length ≤ W_cap)
    (.pair sCE (.pair qBE (.pair wE isDelE)))
    (by dsimp only [noGrowE]; simp [hngS, hngQ, hngW, hngD])
    (fun ρ hp _ => ⟨rfl, (hpre ρ hp).1, (hpre ρ hp).2⟩)
  let P1 : Env (recvHookInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (envHd ρ₁ = (sCE.eval (envTl ρ₁), (qBE.eval (envTl ρ₁), (wE.eval (envTl ρ₁), isDelE.eval (envTl ρ₁)))) ∧
      SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (envHd ρ₁).1.1.1 ∧ (envHd ρ₁).2.2.1.length ≤ W_cap)
  have hinTrB : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (isSomeE (mInTransitE Lq (ssMir (scBase (.fst .v0))) (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0))))))
      (fun ρ₁ inTr => inTr = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
      (Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20) := by
    dsimp only [isSomeE]
    have hopt := (mInTransitE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ Lq q j W_cap hLq hWio (P := P1)
      (sE := ssMir (scBase (.fst .v0))) (qE := otherE (.fst (.snd .v0))) (wE := .fst (.snd (.snd .v0)))
      (Qw := fun ρ₁ w0 => w0 = (envHd ρ₁).2.2.1)
      (ng (ssMir (scBase (.fst .v0))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.1)
      (ngT (otherE (.fst (.snd .v0))) rfl)
      (ng (.fst (.snd (.snd .v0))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨hp₁.2.2.2, rfl⟩)).conseq
      (B' := Lq * (150 * ℓ + 2 ^ 27))
      (Q' := fun (ρ₁ : Env (recvHookInpT ℓ Pt :: Γ)) res => ∀ r, res = some r → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
      (fun _ h => h) (fun _ _ _ h r hr => by
        obtain ⟨hrSat, _, hwEq, hrEq⟩ := h r hr
        have hlen := len_le_of_sat_bytes32 hrSat.2.2; rw [hrEq, hwEq] at hlen; exact hlen) (by omega)
    exact (liftSessReE_caseOpt_sessOK (t := .bool)
      (Q := fun (ρ₁ : Env (recvHookInpT ℓ Pt :: Γ)) (inTr : Bool) => inTr = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
      hopt (ng (.bool false) rfl (fun _ _ _ h => nomatch h)) (ng (.bool true) rfl (fun _ hp₂ _ _ => hp₂.2))) <~ (by omega)
  let P2 : Env (.bool :: recvHookInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ (envHd ρ₂ = true → (envHd (envTl ρ₂)).2.2.1.length ≤ L_honest ℓ)
  have hleftOr := (liftSessReE_orE_sessOK
    (ngT (A := A) (qc := qc) (P := P2) (orE (ssStopped (scBase (.fst .v1))) (mWin (ssMir (scBase (.fst .v1))))) rfl)
    (ng (A := A) (qc := qc) (P := P2)
      (Q := fun ρ₂ b => b = false → (envHd (envTl ρ₂)).2.2.2 = true → envHd ρ₂ = true)
      (.and (.snd (.snd (.snd .v1))) (.not .v0)) rfl fun ρ₂ _ _ hb hd => by
        rcases ρ₂ with (_ | ⟨inTr, _ | ⟨inp, _⟩⟩)
        change (inp.2.2.2 && !inTr) = false at hb; rw [show inp.2.2.2 = true from hd] at hb
        cases inTr <;> [simp at hb; rfl])).conseq
    (Q' := fun (ρ₂ : Env (.bool :: recvHookInpT ℓ Pt :: Γ)) b => b = false → (envHd (envTl ρ₂)).2.2.2 = true → envHd ρ₂ = true)
    (fun _ h => h) (fun _ _ _ h hb hd => h.elim (fun h1 => by rw [h1.1] at hb; cases hb) (fun h2 => h2.2 hb hd)) le_rfl
  have hmsafe := mSafeInjE_sessOK (A := A) (WD := WD16 hw0 qc) q j hnc3 (P := P2) (sE := ssMir (scBase (.fst .v1)))
    (ng (ssMir (scBase (.fst .v1))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.1)
  have hinj := injOKAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite) W_cap (P := P2)
    (wE := .fst (.snd (.snd .v1)))
    (ng (A := A) (qc := qc) (P := P2) (Q := fun _ (bs : Bytes) => bs.length ≤ W_cap)
      (.fst (.snd (.snd .v1))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2)
  have hrightAnd := (liftSessReE_and_sessOK (ngT (A := A) (qc := qc) (P := P2) (.not (.snd (.snd (.snd .v1)))) rfl)
    (liftSessReE_orE_sessOK (liftSessReE_orE_sessOK (ngT (A := A) (qc := qc) (P := P2) .v0 rfl)
        (liftSessReE_not_sessOK (Q := fun _ _ => True) hmsafe))
      (liftSessReE_not_sessOK (Q := fun _ _ => True) hinj))).conseq (B' := 873 * W_cap + 2 ^ 20)
    (Q' := fun _ _ => True) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hbody2 := (liftSessReE_orE_sessOK hleftOr hrightAnd).conseq (B' := 873 * W_cap + 2 ^ 20)
    (Q' := fun (ρ₂ : Env (.bool :: recvHookInpT ℓ Pt :: Γ)) b =>
      b = false → isDelE.eval (envTl (envTl ρ₂)) = true → (wE.eval (envTl (envTl ρ₂))).length ≤ L_honest ℓ)
    (fun _ h => h) (fun ρ₂ _ hp₂ h hb hd => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨inp, ρ₀⟩⟩)
      have hpEq : inp = (sCE.eval ρ₀, (qBE.eval ρ₀, (wE.eval ρ₀, isDelE.eval ρ₀))) := hp₂.1.2.1
      rcases h with ⟨hbt, _⟩ | ⟨h1, _⟩
      · rw [hbt] at hb; cases hb
      · have hlen := hp₂.2 (h1 rfl (by rw [hpEq]; exact hd)); rw [hpEq] at hlen; exact hlen) (by omega)
  exact (liftSessReE_letE_sessOK (t := .bool)
    (Qb := fun (ρ : Env Γ) b => b = false → isDelE.eval ρ = true → (wE.eval ρ).length ≤ L_honest ℓ)
    htup (liftSessReE_letE_sessOK (t := .bool)
      (Qb := fun (ρ₁ : Env (recvHookInpT ℓ Pt :: Γ)) b =>
        b = false → isDelE.eval (envTl ρ₁) = true → (wE.eval (envTl ρ₁)).length ≤ L_honest ℓ)
      hinTrB hbody2)) <~ (by omega)

theorem recvNewEvictedE_sessOK [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {honestCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {ep1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Bh Bep : ℕ}
    (hhon : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 honestCE) (fun _ _ => True) Bh)
    (hep : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 ep1E) (fun _ _ => True) Bep) :
    SOKw A (WD16 hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (recvNewEvictedE honestCE ep1E))
      (fun _ _ => True) (Bh + Bep) := by
  dsimp only [recvNewEvictedE, eLet]
  exact (liftSessReE_letE_sessOK (t := .bool) (Qb := fun _ _ => True) (liftSessReE_pair_sessOK hhon hep)
    (liftSessReE_caseOpt_sessOK (t := .bool) (Q := fun _ _ => True)
      (ng (.fst .v0) rfl (fun _ _ _ _ _ => trivial))
      (ngT (.bool false) rfl) (ngT (.not (.eqN (.fst (.fst .v0)) (.snd .v1))) rfl))).conseq
    (B' := Bh + Bep) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem recvNewSaltEqE_sessOK [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {honestCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {lctE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (lctT (ℓ := ℓ) (Pt := Pt))} {Bh Bl : ℕ}
    (hhon : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) honestCE) (fun _ _ => True) Bh)
    (hlct : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) lctE) (fun _ _ => True) Bl) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (recvNewSaltEqE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) honestCE lctE))
      (fun _ _ => True) (Bh + Bl + 16000) := by
  dsimp only [recvNewSaltEqE, eLet]
  exact (liftSessReE_letE_sessOK (t := .bool) (Qb := fun _ _ => True) (liftSessReE_pair_sessOK hhon hlct)
    (liftSessReE_caseOpt_sessOK (t := .bool) (Q := fun _ _ => True)
      (ng (.fst .v0) rfl (fun _ _ _ _ _ => trivial))
      (ngT (.bool false) <~ Nat.zero_le 16000)
      ((lctSaltEqOfLctAtomicE_sessOK (A := A) (qc := qc) hw64 hw192 (ngT .v0) (ngT (.snd .v1))) <~T (by omega : 0 + 0 + 16000 ≤ 16000))))
    <~ (by omega)

theorem recvNewSCAmbE_sessOK [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (q j : ℕ) (hncFit : Fits w (natCap (j + 1))) {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt)}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool} {Bs Bq : ℕ}
    (hs : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) sCE)
      (fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2) Bs)
    (hq : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) qBE) (fun _ _ => True) Bq) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (recvNewSCAmbE sCE qBE))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2)
      (Bs + Bq) := by
  have hw0 : 0 < w := by omega
  have h1fit : Fits w 1 := fits64 hw64 (by norm_num)
  have hambStep : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  dsimp only [recvNewSCAmbE, eLet]
  let tTop := Ty.prod (simFullT ℓ Pt) .bool
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ ((SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.2.2.2) ∧ True)
  have hambCond := (liftSessReE_orE_sessOK
    (mInWinE_sessOK (A := A) (WD := WD16 hw0 qc) hw64 (ngT (P := P1) (ssMir (scBase (.fst .v0))) rfl) (ngT (.snd .v0) rfl))
    (liftSessReE_and_sessOK (ngT (A := A) (qc := qc) (P := P1) (.not (.snd .v0)) rfl)
      (anyChainKeyNoneE_sessOK (A := A) (WD := WD16 hw0 qc) hw64 (ngT (P := P1) (pGet (ssChains (scBase (.fst .v0))) (.snd .v0)) rfl)))) <~T le_rfl
  have hinc : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (scSetBase (.fst .v0) (ssSetAmb (scBase (.fst .v0)) (.add (ssAmb (scBase (.fst .v0))) (.nat 1)))))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => le_rfl)
    · rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩)
      have hfit1 : Fits w (sC.1.2.2.2.2.2.2.1 + 1) := fits_mono ((Nat.add_le_add_right hp₁.2.1.1.1.2.2.2.2.2.2.1 1).trans hambStep) hncFit
      dsimp only [scSetBase, ssSetAmb, ssMk, scMk, scBase, scKept, scSent, scSnaps, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, eLet, Expr.v0, exprFitsW, Expr.eval, Env.get]
      exact ⟨⟨trivial, ⟨trivial, trivial, h1fit, hfit1⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    · rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩); have hs0 := hp₁.2.1.1
      have hambLe : sC.1.2.2.2.2.2.2.1 ≤ natCap j := hs0.1.2.2.2.2.2.2.1
      dsimp only [scSetBase, ssSetAmb, ssMk, scMk, scBase, scKept, scSent, scSnaps, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, eLet, Expr.v0, Expr.eval, Env.get]
      exact ⟨⟨⟨hs0.1.1, hs0.1.2.1, hs0.1.2.2.1, hs0.1.2.2.2.1, hs0.1.2.2.2.2.1, hs0.1.2.2.2.2.2.1,
        (Nat.add_le_add_right hambLe 1).trans hambStep, hs0.1.2.2.2.2.2.2.2⟩, hs0.2⟩, hp₁.2.1.2⟩
  exact (liftSessReE_letE_sessOK
    (Qb := fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2)
    (liftSessReE_pair_sessOK hs hq)
    (liftSessReE_ite_sessOK hambCond hinc
      (ng (.fst .v0) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact ⟨sat_simFullShpAmb_of_simFullShp hp₁.2.1.1, hp₁.2.1.2⟩)))
    <~ (by omega)

theorem recvNewRangeBadE_sessOK [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt)}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {iE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat}
    (hngS : noGrowE sCE = true) (hngQ : noGrowE qBE = true) (hngI : noGrowE iE = true) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (recvNewRangeBadE sCE qBE iE))
      (fun _ _ => True) 0 := by
  have hw0 : 0 < w := by omega
  dsimp only [recvNewRangeBadE]
  have hnoI := OuterDFSimF8SOKRecvSame.noOpE_of_noGrowE iE hngI
  have hfitI := OuterDFSimF8SOKRecvSame.exprFitsW_of_noGrowE w sEnc iE hngI
  have hlt1 : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.lt (.nat 25000) (.sub iE (.nat 1)))) (fun _ _ => True) 0 := by
    have hno1 : noOpE (.lt (.nat 25000) (.sub iE (.nat 1))) = true := by dsimp only [noOpE]; simp [hnoI]
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno1)]
    exact SessOK.ret A _ (fun ρ _ _ => ⟨fits64 hw64 (by norm_num), hfitI ρ, fits64 hw64 (by norm_num)⟩) (fun _ _ _ => trivial)
      (fun ρ _ _ => le_of_eq (OuterDFSimF8SOKRecvSame.exprWork_of_noOpE _ _ hno1 ρ))
  have hlt2 : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.not (.lt iE (.nat (2 ^ 32))))) (fun _ _ => True) 0 := by
    have hno2 : noOpE (.not (.lt iE (.nat (2 ^ 32)))) = true := by dsimp only [noOpE]; simp [hnoI]
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno2)]
    exact SessOK.ret A _ (fun ρ _ _ => ⟨hfitI ρ, fits64 hw64 (by norm_num)⟩) (fun _ _ _ => trivial)
      (fun ρ _ _ => le_of_eq (OuterDFSimF8SOKRecvSame.exprWork_of_noOpE _ _ hno2 ρ))
  exact (liftSessReE_orE_sessOK (liftSessReE_orE_sessOK
    (mInWinE_sessOK (A := A) (WD := WD16 hw0 qc) hw64 (ngT (P := P) (ssMir (scBase sCE)) (by dsimp only [ssMir, scBase, noGrowE]; exact hngS)) (ngT qBE hngQ))
    hlt1) hlt2) <~T (by omega)


/-! ## §3. New-Epoch Branch (`recvNewOfFwdC`) & Full `recvHookOfBranchesC` Dispatcher -/


theorem recvNewOfFwdC_sessOK [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
    (L qep B_cap T Kc q j W_cap : ℕ) (hL64 : L + 1 < 2 ^ 64) (hKc64 : Kc < 2 ^ 64) (hB64 : B_cap < 2 ^ 64)
    (hnc62 : natCap j ≤ 2 ^ 62) (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1)) (hB : Fits w B_cap)
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hnc3 : Fits w (natCap (j + 1) + 3))
    (hTSk : T + maxForwardJumps ≤ skCap q) (hBnc : B_cap ≤ natCap (j + 1))
    (hLhLe : L_honest ℓ ≤ W_cap) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {P : Env [recvNewInpT ℓ Pt] → Prop}
    (hP : ∀ ρ₀, P ρ₀ → let x := envHd ρ₀
      SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ W_cap ∧
      (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
      x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (semFwdHookAtomicC idA idB L qep B_cap T Kc .v0)))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.2.2.2)
      (L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        knownSeedBudget ℓ w L Kc + 2 ^ 40 + 2 ^ 22) := by
  have hw0 : 0 < w := by omega
  have h1fit : Fits w 1 := fits64 hw64 (by norm_num)
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hnc1Step : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (Nat.le_add_right _ 3) hnc3
  let postOut : (recvOutT ℓ Pt).denote → Prop := f8PostOut ℓ q j
  let Bbody : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + knownSeedBudget ℓ w L Kc + 2 ^ 40 + 32000
  dsimp only [recvNewOfFwdC]
  have hep1_ok : ∀ {Γ' : List (Ty (sSig))} {P' : Env Γ' → Prop}
      (sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' (simFullT ℓ Pt))
      (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' .bool),
      noGrowE sCE = true → noGrowE qBE = true →
      (∀ ρ', P' ρ' → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sCE.eval ρ').1.1) →
      SOKw A (WD16 hw0 qc) P' (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.add (pGet (mEpoch (ssMir (scBase sCE))) qBE) (.nat 1))) (fun _ ep1 => ep1 ≤ natCap (j + 1)) 0 := by
    intro Γ' P' sCE qBE hngS hngQ hmSat
    have hngP : noGrowE (pGet (mEpoch (ssMir (scBase sCE))) qBE) = true := by
      dsimp only [pGet, mEpoch, ssMir, scBase, eLet, Expr.v0, noGrowE]; simp [hngS, hngQ]
    have hnoAdd : noOpE (.add (pGet (mEpoch (ssMir (scBase sCE))) qBE) (.nat 1)) = true := by
      dsimp only [noOpE]; simp [OuterDFSimF8SOKRecvSame.noOpE_of_noGrowE _ hngP]
    have hepLe : ∀ ρ', P' ρ' → (pGet (mEpoch (ssMir (scBase sCE))) qBE).eval ρ' ≤ natCap j := fun ρ' hp' => by
      have hm := hmSat ρ' hp'
      change (if qBE.eval ρ' = true then (sCE.eval ρ').1.1.2.2.1.2 else (sCE.eval ρ').1.1.2.2.1.1) ≤ natCap j
      by_cases hb : qBE.eval ρ' = true
      · simp only [hb, ↓reduceIte]; exact hm.2.2.1.2
      · simp only [hb]; exact hm.2.2.1.1
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoAdd)]
    exact SessOK.ret A _
      (fun ρ' hp' _ => ⟨OuterDFSimF8SOKRecvSame.exprFitsW_of_noGrowE w sEnc _ hngP ρ', h1fit,
        fits_mono ((Nat.add_le_add_right (hepLe ρ' hp') 1).trans hnc1Step) hncFit⟩)
      (fun ρ' hp' _ => (Nat.add_le_add_right (hepLe ρ' hp') 1).trans hnc1Step)
      (fun ρ' _ _ => le_of_eq (OuterDFSimF8SOKRecvSame.exprWork_of_noOpE _ _ hnoAdd ρ'))
  have hearly : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (orE (.and
            (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v0)))))
              (.add (pGet (mEpoch (ssMir (scBase (.fst .v0)))) (.fst (.snd .v0))) (.nat 1)))
            (recvNewSaltEqE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v0)))))
              (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))))))
          (isZeroPtOptAtomicE (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))))))
      (fun _ _ => True) (2 ^ 21) :=
    (liftSessReE_orE_sessOK (liftSessReE_and_sessOK
      (recvNewEvictedE_sessOK (ngT _) ((hep1_ok (.fst .v0) (.fst (.snd .v0)) rfl rfl
        (fun ρ₀ hp₀ => by have hp := hP ρ₀ hp₀; rcases ρ₀ with (_ | ⟨_, _⟩); exact hp.1.1.1)) <~T le_rfl))
      (recvNewSaltEqE_sessOK (A := A) (qc := qc) hw64 hw192 (ngT _) (ngT _)))
      (isZeroPtOptAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite) (ngT _))) <~T (by norm_num)
  have hrej0 : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (rejOutE (.fst .v0)))
      (fun _ out => postOut out) Bbody :=
    (ng (rejOutE (.fst .v0)) rfl fun ρ₀ hp₀ _ => by
      have hp := hP ρ₀ hp₀; rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp hp.1), hp.2.1⟩) <~ (Nat.zero_le _)
  have hambBind := recvNewSCAmbE_sessOK (A := A) (qc := qc) hw64 q j hncFit
    (ng (P := P) (.fst .v0) rfl fun ρ₀ hp₀ _ => by have hp := hP ρ₀ hp₀; rcases ρ₀ with (_ | ⟨_, _⟩); exact ⟨hp.1, hp.2.1⟩)
    (ngT (.fst (.snd .v0)))
  let P1 : Env (simFullT ℓ Pt :: [recvNewInpT ℓ Pt]) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁) ∧ RawSnapsWF (envHd ρ₁).2.2.2)
  have hrej1 : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (rejOutE .v0))
      (fun _ out => postOut out) Bbody :=
    (ng (rejOutE .v0) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb hp₁.2.1, hp₁.2.2⟩) <~ (Nat.zero_le _)
  let P2 : Env (PtT :: simFullT ℓ Pt :: [recvNewInpT ℓ Pt]) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ True
  have hev2 := recvNewEvictedE_sessOK (ngT (A := A) (qc := qc) (P := P2) (.snd (.snd (.snd (.snd (.snd .v2))))))
    ((hep1_ok (.fst .v2) (.fst (.snd .v2)) rfl rfl (fun ρ₂ hp₂ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact hp.1.1.1)) <~T le_rfl)
  have hevictProbe := (liftSessReE_and_sessOK hev2 (liftSessReE_and_sessOK (ngT (.fst (.snd (.snd (.snd .v2)))))
      (liftSessReE_not_sessOK (Q := fun _ _ => True)
        (mSafeInjE_sessOK (A := A) (WD := WD16 hw0 qc) q j (fits_mono (Nat.add_le_add_right hncLe 3) hnc3) (P := P2)
          (sE := ssMir (scBase .v1)) (ng _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.1.1.1))))) <~T le_rfl
  have hrej2 : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (rejOutE .v1))
      (fun _ out => postOut out) Bbody :=
    (ng (rejOutE .v1) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb hp₂.1.2.1, hp₂.1.2.2⟩) <~ (Nat.zero_le _)
  let Qc2 : Env (PtT :: simFullT ℓ Pt :: [recvNewInpT ℓ Pt]) → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop := fun ρ₂ c' =>
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
    ((envHd (envTl (envTl ρ₂))).2.2.2.1 = true → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')
  have hfb2 := (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK
      (hep1_ok (.fst .v2) (.fst (.snd .v2)) rfl rfl fun ρ₂ hp₂ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact hp.1.1.1)
      (ng (A := A) (qc := qc) (P := P2) (Q := fun _ op => SatE (.opt PtT) (1, 768) op) (.some .v0) rfl (fun _ _ _ => sat_optPt hPt _)))
    (ng (A := A) (qc := qc) (P := P2)
      (Q := fun ρ₂ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd (envTl (envTl ρ₂))).2.2.1.length)
      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))) rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩)
        exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩)).conseq
    (B' := 0) (Q' := Qc2) (fun _ h => h) (fun ρ₂ _ hp₂ ⟨⟨ht1, hT1⟩, hlct1, hlctLen⟩ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨⟨⟨ht1, hT1⟩, hlct1, ⟨sat_bytes32_of_len_le (hlctLen.trans hp.2.2.1), sat_u64 _⟩, sat_bv256 _⟩,
        fun hdel => ⟨⟨ht1, hT1⟩, hlct1, ⟨sat_bytes32_of_len_le (hlctLen.trans (hp.2.2.2.1 hdel)), sat_u64 _⟩, sat_bv256 _⟩⟩) (by omega)
  have hmkC2 : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (mkCAtomicE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v2)))))
          (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1))
          (.some .v0) (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))))) Qc2 16000 :=
    (mkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 Qc2
      (ng (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ₂ hp₂ _ c0 hc0 => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩)
        have hs0 := hp.2.2.2.2.2.2.2 c0 hc0
        have hHF : ∀ nc : ℕ, honestFig8CtShp (Pt := Pt) ℓ nc = wireFig8CtShp (L_honest ℓ) nc := fun _ => rfl
        have hsW : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp (L_honest ℓ) (natCap j)) c0 := hHF _ ▸ hs0
        exact ⟨⟨⟨hsW.1.1.trans hncLe, hsW.1.2⟩, hsW.2.1.trans hncLe,
            ⟨sat_bytes32_of_len_le ((len_le_of_sat_bytes32 hsW.2.2.1.1).trans hLhLe), hsW.2.2.1.2⟩, hsW.2.2.2⟩,
          fun _ => (hHF _).symm ▸ ⟨⟨hsW.1.1.trans hncLe, hsW.1.2⟩, hsW.2.1.trans hncLe, hsW.2.2⟩⟩) hfb2) <~ (by omega)
  have hc'Arg2 := (liftSessReE_ite_sessOK (Q := Qc2) hev2 (hfb2 <~ (Nat.zero_le 16000)) hmkC2).conseq
    (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hhonArg2 : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.ite (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v2)))))
            (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
          .none (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (fun _ opt => ∀ c0, opt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) 0 :=
    (liftSessReE_ite_sessOK (Q := fun _ opt => ∀ c0, opt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
      hev2 (ng .none rfl (fun _ _ _ _ h => nomatch h))
      (ng (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ₂ hp₂ _ c0 hc0 => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact hp.2.2.2.2.2.2.2 c0 hc0)) <~ (by omega)
  have hz2 := fun {t : Ty (sSig)} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ t) (hng : noGrowE e = true) =>
    ng (A := A) (qc := qc) (P := P2) (Q := fun ρ₂ v => v = e.eval ρ₂) e hng (fun _ _ _ => rfl)
  let PaFwd : (fwdHookInpT ℓ Pt).denote → Prop := fun y =>
    SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) y.1 ∧ RawSnapsWF y.1.2.2.2 ∧ y.2.2.1.length ≤ W_cap ∧
    (y.2.2.2.1 = true → SatE (B 32) (honestBytesShp ℓ) y.2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) y.2.2.2.2.2.2.2.2) ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y.2.2.2.2.2.2.1 ∧
    (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2.2.2
  have hfwdInp2 := (liftSessReE_pair_sessOK (hz2 .v1 rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd .v2)) rfl)
      (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd .v2))) rfl)
        (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.snd .v2)))) rfl) (liftSessReE_pair_sessOK (hz2 .none rfl)
            (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))) rfl)
              (liftSessReE_pair_sessOK (hz2 (.fst (.fst (.snd (.snd (.snd (.snd .v2)))))) rfl)
                (liftSessReE_pair_sessOK hhonArg2 hc'Arg2)))))))).conseq
    (B' := 16000) (Q' := fun _ y => PaFwd y) (fun _ h => h)
    (fun ρ₂ _ hp₂ ⟨hsEq, _, hwEq, hdelEq, _, _, hpqEq, hhonSat, hcWire, hcHon⟩ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩)
      dsimp only [P2, P1, envHd, envTl] at hp₂ hp hcHon
      dsimp only [Expr.v1, Expr.v2, Expr.eval, Env.get] at hsEq hwEq hdelEq hpqEq
      dsimp only [PaFwd]; rw [hsEq, hwEq, hdelEq, hpqEq]
      exact ⟨hp₂.1.2.1, hp₂.1.2.2, hp.2.2.1, fun hdel => ⟨sat_bytes32_of_len_le (hp.2.2.2.1 hdel), hcHon hdel⟩, hp.2.2.2.2.1, hhonSat, hcWire⟩) (by omega)
  have hcallFwd := (callSub1C_sessOK (Q := fun _ out => postOut out) hfwdInp2
    ((semFwdHookAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
        L qep B_cap T Kc q j W_cap hL64 hKc64 hB64 hnc62 hL1 hqep hB hTMfjFit hnc3 hTSk hBnc hWio
        (Γ := [fwdHookInpT ℓ Pt]) (P := fun ρf => PaFwd (envHd ρf)) (inpE := .v0)
        (ng .v0 rfl fun ρf hpf _ => by rcases ρf with (_ | ⟨_, _⟩); exact hpf)).conseq (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)).conseq
    (B' := Bbody) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbody]; linarith)
  have hcaseT := (liftSessReC_caseOpt_sessOK (Qe := fun _ opt => ∀ x : Pt, opt = some x → True) (Q := fun _ out => postOut out)
    (ng (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))) rfl (fun _ _ _ _ _ => trivial))
    (hrej1.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (((liftSessReC_ite_sessOK (Q := fun _ out => postOut out) hevictProbe
      (hrej2.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hcallFwd.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le).conseq
      (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le
  have helseEarly := (liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
    (.ret (recvNewSCAmbE (.fst .v0) (.fst (.snd .v0)))) _).symm ▸
    (SessOK.bind (Qb := fun _ out => postOut out) hambBind
      ((liftSessReC_ite_sessOK (Q := fun _ out => postOut out)
        (recvNewRangeBadE_sessOK (A := A) (qc := qc) hw64 (P := P1) (sCE := .fst .v1) (qBE := .fst (.snd .v1))
          (iE := .fst (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))) rfl rfl rfl)
        (hrej1.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (hcaseT.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le)) <~ (Nat.zero_add _).le
  exact (liftSessReC_ite_sessOK (Q := fun _ out => postOut out) hearly
    (hrej0.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (helseEarly.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (by dsimp only [Bbody]; linarith)

end AutoVars

theorem recvHookOfBranchesC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
    (qep q j W_cap : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hqep : Fits w (qep + 1))
    (hLhLe : L_honest ℓ ≤ W_cap) (hWio : Fits w (400 * W_cap + 2 ^ 31)) {P : Env [recvHookInpT ℓ Pt] → Prop}
    (hP : ∀ ρ₀, P ρ₀ → Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧
      RawSnapsWF (envHd ρ₀).1.2.2.2 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.2.2.2)
      (q * (750 * ℓ + 2 ^ 31) + 4117 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        (1650 * W_cap + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) +
        knownSeedBudget ℓ w q (25001 * q + 25000) + 2 ^ 40 + 2 ^ 24) := by
  intro fwdSpec sameSpec newSpec
  have hw0 : 0 < w := by omega
  let Bparse : ℕ := 1650 * W_cap + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27
  let Bkdec : ℕ := knownSeedBudget ℓ w q (25001 * q + 25000)
  have hL64 : q + 1 < 2 ^ 64 := by clear * - hq32; omega
  have hKc64 : 25001 * q + 25000 < 2 ^ 64 := by clear * - hq32; omega
  have hB64 : 2 ^ 32 + q + 2 < 2 ^ 64 := by clear * - hq32; omega
  have hnc62 : natCap j ≤ 2 ^ 62 := by dsimp only [natCap]; linarith
  have hq1Fit : Fits w (q + 1) := fits64 hw64 hL64
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have hBFit : Fits w (2 ^ 32 + q + 2) := fits64 hw64 hB64
  have hTMfjFit : Fits w (50000 * q + maxForwardJumps) := fits64 hw64 (by dsimp only [maxForwardJumps]; clear * - hq32; omega)
  have hnc3 : Fits w (natCap (j + 1) + 3) := fits64 hw64 (by dsimp only [natCap]; linarith)
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have hTSk : 50000 * q + maxForwardJumps ≤ skCap q := by dsimp only [skCap, maxForwardJumps]; omega
  have hBnc : 2 ^ 32 + q + 2 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have h232nc : 2 ^ 32 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by omega) hWio
  let postOut : (recvOutT ℓ Pt).denote → Prop := f8PostOut ℓ q j
  dsimp only [recvHookOfBranchesC]
  have href := recvRefuseE_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite q q j W_cap hqFit hncj3 hW100 (P := P)
    (sCE := .fst .v0) (qBE := .fst (.snd .v0)) (wE := .fst (.snd (.snd .v0))) (isDelE := .snd (.snd (.snd .v0)))
    rfl rfl rfl rfl (fun ρ₀ hp₀ => by have hp := hP ρ₀ hp₀; rcases ρ₀ with (_ | ⟨_, _⟩); exact ⟨hp.1.1.1, hp.2.2⟩)
  let Belse : ℕ := q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bparse + Bkdec + 2 ^ 40 + 2 ^ 23
  have hnoneOut : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (noneOutE (.fst .v0))) (fun _ out => postOut out) Belse :=
    (ng (noneOutE (.fst .v0)) rfl fun ρ₀ hp₀ _ => by
      have hp := hP ρ₀ hp₀; rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp hp.1), hp.2.1⟩) <~ (Nat.zero_le _)
  let Pref : Env [recvHookInpT ℓ Pt] → Prop := fun ρ₀ => P ρ₀ ∧ ((envHd ρ₀).2.2.2 = true → (envHd ρ₀).2.2.1.length ≤ L_honest ℓ)
  have hparseCall := (parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hWio A qc hCrypto idA idB (2 ^ 32) (by norm_num)
    (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
    (ngT (P := Pref) (.fst (.snd .v0)) rfl)
    (ng (P := Pref) (Q := fun _ (pq : Bytes) => pq.length ≤ 3600000) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) rfl fun ρ₀ hp₀ _ => by
      have hp := hP ρ₀ hp₀.1; rcases ρ₀ with (_ | ⟨x, _⟩)
      refine pq_len_le_3600000_of_sat_pqShp (Pt := Pt) hℓ _ ?_
      change Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
        (if x.2.1 = true then x.1.1.2.1.2 else x.1.1.2.1.1)
      by_cases hb : x.2.1 = true
      · simp only [hb, ↓reduceIte]; exact hp.1.1.2.1.2
      · simp only [hb]; exact hp.1.1.2.1.1)
    (ng (P := Pref) (Q := fun (ρ₀ : Env [recvHookInpT ℓ Pt]) (w0 : Bytes) => w0.length ≤ W_cap ∧ w0 = (envHd ρ₀).2.2.1) (.fst (.snd (.snd .v0))) rfl fun ρ₀ hp₀ _ => by
      have hp := hP ρ₀ hp₀.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact ⟨hp.2.2, rfl⟩)).conseq
    (Q' := fun (ρ₀ : Env [recvHookInpT ℓ Pt]) y => ∀ parsed, y = some parsed →
      Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
      parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd ρ₀).2.2.1.length)
    (fun _ h => h) (fun ρ₀ _ _ hy parsed hparsed => by
      rcases ρ₀ with (_ | ⟨_, _⟩); have hp := hy parsed hparsed
      rcases hp.2.2.2.2.2 with ⟨_, rfl, hlen8, _⟩
      exact ⟨hp.2.1, hp.2.2.2.2.1, le_trans (Nat.le_add_right _ 8) hlen8⟩) (by simp only [Nat.zero_add]; exact le_rfl)
  let P1 : Env (.opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₁ =>
    Pref (envTl ρ₁) ∧ ∀ parsed, envHd ρ₁ = some parsed →
      Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
      parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd (envTl ρ₁)).2.2.1.length
  let BafterParse : ℕ := q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 40 + 2 ^ 22 + 2 ^ 21
  have hparseNone : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (rejOutE (.fst .v1))) (fun _ out => postOut out) BafterParse :=
    (ng (rejOutE (.fst .v1)) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, ρ₀⟩); have hp := hP ρ₀ hp₁.1.1; rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp hp.1), hp.2.1⟩) <~ (Nat.zero_le _)
  let P2 : Env (parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ (Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₂).1 ∧
      (envHd ρ₂).2.2.2.2.1 ≤ 2 ^ 32 ∧ (envHd ρ₂).2.2.2.2.2.1.1.length ≤ (envHd (envTl (envTl ρ₂))).2.2.1.length)
  have hhonLkp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (honestLookupE C K Dh encPt encT decT lam q (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2)))))
      (fun _ res => ∀ c0, res = some c0 → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
      (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) :=
    (honestFindE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := P2)
      (ng (.fst .v2) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact hp.1)
      (ngT (.fst (.snd .v2)))
      (ng (.fst (.snd (.snd .v2))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hp := hP ρ₀ hp₂.1.1.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact hp.2.2)) <~ (by omega)
  let P3 : Env (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₃ =>
    P2 (envTl ρ₃) ∧ ∀ c0, envHd ρ₃ = some c0 → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0
  have hfindCi := (findChainIdxE_sessOK (A := A) (qc := qc) hw64 hw192 (P := P3)
    (csE := pGet (ssChains (scBase (.fst .v3))) (.fst (.snd .v3))) (rkE := .fst (.snd (.snd .v1)))
    (ngT _) (ngT _)).conseq (B' := 2 ^ 20) (Q' := fun _ opt => ∀ x : ℕ, opt = some x → True) (fun _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega)
  let Bbranch : ℕ := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 40 + 2 ^ 22
  let PaNew : (recvNewInpT ℓ Pt).denote → Prop := fun x =>
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ W_cap ∧
    (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧ Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
    x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
    (∀ c0, x.2.2.2.2.2 = some c0 → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
  have hcallNew := (callSub1C_sessOK (Q := fun _ out => postOut out)
    (ng (P := P3) (Q := fun _ x => PaNew x)
      (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3))) (.pair (.snd (.snd (.snd .v3))) (.pair .v1 .v0))))) rfl
      fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, ρ₀⟩⟩⟩); have hp := hP ρ₀ hp₃.1.1.1.1; rcases ρ₀ with (_ | ⟨_, _⟩)
        exact ⟨hp.1, hp.2.1, hp.2.2, hp₃.1.1.1.2, hp₃.1.2.1, hp₃.1.2.2.1.trans h232nc, hp₃.1.2.2.2, hp₃.2⟩)
    ((recvNewOfFwdC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
      q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) q j W_cap
      hL64 hKc64 hB64 hnc62 hq1Fit hqep hBFit hTMfjFit hnc3 hTSk hBnc hLhLe hWio
      (P := fun ρn => PaNew (envHd ρn)) (fun _ h => h)).conseq (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)).conseq
    (B' := Bbranch) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbranch]; linarith)
  let P4 : Env (.nat :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₄ => P3 (envTl ρ₄) ∧ True
  let PaSame : (recvSameInpT ℓ Pt).denote → Prop := fun x =>
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ W_cap ∧
    (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧ Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
    x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
    (∀ c0, x.2.2.2.2.2.1 = some c0 → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
  have hcallSame := (callSub1C_sessOK (Q := fun _ out => postOut out)
    (ng (P := P4) (Q := fun _ x => PaSame x)
      (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
        (.pair (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
          (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))
            (.pair (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))) (.pair .v2 (.pair .v1 .v0)))))) rfl
      fun ρ₄ hp₄ _ => by
        rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ₀⟩⟩⟩⟩); have hp := hP ρ₀ hp₄.1.1.1.1.1; rcases ρ₀ with (_ | ⟨_, _⟩)
        exact ⟨hp.1, hp.2.1, hp.2.2, hp₄.1.1.1.1.2, hp₄.1.1.2.1, hp₄.1.1.2.2.1.trans h232nc, hp₄.1.1.2.2.2, hp₄.1.2⟩)
    ((recvSameBranchAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
      q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) q j W_cap
      hL64 hKc64 hB64 hnc62 hq1Fit hqep hBFit hTMfjFit hnc3 hTSk hBnc hLhLe hWio
      (Γ := [recvSameInpT ℓ Pt]) (P := fun ρs => PaSame (envHd ρs)) (inpE := .v0)
      (ng .v0 rfl fun ρs hps _ => by rcases ρs with (_ | ⟨_, _⟩); exact hps)).conseq (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)).conseq
    (B' := Bbranch) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbranch]; linarith)
  have hqSum : q * (150 * ℓ + 2 ^ 27) + q * (450 * ℓ + 2 ^ 30) = q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) := by ring
  have hparseSome := ((liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
    (.ret (honestLookupE C K Dh encPt encT decT lam q (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))) _).symm ▸
    (SessOK.bind (Qb := fun _ out => postOut out) hhonLkp
      (liftSessReC_caseOpt_sessOK (Qe := fun _ opt => ∀ x : ℕ, opt = some x → True) (Q := fun _ out => postOut out)
        hfindCi (hcallNew.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (hcallSame.conseq (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl)))).conseq
    (B' := BafterParse) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbranch, BafterParse]; linarith)
  have helseRef := ((liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
    (parseRecvAtomicC (fig8SmIface ℓ Pt) idA idB (2 ^ 32) (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))) _).symm ▸
    (SessOK.bind (Qb := fun _ out => postOut out) hparseCall
      (liftSessReC_caseOpt_sessOK (a := parseOutT ℓ Pt)
        (Qe := fun (ρ₁ : Env (.opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt])) (opt : (Ty.opt (parseOutT ℓ Pt)).denote) =>
          ∀ parsed : (parseOutT ℓ Pt).denote, opt = some parsed →
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
          parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd (envTl ρ₁)).2.2.1.length)
        (Q := fun _ out => postOut out)
        (ng (P := P1) .v0 rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2)
        (hparseNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (hparseSome.conseq (fun ρ₂ ⟨hp₁, hq⟩ => ⟨hp₁, hq (envHd ρ₂) rfl⟩) (fun _ _ _ h => h) le_rfl)))).conseq
    (B' := Belse) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [BafterParse, Belse, Bparse]; linarith)
  have hqTotal : q * (150 * ℓ + 2 ^ 27) + q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) ≤ q * (750 * ℓ + 2 ^ 31) := by
    rw [show q * (150 * ℓ + 2 ^ 27) + q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) = q * (150 * ℓ + 2 ^ 27 + (600 * ℓ + 2 ^ 30 + 2 ^ 27)) by ring]
    exact Nat.mul_le_mul_left q (by linarith)
  exact (liftSessReC_ite_sessOK (Q := fun _ out => postOut out) href
    (hnoneOut.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (helseRef.conseq (fun ρ₀ ⟨hp, hnot⟩ => ⟨hp, by rcases ρ₀ with (_ | ⟨_, _⟩); exact hnot rfl⟩) (fun _ _ _ h => h) le_rfl))
    <~ (by dsimp only [Belse, Bparse, Bkdec]; linarith)

theorem extractHaltedRecvOptE_sessOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt)))
      (fun _ opt => ∀ x : Bool × Bytes × Bool, opt = some x → x.2.1.length ≤ L_inj ℓ n) 0 :=
  ng _ rfl fun ρ hp _ x hx => by
    have hq := hP ρ hp; rcases ρ with (_ | ⟨_, _ | ⟨_, _⟩⟩); dsimp only [envHd, envTl, e2eSessionCodec] at hq; subst hq
    dsimp only [Q_sess] at hQ
    rcases inp with ((((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _)
    · cases hx
    · cases hx
    · dsimp only [extractHaltedRecvOptE, smQenc, Expr.v0, Expr.eval, Env.get] at hx; injection hx with hx'; rw [← hx']
      change c.length ≤ L_inj ℓ n
      have hQ' : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
      have hcEnc : (BitCodec.encode c).length ≤ (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length := by
        simp only [List.length_cons, List.length_append]; omega
      have hbv := bv8List_encode_length c; dsimp only [L_inj]; omega
    · dsimp only [extractHaltedRecvOptE, smQenc, Expr.v0, Expr.eval, Env.get] at hx; injection hx with hx'; rw [← hx']
      change c.length ≤ L_inj ℓ n
      have hQ' : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
      have hcEnc : (BitCodec.encode c).length ≤ (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length := by
        simp only [List.length_cons, List.length_append]; omega
      have hbv := bv8List_encode_length c; dsimp only [L_inj]; omega
    · cases hx

theorem smRTFitsTS_recv_arm {ℓ q j : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (inp : (SessG ℓ).Domain)
    (rr? : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrr : Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?) :
    smRTFitsTS ℓ Pt (outerSessTS ℓ) inp (none, (rr?, none)) :=
  smRTFitsTS_of_arms_lt1M hℓ inp (none, (rr?, none))
    (le_trans (by decide : 1 ≤ 2 ^ 17) (Nat.le_add_left _ _))
    (encode_opt_recvResult_len_le (by dsimp only [natCap]; linarith) rr? hrr) (by show (1 : ℕ) ≤ 2 ^ 25 + 8; decide)

theorem simHaltedStepDispatchC_recv_sessOK {ℓ w n qep q k : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapDlIj : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
    (inp : (SessG ℓ).Domain) {P0 : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP0 : ∀ ρ, P0 ρ → F8Reach ℓ q k (envHd ρ)) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    let recvHookC := recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ₁ : Env (.prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) =>
        P0 (envTl ρ₁) ∧ (envHd ρ₁).2.1.length ≤ L_inj ℓ n)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.bind (.ret (.ite (.snd (.snd .v0))
              (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))) .none))
          (.bind (callSub1C recvHookC (.pair (.fst .v2) .v1)) (.ret (.pair (.pair .none (.pair (.fst .v0) .none))
                (.pair (.snd .v0) (kemOnDeliverPostAtomicE q (.fst .v2) .v1 (.fst .v0) (.snd .v3))))))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro fwdSpec sameSpec newSpec recvHookC
  have hw0 : 0 < w := by omega
  let j := q - k
  have hjLt : j < q := by omega
  have hjMono : j + 1 ≤ q - (k - 1) := by omega
  let Bparse : ℕ := 1650 * L_inj ℓ n + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27
  let Bkdec : ℕ := knownSeedBudget ℓ w q (25001 * q + 25000)
  have hCryptoBudget : Bparse + Bkdec ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2) := by
    dsimp only [Bparse, Bkdec, knownSeedBudget, L_honest]
    have hw1 : q * (3 * w + 2 ^ 37) ≤ q * (3 * 192 + 2 ^ 37) := Nat.mul_le_mul_left q (by omega)
    have hw2 : (25001 * q + 25000 + 1) * (w + 2 ^ 20) ≤ (25001 * q + 25001) * (192 + 2 ^ 20) := Nat.mul_le_mul (by omega) (by omega)
    linarith
  have hq1Fit : Fits w (q + 1) := fits64 hw64 (by clear * - hq32; omega)
  have hWio : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS (qep := qep) hw64 hℓ hW (by
    dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
  have hW100 : Fits w (100 * L_inj ℓ n + 2 ^ 30) := fits_mono (by omega) hWio
  let P1 : Env (.prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ (envHd ρ₁).2.1.length ≤ L_inj ℓ n
  rw [liftSessReC_bind, liftSessReC_bind]
  have hjOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.ite (.snd (.snd .v0))
          (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))) .none))
      (fun _ _ => True) (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) :=
    (liftSessReE_ite_sessOK (Q := fun _ _ => True) (ngT (.snd (.snd .v0)))
      (findRevHonestIdxE_poly_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j (L_inj ℓ n) hq1Fit hW100 (P := P1)
        (honestE := ssHonest (scBase (.fst .v1))) (qBE := .fst .v0) (wE := .fst (.snd .v0)) rfl rfl rfl
        (fun ρ₁ hp₁ => by rcases ρ₁ with (_ | ⟨_, ρ₀⟩); have hR := hP0 ρ₀ hp₁.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact ⟨hR.1.1.1.2.2.2.2.1, hp₁.2⟩))
      (ngT .none <~ Nat.zero_le _)) <~ (Nat.zero_add _).le
  let P2 : Env (.opt .nat :: .prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ True
  let PaHook : (recvHookInpT ℓ Pt).denote → Prop := fun x =>
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ L_inj ℓ n
  have hcallHook := (callSub1C_sessOK (Q := fun _ out => f8PostOut ℓ q j out)
    (ng (P := P2) (Q := fun _ x => PaHook x) (.pair (.fst .v2) .v1) rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); have hR := hP0 ρ₀ hp₂.1.1; rcases ρ₀ with (_ | ⟨_, _⟩); exact ⟨hR.1.1, hR.2, hp₂.1.2⟩)
    ((recvHookOfBranchesC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
      qep q j (L_inj ℓ n) hq32 hjLt hqep (Nat.le_add_left _ _) hWio (P := fun ρh => PaHook (envHd ρh)) (fun _ h => h)).conseq
      (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)) <~ (Nat.zero_add _).le
  let P3 : Env (recvOutT ℓ Pt :: .opt .nat :: .prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) → Prop :=
    fun ρ₃ => P2 (envTl ρ₃) ∧ f8PostOut ℓ q j (envHd ρ₃)
  have hkemPost := (kemOnDeliverPostAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    q q j hq1Fit (P := P3) (qBE := .fst .v2) (jOptE := .v1) (rrOptE := .fst .v0) (trE := .snd .v3)
    (ngT _) (ngT _) (ngT _) (ng _ rfl fun ρ₃ hp₃ _ => by
      have hR := hP0 (envTl (envTl (envTl ρ₃))) hp₃.1.1.1
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact hR.1.2)) <~ (by omega : 0 + 0 + 0 + 0 + 2 ^ 34 ≤ 2 ^ 34)
  let tStepOut := Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)
  have hretPack := (liftSessReE_pair_sessOK
    (ng (P := P3) (Q := fun _ v1 => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v1) (.pair .none (.pair (.fst .v0) .none)) rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨out, _⟩); exact smRTFitsTS_recv_arm hℓ hq32 hjLt inp out.1 hp₃.2.1)
    (liftSessReE_pair_sessOK
      (ng (P := P3) (Q := fun _ sC' => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧ RawSnapsWF sC'.2.2.2) (.snd .v0) rfl fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _⟩); exact ⟨hp₃.2.2.1, hp₃.2.2.2⟩) hkemPost)).conseq
    (B' := 2 ^ 34) (Q' := fun _ (v : tStepOut.denote) => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
    (fun _ h => h) (fun _ _ _ ⟨hsmR, ⟨hsC, hwf⟩, htr⟩ =>
      ⟨⟨sat_mono (aEnc ℓ Pt) (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt))
          (f8ReachShp ℓ q (j + 1)) (f8ReachShp ℓ q (q - (k - 1))) _ (f8ReachShp_mono hjMono) ⟨hsC, htr⟩, hwf⟩, hsmR⟩) (by omega)
  have hchalMax : max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) ≤ 136 * n + 3264 * ℓ + 2 ^ 32 := by
    rw [max_le_iff]; dsimp only [f8TightChalWeight]; clear * - hCapDlIj hw192; omega
  have hqLin : q * (150 * ℓ + 2 ^ 27) + q * (750 * ℓ + 2 ^ 31) ≤ 2 ^ 32 * q := by
    rw [show q * (150 * ℓ + 2 ^ 27) + q * (750 * ℓ + 2 ^ 31) = q * (150 * ℓ + 2 ^ 27 + (750 * ℓ + 2 ^ 31)) by ring]
    exact (Nat.mul_le_mul_left q (by clear * - hℓ; omega : 150 * ℓ + 2 ^ 27 + (750 * ℓ + 2 ^ 31) ≤ 2 ^ 32)).trans (by rw [Nat.mul_comm])
  exact (SessOK.bind (Qb := fun _ (v : tStepOut.denote) => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
    hjOpt (SessOK.bind (Qb := fun _ (v : tStepOut.denote) => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      hcallHook hretPack)) <~
    (by
      dsimp only [Bparse, Bkdec, L_inj, L_honest, outerSessXS] at hCryptoBudget ⊢
      have := Nat.mul_div_le n 9; linarith)

/-- Concrete `(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)` specialization of
`simHaltedStepDispatchC_recv_sessOK` with **zero** query-suite hypotheses. -/
theorem simHaltedStepDispatchC_recv_opCap_sessOK {ℓ w n qep q k : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapDlIj : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (inp : (SessG ℓ).Domain) {P0 : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP0 : ∀ ρ, P0 ρ → F8Reach ℓ q k (envHd ρ)) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    let recvHookC := recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp
    SessOK
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (spqrSiteD1600 (w := w) (by omega)
        (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (by omega) (sessOpAnsCap ℓ) capTag fig8CapNat))
      (fun ρ₁ : Env (.prod .bool (.prod (B 32) .bool) ::
          [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) =>
        P0 (envTl ρ₁) ∧ (envHd ρ₁).2.1.length ≤ L_inj ℓ n)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by
              omega) (.bind (.ret (.ite (.snd (.snd .v0))
              (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0)))
              .none))
          (.bind (callSub1C recvHookC (.pair (.fst .v2) .v1)) (.ret (.pair (.pair .none (.pair (.fst .v0) .none))
                (.pair (.snd .v0) (kemOnDeliverPostAtomicE q (.fst .v2) .v1 (.fst .v0) (.snd .v3))))))))
      (fun _ (v : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)).denote) =>
        F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) :=
  simHaltedStepDispatchC_recv_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hW hqep idA idB capTag
    hcapTag hCapDlIj
    (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
    (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (by omega) (sessOpAnsCap ℓ) capTag fig8CapNat)
    (f8SessQueryCodeAll_opCap_suite (by omega) hw192 capTag)
    (f8CryptoQuerySuite_opCap C K Dh encPt encT decT lam (by omega) capTag) inp hP0



end F8RecvNew

abbrev findRevHonestIdxE_sessOK := @AutoSessOuterdfSimRecv.findRevHonestIdxE_poly_sessOK

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
