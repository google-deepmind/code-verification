/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub -- proof-setup: allow-public-import findRevHonestIdxE, kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfRecvArgTH, smRRecvPackEH, wkTop1CompH appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd -- proof-setup: allow-public-import dfRecvHookC appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import scBase, ssHonest appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import fig8DFNatFit60 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import DFChalNatInv appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs -- proof-setup: allow-public-import fig8CapNat appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij -- proof-setup: allow-public-import fig8SmDFWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import RAMWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap, sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 -- proof-setup: allow-public-import sessChalQPred appears in exported signatures
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore

/-!
# #52 DF Receive-Arm `fig8DFNatFit60` Certificate (`SimDelivForgeQPredRecv52`)

**Not trusted** (`Computational/Proofs/` only). Proves `compQFit A (sessChalQPred
(fig8SmDFWireBij ℓ Pt) fig8DFNatFit60)` across the lifted `simDeliverForge` receive pipeline from
`DFChalNatInv qep' s` and `qep' + 2 < 2 ^ 60` alone via `OuterDFSimSuppC`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq orE pGet sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (B BV256 Comp Env Expr Iface Ops PK PlainT PtT SMTagDF Sig Ty Var
  atomicSessionOps atomicSig fig8CtT fig8SmIfaceDF lctT liftRen smQT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp spqrRecvAtomicC
  wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfRecvArgTH smRRecvPackEH wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvInT
  dfRecvNewInT dfRecvSameInT dfStepT fwdAmbCondE fwdAnswerC fwdEvalCKSC fwdEvictC fwdHonestCE
  fwdHookC fwdMkCE fwdOnAcceptC fwdProbeC fwdRecvDispatchC fwdRecvNewC fwdRecvSameC fwdResyncC
  fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  kDecOutT knownSeedBAtomicFastC knownSeedDecryptAtomicFastC lctSaltEqAtomicE lctSaltEqOfLctAtomicE
  parseBodyE parseOutT parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE eLet eMapOpt
  eraseFirstNatC findChainIdxE getChainDE ghostAcceptC listGetDConstE mEpoch mInWinE
  modifyChainAcceptC sOpPure scBase scKept scMk scSent scSetBase scSnaps ssAmb ssChains ssHonest
  ssMir ssMk ssPn ssPq ssSetAmb ssStopped ssUnackA unconsB)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (fig8DFNatFit60)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 DFChalNatInv F8ChalNatBase
  HonestCtNatLt60)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_caseOpt_qFree
  liftSessReC_query_qFree liftSessReC_renameM liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC
  gsupp_withBaseSmp sessReSampFn_support_sub' wireEval_dropSamplePtC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC liftE_of_qFree'
  suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 (compQFit_congr compQFit_renameM
  dropSamplePtC_eq_loc dropSamplePtC_renameM_loc liftSessReC_bind_qpred
  liftSessReC_bind_uncond_qpred liftSessReC_caseOpt_qFree_qpred liftSessReC_ite_qpred_uncond
  liftSessReC_qpred_of_queriesIn_false liftSessReE_qpred noSamp_renameM_loc
  queriesIn_liftCompEmpty_loc reSampC_renameM_loc sessChalQPred)

namespace Computational.Proofs.WordRAM.Session.SimDelivForgeQPredRecv52

/-! ## §1. Structural Rename & DF `compQFit` Combinators -/

section RenameHelpers

private theorem queriesIn_false_renComp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I0 : Iface S0 T} {Γ₁ : List (Ty S0)} {t : Ty S0} (c : Comp O0 I0 Γ₁ t) :
    ∀ {Γ₂ : List (Ty S0)} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u),
      QueriesIn (fun _ => False) c → QueriesIn (fun _ => False) (renComp f c) := by
  induction c with
  | ret _ | sample _ _ => intro _ _ _; exact trivial
  | query _ _ => intro _ _ h; exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro _ _ h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro _ _ h; exact ih _ h

end RenameHelpers

/-! ## §2. DF-Specialized `compQFit`, `QueriesIn`, `qFree`, & `CtNatLt60` Helpers -/

section DFHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private abbrev DFOp := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
private abbrev DFTbl := sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam

private abbrev DFJ {w : ℕ} [BitCodec Pt] [SampleableType Pt] (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)

private abbrev DFQFit {w : ℕ} [BitCodec Pt] [SampleableType Pt] {hw0 : 0 < w}
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt) Γ t)
    (ρ : Env Γ) : Prop :=
  compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) fig8DFNatFit60)
    (liftSessReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ

section DFComb

variable {w : ℕ} [BitCodec Pt] [SampleableType Pt] {hw0 : 0 < w}

private theorem dfRet_qpred {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (e : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ t)
    (ρ : Env Γ) : DFQFit A (.ret e) ρ :=
  liftSessReC_qpred_of_queriesIn_false (fig8SmDFWireBij ℓ Pt) A (.ret e) trivial ρ

private theorem dfQueriesIn_false_qpred {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (cm : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) Γ t)
    (hno : QueriesIn (fun _ => False) cm) (ρ : Env Γ) : DFQFit A cm ρ :=
  liftSessReC_qpred_of_queriesIn_false (fig8SmDFWireBij ℓ Pt) A cm hno ρ

private theorem dfBind_uncond_qpred
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) Γ a}
    {k : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    {ρ : Env Γ} (hc : DFQFit A c ρ) (hk : ∀ x : a.denote, DFQFit A k (.cons x ρ)) :
    DFQFit A (.bind c k) ρ :=
  liftSessReC_bind_uncond_qpred (fig8SmDFWireBij ℓ Pt) hc hk

private theorem dfBind_suppC_qpred
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) Γ a}
    {k : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    {ρ : Env Γ} (hc : DFQFit A c ρ)
    (hk : ∀ x : a.denote, SuppC (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) c ρ x →
      DFQFit A k (.cons x ρ)) :
    DFQFit A (.bind c k) ρ :=
  liftSessReC_bind_qpred (fig8SmDFWireBij ℓ Pt) hc fun x hx =>
    hk x (gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A c ρ hx)

private theorem dfRetBind_eval_qpred
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ a}
    {k : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    (hqf : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e = true)
    {ρ : Env Γ} (hk : ∀ v : a.denote, v = e.eval ρ → DFQFit A k (.cons v ρ)) :
    DFQFit A (.bind (.ret e) k) ρ := by
  refine liftSessReC_bind_qpred (fig8SmDFWireBij ℓ Pt) (dfRet_qpred A e ρ) fun v hv => ?_
  have heq : liftSessReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.ret e) = .ret e :=
    liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e hqf
  rw [heq] at hv; exact hk v (mem_gsupp_pure hv)

private theorem dfIte_qpred_uncond
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {b : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool}
    {c d : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) Γ t}
    {ρ : Env Γ} (hc : DFQFit A c ρ) (hd : DFQFit A d ρ) : DFQFit A (.ite b c d) ρ :=
  liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) hc hd

private theorem dfCaseOpt_qFree_qpred
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt a)}
    {n : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) Γ t}
    {s : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    (hqf : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e = true)
    {ρ : Env Γ} (hn : e.eval ρ = none → DFQFit A n ρ) (hs : ∀ x, e.eval ρ = some x → DFQFit A s (.cons x ρ)) :
    DFQFit A (.caseOpt e n s) ρ :=
  liftSessReC_caseOpt_qFree_qpred (fig8SmDFWireBij ℓ Pt) hqf hn hs

private theorem dfCaseOpt_gsupp_qpred (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt a)}
    {n : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) Γ t}
    {s : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    {ρ : Env Γ} (hn : DFQFit A n ρ)
    (hs : ∀ x : a.denote,
      some x ∈ gsupp (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0) A
        (wireEval (liftSessReE (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e) ρ) →
      DFQFit A s (.cons x ρ)) :
    DFQFit A (.caseOpt e n s) ρ := by
  let Qd := sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) fig8DFNatFit60
  by_cases hq : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e = true
  · refine compQFit_congr (liftSessReC_caseOpt_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e n s hq) ?_
    dsimp only [compQFit]; cases hx : e.eval ρ with
    | none => exact hn
    | some x =>
        refine hs x ?_
        rw [liftSessReE_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e hq]
        dsimp only [wireEval]; rw [hx]; simp [gsupp]
  · have hqf : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e = false :=
      Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    let ln : Comp _ J0 Γ t := liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
      (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) n
    let ls : Comp _ J0 (a :: Γ) t := liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
      (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) s
    have hnsn : noSamp (J := J0) isSamplePt (ln.renameM ξ) = true :=
      (noSamp_renameM_loc isSamplePt ξ ln).trans (noSamp_liftC_df n)
    have hnss : noSamp (J := J0) isSamplePt (ls.renameM (liftRen ξ)) = true :=
      (noSamp_renameM_loc isSamplePt (liftRen ξ) ls).trans (noSamp_liftC_df s)
    have hStep : liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (.caseOpt e n s) =
        .bind (liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
            (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
            (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (.ret e))
          (.caseOpt (.var .zero) (ln.renameM ξ) (ls.renameM (liftRen ξ))) := by
      dsimp only [ln, ls, liftC, Comp.wk1, ξ]; rw [hqf]; rfl
    have heq : liftSessReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.caseOpt e n s) =
        .bind (liftSessReE (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e)
          (.caseOpt (.var .zero)
            ((liftSessReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 n).renameM ξ)
            ((liftSessReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 s).renameM (liftRen ξ))) := by
      dsimp only [liftSessReE, liftSessReC]
      have h1 := dropSamplePtC_eq_loc
        (J := sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        hStep (noSamplePt_liftC (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) _ (.caseOpt e n s))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) _ (.ret e),
          Bool.and_eq_true_iff.mpr ⟨hnsn, hnss⟩⟩)
      rw [h1]; dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1
      · rw [dropSamplePtC_renameM_loc ξ ln (noSamp_liftC_df n) hnsn, reSampC_renameM_loc]
      · rw [dropSamplePtC_renameM_loc (liftRen ξ) ls (noSamp_liftC_df s) hnss, reSampC_renameM_loc]
    refine compQFit_congr heq ⟨liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A e ρ, fun opt hopt => ?_⟩
    dsimp only [compQFit]; cases opt with
    | none => exact (compQFit_renameM A Qd _ ξ ρ (.cons none ρ) (fun _ _ => rfl)).mpr hn
    | some x => exact (compQFit_renameM A Qd _ (liftRen ξ) (.cons x ρ) (.cons x (.cons (some x) ρ)) (fun _ v => by cases v <;> rfl)).mpr (hs x hopt)
where
  noSamp_liftC_df {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (c' : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ' t') :
      noSamp isSamplePt (liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) c') = true :=
    noSamplePt_liftC (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) _ c'

private theorem dfFindB_gsupp_mem
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Kf : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {l : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.list a)}
    {p : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (a :: Γ) .bool}
    (hql : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) l = true)
    {ρ : Env Γ} {v : a.denote}
    (hv : some v ∈ gsupp (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0) A
      (wireEval (liftSessReE (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.findB Kf l p)) ρ)) :
    v ∈ l.eval ρ := by
  have h1 := gsupp_reSampC_subset (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    (fun s x => sessReSampFn_support_sub' hw0 s x) A _ ρ hv
  erw [wireEval_dropSamplePtC] at h1
  have h2 : some v ∈ gsupp (sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) A
      (wireEval (liftE (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (.findB Kf l p)) ρ) :=
    Eq.mp (congrArg (some v ∈ ·)
      (gsupp_withBaseSmp (sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) A _)) h1
  by_cases hqf : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.findB Kf l p) = true
  · rw [liftE_of_qFree' _ _ _ _ _ hqf] at h2
    exact List.mem_of_mem_take (List.mem_of_find?_eq_some (mem_gsupp_pure h2).symm)
  · rw [liftE, guardQ, Bool.eq_false_iff.mpr hqf] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at h2
    obtain ⟨vl, hvl, hfind⟩ := mem_gsupp_bind h2
    rw [liftE_of_qFree' _ _ _ _ l hql] at hvl; cases (mem_gsupp_pure hvl).symm
    exact List.mem_of_mem_take (gsupp_findML_mem (I := sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) A _ ((l.eval ρ).take Kf) v hfind)

private theorem dfQuery_qFree_qpred
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} (g : SMTagDF)
    {e : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ ((fig8SmIfaceDF ℓ Pt).dom g)}
    {ρ : Env Γ} (hqf : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e = true)
    (hg : fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ g (e.eval ρ))) :
    DFQFit A (Comp.query (I := fig8SmIfaceDF ℓ Pt) g e) ρ :=
  compQFit_congr (liftSessReC_query_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 g e hqf) hg

private theorem dfWkTop1_qpred
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) [a] t}
    {x : a.denote} {ρ : Env Γ} (hc : DFQFit A c (.cons x .nil)) :
    DFQFit A (wkTop1CompH c) (.cons x ρ) := by
  dsimp only [wkTop1CompH]
  refine compQFit_congr (liftSessReC_renameM (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ c) ?_
  exact (compQFit_renameM A _ _ _ (.cons x .nil) (.cons x ρ)
    (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr hc

private theorem dfRenSingleton_qpred
    {A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIfaceDF ℓ Pt) [a] t}
    {x : a.denote} {ρ : Env Γ} (hc : DFQFit A c (.cons x .nil)) :
    DFQFit A (renComp singletonWk c) (.cons x ρ) := by
  rw [renComp_eq_renameM singletonWk c]
  refine compQFit_congr (liftSessReC_renameM (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ c) ?_
  exact (compQFit_renameM A _ _ _ (.cons x .nil) (.cons x ρ)
    (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr hc

end DFComb

/-! ### `.query`-Free Certificates for DF Receive Subroutines -/

private theorem queriesIn_false_parseRecvAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface (atomicSig ℓ Pt) T) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (pqE wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)) :
    QueriesIn (fun _ => False) (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' idA idB Bc qBE pqE wE) := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, spqrRecvAtomicC, wk1Comp, QueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, queriesIn_false_renComp _ _ (queriesIn_liftCompEmpty_loc (fun _ => False) _)⟩, trivial⟩

private theorem queriesIn_false_fwdEvalCKSC [SampleableType Pt] (idA idB : IdentityKey) (Lq T Kc B_cap : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (sCE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (simFullT ℓ Pt))
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (cE c'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    QueriesIn (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (fun _ => False)
      (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E) := by
  dsimp only [fwdEvalCKSC, knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC, candFinishIterC, chainSeedIterC, QueriesIn]
  exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem queriesIn_false_fwdOnAcceptC [SampleableType Pt] (qep Lq : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (sE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (simBaseT ℓ Pt))
    (ci?E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt .nat))
    (pkE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PK)
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (isDelE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (tE iE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .nat)
    (mE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)) :
    QueriesIn (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (fun _ => False)
      (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E) := by
  dsimp only [fwdOnAcceptC, modifyChainAcceptC, ghostAcceptC, eraseFirstNatC, QueriesIn]
  exact ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
    ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩

/-! ### `qFree`, `SuppC`, and `CtNatLt60` Value Lemmas -/

private theorem suppC_parseRecvAtomicC_lct_lt60 [SampleableType Pt] {Bc : ℕ} (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool}
    {pqE wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)}
    {ρ : Env Γ} {parsed : (parseOutT ℓ Pt).denote}
    (h : SuppC (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) idA idB Bc qBE pqE wE) ρ (some parsed)) :
    parsed.2.2.2.2.1 < 2 ^ 60 := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, SuppC] at h
  rcases h with ⟨_, -, vb1, -, h1⟩; cases vb1
  · rcases h1 with ⟨_ | sp, -, h2⟩
    · exact nomatch h2
    · rcases h2 with ⟨vb2, -, h3⟩; cases vb2
      · rcases h3 with ⟨_, -, _ | v1, -, h4⟩
        · exact nomatch h4
        · rcases h4 with ⟨vp, hvp, hEq⟩; cases Option.some.inj hEq.symm
          dsimp only [parseBodyE] at hvp
          rcases hvp with ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, hvc, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          rw [suppE_eq_eval_of_qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) _ _ rfl hvc]
          change sp.1.2.2.1.toNat + 1 < 2 ^ 60
          have := sp.1.2.2.1.isLt; have : (2 : ℕ) ^ 32 < 2 ^ 60 := by decide
          omega
      · exact nomatch h3
  · exact nomatch h1

private theorem qFree_fwdHonestCE {Lq : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (simBaseT ℓ Pt)}
    {qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool}
    {wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)}
    (hs : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) sE = true)
    (hq : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qBE = true)
    (hw : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) wE = true) :
    qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fwdHonestCE C K Dh encPt encT decT lam Lq sE qBE wE) = true := by
  dsimp only [fwdHonestCE, eLet, ssHonest, sOpPure, boolEq, Expr.v0, Expr.v1, qFree]
  simp only [hs, hq, hw, Bool.true_and, Bool.and_true]; rfl

private theorem fwdHonestCE_ctNatLt60 {Lq : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (simBaseT ℓ Pt)}
    {qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool}
    {wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)}
    {ρ : Env Γ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc0 : (fwdHonestCE C K Dh encPt encT decT lam Lq sE qBE wE).eval ρ = some c0)
    (hHon : HonestCtNatLt60 (ℓ := ℓ) (Pt := Pt) (sE.eval ρ).2.2.2.2.1) :
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) c0 := by
  dsimp only [fwdHonestCE, eLet, ssHonest, Expr.v0, Expr.eval, Env.get] at hc0
  generalize hfind : List.find? _ _ = fopt at hc0
  cases fopt with
  | none => exact nomatch hc0
  | some wc =>
      dsimp only [] at hc0; injection hc0 with hc0'; rw [← hc0']
      exact hHon wc (List.mem_of_mem_take (List.mem_of_find?_eq_some hfind))

private theorem qFree_fwdMkCE {Γ : List (Ty (atomicSig ℓ Pt))}
    {honestCE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {tE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .nat}
    {T?E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt PtT)}
    {lctE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    (hh : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) honestCE = true)
    (ht : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) tE = true)
    (hT : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T?E = true)
    (hl : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) lctE = true) :
    qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE) = true := by
  dsimp only [fwdMkCE, eLet, lctSaltEqOfLctAtomicE, lctSaltEqAtomicE, sOpPure, Expr.v0, Expr.v1, qFree]
  simp only [hh, ht, hT, hl, Bool.true_and, Bool.and_true]; rfl

private theorem ite_ctNatLt60 {ℓ : ℕ} {Pt : Type} (b : Bool)
    {c1 c2 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote} (h1 : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c1)
    (h2 : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c2) :
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) (if b = true then c1 else c2) := by
  cases b <;> assumption

private theorem fwdMkCE_ctNatLt60 {Γ : List (Ty (atomicSig ℓ Pt))}
    {honestCE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {tE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .nat}
    {T?E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt PtT)}
    {lctE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    {ρ : Env Γ} (hHon : ∀ c0, honestCE.eval ρ = some c0 → CtNatLt60 (ℓ := ℓ) (Pt := Pt) c0)
    (ht : tE.eval ρ < 2 ^ 60) (hlct : (lctE.eval ρ).1 < 2 ^ 60) :
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) ((fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE).eval ρ) := by
  simp only [fwdMkCE, eLet, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  cases hopt : honestCE.eval ρ with
  | none => exact ⟨ht, hlct⟩
  | some c0 => exact ite_ctNatLt60 _ (hHon c0 hopt) ⟨ht, hlct⟩

private theorem qFree_findChainIdxE {Γ : List (Ty (atomicSig ℓ Pt))}
    {csE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.list (ghostChainT ℓ Pt))}
    {rkE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PK}
    (hcs : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) csE = true)
    (hrk : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) rkE = true) :
    qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE) = true := by
  dsimp only [findChainIdxE, eLet, eMapOpt, sOpPure, Expr.v0, Expr.v1, Expr.v2, Expr.v3, qFree]
  simp only [hcs, hrk, Bool.true_and, Bool.and_true]; rfl

private theorem qFree_fwdScAmbE {Γ : List (Ty (atomicSig ℓ Pt))}
    {sCE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (simFullT ℓ Pt)}
    {qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool}
    (hs : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) sCE = true)
    (hq : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qBE = true) :
    qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fwdScAmbE C K Dh encPt encT decT lam sCE qBE) = true := by
  dsimp only [fwdScAmbE, fwdAmbCondE, eLet, orE, mInWinE, sendsInE, mEpoch, anyChainKeyNoneE,
    pGet, scBase, scSetBase, scMk, scKept, scSent, scSnaps, ssMir, ssChains, ssAmb, ssSetAmb,
    ssMk, ssPq, ssPn, ssUnackA, ssHonest, ssStopped, Expr.v0, Expr.v1, qFree]
  simp only [hs, hq, Bool.and_true]

end DFHelpers

section PureNatFit

variable {ℓ : ℕ} {Pt : Type}

private theorem dfNatFit_dl [SampleableType Pt] (qB : Bool) (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) (hc : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) :
    fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ .dl (qB, c)) := by rcases c with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact hc

private theorem dfNatFit_ij [SampleableType Pt] (qB : Bool) (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) (hc : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) :
    fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ .ij (qB, c)) := by rcases c with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact hc

private theorem dfNatFit_df [SampleableType Pt] (qB : Bool) (c1 c2 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hc1 : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c1) (hc2 : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c2) :
    fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ .df (qB, (c1, c2))) := by
  rcases c1 with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; rcases c2 with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact ⟨hc1, hc2⟩

private theorem qFree_listGetDConstE {O' : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      {xs : Expr O' Γ (.list t)} {idx : Expr O' Γ .nat} {defVal : Expr O' Γ t},
      qFree tbl xs = true → qFree tbl idx = true → qFree tbl defVal = true →
      qFree tbl (listGetDConstE fuel xs idx defVal) = true
  | 0, _, _, _, _, _, _, hd => hd
  | fuel + 1, Γ, _, _, _, hxs, hidx, hd => by
      have hrec := qFree_listGetDConstE tbl fuel (t := t)
        (Γ := .prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Γ)
        (xs := .snd .v0) (idx := .sub (.fst (.snd .v1)) (.nat 1)) (defVal := .snd (.snd .v1)) rfl rfl rfl
      dsimp only [Expr.v0, Expr.v1] at hrec
      dsimp only [listGetDConstE, eLet, unconsB, Expr.v0, Expr.v1, qFree]
      simp only [hxs, hidx, hd, hrec, Bool.and_true]

private def unconsStep {α : Type} (x : α) (acc : Option (α × List α)) : Option (α × List α) :=
  match acc with | none => some (x, []) | some p => some (x, p.1 :: p.2)

private theorem foldr_uncons_mem {α : Type} :
    ∀ (l : List α) {hd : α} {tl : List α}, l.foldr unconsStep none = some (hd, tl) →
      hd ∈ l ∧ ∀ y ∈ tl, y ∈ l
  | [], _, _, h => nomatch h
  | x :: xs, hd, tl, h => by
      dsimp only [List.foldr] at h; cases hxs : xs.foldr unconsStep none with
      | none =>
          rw [hxs] at h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          exact ⟨List.mem_cons_self, fun _ hy => nomatch hy⟩
      | some p =>
          rw [hxs] at h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          obtain ⟨hp1, hp2⟩ := foldr_uncons_mem xs hxs
          exact ⟨List.mem_cons_self, fun y hy => List.mem_cons_of_mem x (by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact hp1; exact hp2 y hy'])⟩

private theorem listGetDConstE_mem_or_eq {O' : Ops (atomicSig ℓ Pt)} {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      (xs : Expr O' Γ (.list t)) (idx : Expr O' Γ .nat) (defVal : Expr O' Γ t) (ρ : Env Γ),
      (listGetDConstE fuel xs idx defVal).eval ρ ∈ xs.eval ρ ∨
        (listGetDConstE fuel xs idx defVal).eval ρ = defVal.eval ρ
  | 0, _, _, _, _, _ => Or.inr rfl
  | fuel + 1, Γ, xs, idx, defVal, ρ => by
      let Γ0 := .prod (.list t) (.prod .nat t) :: Γ
      let ρ0 : Env Γ0 := .cons (xs.eval ρ, (idx.eval ρ, defVal.eval ρ)) ρ
      let eqZeroE : Expr O' (.prod t (.list t) :: Γ0) .bool := .eqN (.fst (.snd .v1)) (.nat 0)
      let recE : Expr O' (.prod t (.list t) :: Γ0) t :=
        listGetDConstE fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1))
      have huncEq : (unconsB (O' := O') (t := t) (fuel + 1) (.fst .v0)).eval ρ0 =
          ((xs.eval ρ).take (fuel + 1)).foldr (unconsStep (α := t.denote)) none := by
        dsimp only [unconsB, Expr.v0, Expr.eval, Env.get, unconsStep, ρ0]
        congr 1; funext x acc; cases acc <;> rfl
      have heval : (listGetDConstE (fuel + 1) xs idx defVal).eval ρ =
          match ((xs.eval ρ).take (fuel + 1)).foldr (unconsStep (α := t.denote)) none with
          | none => defVal.eval ρ
          | some ht => if eqZeroE.eval (.cons (t := .prod t (.list t)) ht ρ0) = true then ht.1
              else recE.eval (.cons (t := .prod t (.list t)) ht ρ0) := by
        change (Expr.caseOpt (unconsB (fuel + 1) (.fst .v0)) (.snd (.snd .v0)) (.ite eqZeroE (.fst .v0) recE)).eval ρ0 = _
        dsimp only [Expr.eval]; rw [huncEq]
        cases ((xs.eval ρ).take (fuel + 1)).foldr (unconsStep (α := t.denote)) none <;> rfl
      rw [heval]; cases hunc : ((xs.eval ρ).take (fuel + 1)).foldr (unconsStep (α := t.denote)) none with
      | none => exact Or.inr rfl
      | some ht =>
          rcases ht with ⟨hd, tl⟩
          obtain ⟨hhd, htl⟩ := foldr_uncons_mem ((xs.eval ρ).take (fuel + 1)) hunc
          dsimp only []; cases eqZeroE.eval (.cons (t := .prod t (.list t)) (hd, tl) ρ0)
          · rcases listGetDConstE_mem_or_eq fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1))
                (.snd (.snd .v1)) (.cons (t := .prod t (.list t)) (hd, tl) ρ0) with hmem | heq
            · exact Or.inl (List.mem_of_mem_take (htl _ hmem))
            · exact Or.inr heq
          · exact Or.inl (List.mem_of_mem_take hhd)

private theorem getChainDE_epoch_lt60 {O' : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (csE : Expr O' Γ (.list (ghostChainT ℓ Pt))) (ciE : Expr O' Γ .nat) (ρ : Env Γ)
    (hcs : ∀ g ∈ csE.eval ρ, g.2.1 < 2 ^ 60) : ((getChainDE csE ciE).eval ρ).2.1 < 2 ^ 60 := by
  rcases listGetDConstE_mem_or_eq 5 csE ciE (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) ρ with hmem | heq
  · exact hcs _ hmem
  · change ((listGetDConstE 5 csE ciE (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil)))).eval ρ).2.1 < 2 ^ 60
    rw [heq]; show (0 : ℕ) < 2 ^ 60; omega

end PureNatFit

/-! ### DF Receive Pipeline `fig8DFNatFit60` Walk -/

section Walk

attribute [local irreducible] liftSessReC compQFit sessChalQPred

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}

private theorem fwdProbeC_natFit {Lq : ℕ}
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (c'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (hqQ : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qBE = true)
    (hqC : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) c'E = true)
    (hqEx : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) exE = true)
    (ρ : Env Γ) (hc' : CtNatLt60 (ℓ := ℓ) (Pt := Pt) (c'E.eval ρ))
    (hEx : ∀ c ∈ exE.eval ρ, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) :
    DFQFit A (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE) ρ := by
  dsimp only [fwdProbeC]
  refine dfRetBind_eval_qpred (by dsimp only [qFree]; simp only [hqQ, hqC, hqEx, Bool.true_and]) fun vp hvp => ?_
  have hvpC : vp.2.1 = c'E.eval ρ := congrArg (fun z => z.2.1) hvp
  have hvpEx : vp.2.2 = exE.eval ρ := congrArg (fun z => z.2.2) hvp
  refine dfCaseOpt_gsupp_qpred A (dfRet_qpred A _ _) fun c1 hc1Mem => ?_
  have hc1In : c1 ∈ vp.2.2 := dfFindB_gsupp_mem rfl hc1Mem; rw [hvpEx] at hc1In
  exact dfBind_uncond_qpred
    (dfQuery_qFree_qpred SMTagDF.df rfl (dfNatFit_df vp.1 c1 vp.2.1 (hEx c1 hc1In) (hvpC ▸ hc')))
    (fun _ => dfRet_qpred A _ _)

private theorem fwdResyncC_natFit {qep Lq T : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (dfStepT ℓ Pt))
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (ci?E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt .nat))
    (pkE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PK)
    (pq'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (cE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (rE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt (kDecOutT ℓ Pt)))
    (hqTup : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (.pair stE (.pair qBE (.pair wE (.pair ci?E (.pair pkE (.pair pq'E (.pair cE rE))))))) = true)
    (ρ : Env Γ) (hc0 : CtNatLt60 (ℓ := ℓ) (Pt := Pt) (cE.eval ρ)) :
    DFQFit A (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE) ρ := by
  dsimp only [fwdResyncC]
  refine dfRetBind_eval_qpred hqTup fun vr hvr => ?_
  have hvrC : vr.2.2.2.2.2.2.1 = cE.eval ρ := congrArg (fun z => z.2.2.2.2.2.2.1) hvr
  have hc0Vr : CtNatLt60 (ℓ := ℓ) (Pt := Pt) vr.2.2.2.2.2.2.1 := hvrC ▸ hc0
  refine dfCaseOpt_qFree_qpred rfl (fun _ => dfRet_qpred A _ _) fun _ _ =>
    dfBind_uncond_qpred (dfQuery_qFree_qpred SMTagDF.dl rfl (dfNatFit_dl vr.2.1 _ hc0Vr))
      fun _ => dfQueriesIn_false_qpred A _ (by dsimp only [QueriesIn]; exact ⟨trivial, trivial, queriesIn_false_fwdOnAcceptC _ _ _ _ _ _ _ _ _ _ _ _, trivial⟩) _

private theorem fwdAnswerC_natFit {qep Lq T : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (dfStepT ℓ Pt))
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (isDelE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (ci?E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt .nat))
    (pkE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PK)
    (pq'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (c'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hqTup : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E c'E))))))) = true)
    (ρ : Env Γ) (hc' : CtNatLt60 (ℓ := ℓ) (Pt := Pt) (c'E.eval ρ)) :
    DFQFit A (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) ρ := by
  dsimp only [fwdAnswerC]
  refine dfRetBind_eval_qpred hqTup fun va hva => ?_
  have hc'Va : CtNatLt60 (ℓ := ℓ) (Pt := Pt) va.2.2.2.2.2.2.2 := (congrArg (fun z => z.2.2.2.2.2.2.2) hva) ▸ hc'
  refine dfBind_uncond_qpred
    (dfIte_qpred_uncond (dfQuery_qFree_qpred SMTagDF.dl rfl (dfNatFit_dl va.2.1 _ hc'Va))
      (dfQuery_qFree_qpred SMTagDF.ij rfl (dfNatFit_ij va.2.1 _ hc'Va)))
    fun _ => dfQueriesIn_false_qpred A _ (by dsimp only [QueriesIn]; exact ⟨trivial, trivial, queriesIn_false_fwdOnAcceptC _ _ _ _ _ _ _ _ _ _ _ _, trivial⟩) _

attribute [local irreducible] fwdProbeC fwdResyncC fwdAnswerC

private theorem fwdEvictC_natFit {qep q : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (dfStepT ℓ Pt))
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (isDelE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (pkE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PK)
    (pq'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (c'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hqSt : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) stE = true)
    (hqQ : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qBE = true)
    (hqW : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) wE = true)
    (hqDel : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) isDelE = true)
    (hqPk : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) pkE = true)
    (hqPq : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) pq'E = true)
    (hqC : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) c'E = true)
    (ρ : Env Γ) (hc' : CtNatLt60 (ℓ := ℓ) (Pt := Pt) (c'E.eval ρ))
    (hEx : ∀ c ∈ (stE.eval ρ).2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) :
    DFQFit A (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E) ρ := by
  dsimp only [fwdEvictC]
  refine dfRetBind_eval_qpred (by dsimp only [qFree]; simp only [hqSt, hqQ, hqW, hqDel, hqPk, hqPq, hqC, Bool.true_and]) fun ve hve => ?_
  have hc'Ve : CtNatLt60 (ℓ := ℓ) (Pt := Pt) ve.2.2.2.2.2.2 := (congrArg (fun z => z.2.2.2.2.2.2) hve) ▸ hc'
  have hExVe : ∀ c ∈ ve.1.2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := (congrArg (fun z => z.1.2) hve) ▸ hEx
  exact dfIte_qpred_uncond
    (dfBind_uncond_qpred (fwdProbeC_natFit A _ _ _ rfl rfl rfl (.cons ve ρ) hc'Ve hExVe) fun _ => dfRet_qpred A _ _)
    (fwdAnswerC_natFit idA idB A _ _ _ _ _ _ _ _ rfl (.cons ve ρ) hc'Ve)

private theorem fwdHookC_natFit {qep q : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (dfStepT ℓ Pt))
    (qBE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (wE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (isDelE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (ci?E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt .nat))
    (pkE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PK)
    (pq'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32))
    (honestCE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hqSt : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) stE = true)
    (hqQ : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qBE = true)
    (hqW : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) wE = true)
    (hqDel : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) isDelE = true)
    (hqCi : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ci?E = true)
    (hqPk : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) pkE = true)
    (hqPq : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) pq'E = true)
    (hqHon : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) honestCE = true)
    (hqC : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) c'E = true)
    (ρ : Env Γ) (hHon : ∀ c0, honestCE.eval ρ = some c0 → CtNatLt60 (ℓ := ℓ) (Pt := Pt) c0)
    (hc' : CtNatLt60 (ℓ := ℓ) (Pt := Pt) (c'E.eval ρ))
    (hEx : ∀ c ∈ (stE.eval ρ).2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) :
    DFQFit A (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) ρ := by
  dsimp only [fwdHookC]
  refine dfRetBind_eval_qpred
    (by dsimp only [qFree]; simp only [hqSt, hqQ, hqW, hqDel, hqCi, hqPk, hqPq, hqHon, hqC, Bool.true_and])
    fun vh hvh => ?_
  have hvhHon : vh.2.2.2.2.2.2.2.1 = honestCE.eval ρ := congrArg (fun z => z.2.2.2.2.2.2.2.1) hvh
  have hc'Vh : CtNatLt60 (ℓ := ℓ) (Pt := Pt) vh.2.2.2.2.2.2.2.2 := (congrArg (fun z => z.2.2.2.2.2.2.2.2) hvh) ▸ hc'
  have hExVh : ∀ c ∈ vh.1.2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := (congrArg (fun z => z.1.2) hvh) ▸ hEx
  refine dfCaseOpt_qFree_qpred rfl
    (fun _ => fwdAnswerC_natFit idA idB A _ _ _ _ _ _ _ _ rfl (.cons vh ρ) hc'Vh) fun c0 hc0 => ?_
  refine dfIte_qpred_uncond ?_ (fwdAnswerC_natFit idA idB A _ _ _ _ _ _ _ _ rfl (.cons c0 (.cons vh ρ)) hc'Vh)
  refine dfBind_uncond_qpred (dfQueriesIn_false_qpred A _ (queriesIn_false_fwdEvalCKSC idA idB _ _ _ _ _ _ _ _ _) _) fun r? => ?_
  exact dfCaseOpt_qFree_qpred rfl
    (fun _ => dfBind_uncond_qpred (fwdProbeC_natFit A _ _ _ rfl rfl rfl (.cons r? (.cons c0 (.cons vh ρ))) hc'Vh hExVh) fun _ => dfRet_qpred A _ _)
    (fun r0 _ => fwdResyncC_natFit idA idB A _ _ _ _ _ _ _ _ rfl (.cons r0 (.cons r? (.cons c0 (.cons vh ρ)))) (hHon c0 (hvhHon.symm.trans hc0)))

attribute [local irreducible] fwdEvictC fwdHookC

private theorem fwdRecvNewC_natFit {qep' q : ℕ} (idA idB : IdentityKey) (hqep60 : qep' + 2 < 2 ^ 60)
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (x : (dfRecvNewInT ℓ Pt).denote) (hBase : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep' x.1.1.1)
    (hEx : ∀ c ∈ x.1.2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) (hLct : x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60)
    (hHon : ∀ c0, x.2.2.2.2.2 = some c0 → CtNatLt60 (ℓ := ℓ) (Pt := Pt) c0) :
    DFQFit A (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep' q) (.cons x .nil) := by
  dsimp only [fwdRecvNewC]
  refine dfIte_qpred_uncond (dfRet_qpred A _ _) (dfIte_qpred_uncond (dfRet_qpred A _ _)
    (dfIte_qpred_uncond (dfRet_qpred A _ _) (dfCaseOpt_qFree_qpred rfl (fun _ => dfRet_qpred A _ _) fun t0 _ => ?_)))
  have hEpLe : (if x.2.1 = true then x.1.1.1.1.2.2.1.2 else x.1.1.1.1.2.2.1.1) ≤ qep' + 1 := by
    cases x.2.1
    · exact hBase.1.1
    · exact hBase.1.2
  have hNextLt : (if x.2.1 = true then x.1.1.1.1.2.2.1.2 else x.1.1.1.1.2.2.1.1) + 1 < 2 ^ 60 :=
    lt_of_le_of_lt (Nat.add_le_add_right hEpLe 1) hqep60
  have hqStAmb : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (Expr.pair (Γ := PtT :: [dfRecvNewInT ℓ Pt])
        (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v1)) (.fst (.snd .v1))) (.snd (.fst .v1))) = true := by
    dsimp only [qFree]; rw [qFree_fwdScAmbE rfl rfl]; rfl
  let parsed1 : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (PtT :: [dfRecvNewInT ℓ Pt]) (parseOutT ℓ Pt) := .fst (.snd (.snd (.snd (.snd .v1))))
  have hqMkC : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fwdMkCE (Γ := PtT :: [dfRecvNewInT ℓ Pt]) C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v1)))))
        (.add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1))
        (.some .v0) (.snd (.snd (.snd (.snd parsed1))))) = true := qFree_fwdMkCE rfl rfl rfl rfl
  exact dfIte_qpred_uncond
    (fwdEvictC_natFit idA idB A _ _ _ _ _ _ _ hqStAmb rfl rfl rfl rfl rfl rfl (.cons t0 (.cons x .nil)) ⟨hNextLt, hLct⟩ hEx)
    (fwdHookC_natFit idA idB A _ _ _ _ _ _ _ _ _ hqStAmb rfl rfl rfl rfl rfl rfl rfl hqMkC (.cons t0 (.cons x .nil))
      hHon (fwdMkCE_ctNatLt60 hHon hNextLt hLct) hEx)

private theorem fwdRecvSameC_natFit {qep' q : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (x : (dfRecvSameInT ℓ Pt).denote) (hBase : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep' x.1.1.1)
    (hEx : ∀ c ∈ x.1.2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) (hLct : x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60)
    (hHon : ∀ c0, x.2.2.2.2.2.1 = some c0 → CtNatLt60 (ℓ := ℓ) (Pt := Pt) c0) :
    DFQFit A (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep' q) (.cons x .nil) := by
  dsimp only [fwdRecvSameC]
  refine dfIte_qpred_uncond (dfRet_qpred A _ _) ?_
  let csE : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      [dfRecvSameInT ℓ Pt] (.list (ghostChainT ℓ Pt)) := pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))
  let gE := getChainDE csE (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
  let parsed0 : Expr (DFOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      [dfRecvSameInT ℓ Pt] (parseOutT ℓ Pt) := .fst (.snd (.snd (.snd (.snd .v0))))
  have hqMkC : qFree (DFTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fwdMkCE (Γ := [dfRecvSameInT ℓ Pt]) C K Dh encPt encT decT lam (.fst (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.fst (.snd gE)) (.fst (.snd (.snd (.snd parsed0)))) (.snd (.snd (.snd (.snd parsed0))))) = true :=
    qFree_fwdMkCE rfl (qFree_listGetDConstE _ 5 rfl rfl rfl) rfl rfl
  have hcsLt : ∀ gc ∈ csE.eval (.cons x .nil), gc.2.1 < 2 ^ 60 := by
    let b0 : Bool := x.2.1
    change ∀ gc : (ghostChainT ℓ Pt).denote, gc ∈ (if b0 = true then x.1.1.1.2.2.2.2.2.1.2 else x.1.1.1.2.2.2.2.2.1.1) → gc.2.1 < 2 ^ 60
    cases b0
    · exact hBase.2.2.1
    · exact hBase.2.2.2.1
  exact fwdHookC_natFit idA idB A _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl hqMkC (.cons x .nil)
    hHon (fwdMkCE_ctNatLt60 hHon (getChainDE_epoch_lt60 _ _ (.cons x .nil) hcsLt) hLct) hEx

attribute [local irreducible] fwdRecvNewC fwdRecvSameC parseRecvAtomicC

private theorem dfRecvHookC_natFit {qep' q : ℕ} (idA idB : IdentityKey) (hqep60 : qep' + 2 < 2 ^ 60)
    (A : AnsPred (DFJ (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (st : (dfStepT ℓ Pt).denote) (y : (dfRecvArgTH ℓ Pt).denote)
    (hBase : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep' st.1.1)
    (hEx : ∀ c ∈ st.2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c) :
    DFQFit A (dfRecvHookC C K idA idB Dh encPt encT decT lam qep' q) (.cons (st, y) .nil) := by
  dsimp only [dfRecvHookC, fwdRecvDispatchC]
  refine dfIte_qpred_uncond (dfRet_qpred A _ _) ?_
  refine dfBind_suppC_qpred (dfQueriesIn_false_qpred A _ (queriesIn_false_parseRecvAtomicC _ idA idB (2 ^ 32) _ _ _) _)
    fun parseOpt hSupp => dfCaseOpt_qFree_qpred rfl (fun _ => dfRet_qpred A _ _) fun parsed hpOpt => ?_
  have hpEq : parseOpt = some parsed := hpOpt
  have hLct : parsed.2.2.2.2.1 < 2 ^ 60 := suppC_parseRecvAtomicC_lct_lt60 idA idB (hpEq ▸ hSupp)
  refine dfCaseOpt_qFree_qpred (qFree_findChainIdxE rfl rfl) (fun _ => ?_) (fun ci _ => ?_)
  · refine dfRetBind_eval_qpred (by dsimp only [qFree]; rw [qFree_fwdHonestCE rfl rfl rfl]; rfl) fun vn hvn => ?_
    exact dfRenSingleton_qpred (fwdRecvNewC_natFit idA idB hqep60 A vn
      ((congrArg (fun z => z.1.1) hvn) ▸ hBase) ((congrArg (fun z => z.1.2) hvn) ▸ hEx)
      ((congrArg (fun z => z.2.2.2.2.1.2.2.2.2.1) hvn) ▸ hLct)
      (fun c0 hc0 => fwdHonestCE_ctNatLt60
        (sE := scBase (.fst (.fst .v2))) (qBE := .fst (.snd .v2)) (wE := .fst (.snd (.snd .v2)))
        (ρ := .cons parsed (.cons parseOpt (.cons (st, y) .nil)))
        ((congrArg (fun z => z.2.2.2.2.2) hvn).symm.trans hc0)
        (by dsimp only [scBase, Expr.v2, Expr.eval, Env.get]; exact hBase.2.2.2.2)))
  · refine dfRetBind_eval_qpred (by dsimp only [qFree]; rw [qFree_fwdHonestCE rfl rfl rfl]; rfl) fun vs hvs => ?_
    exact dfRenSingleton_qpred (fwdRecvSameC_natFit idA idB A vs
      ((congrArg (fun z => z.1.1) hvs) ▸ hBase) ((congrArg (fun z => z.1.2) hvs) ▸ hEx)
      ((congrArg (fun z => z.2.2.2.2.1.2.2.2.2.1) hvs) ▸ hLct)
      (fun c0 hc0 => fwdHonestCE_ctNatLt60
        (sE := scBase (.fst (.fst .v3))) (qBE := .fst (.snd .v3)) (wE := .fst (.snd (.snd .v3)))
        (ρ := .cons ci (.cons parsed (.cons parseOpt (.cons (st, y) .nil))))
        ((congrArg (fun z => z.2.2.2.2.2.1) hvs).symm.trans hc0)
        (by dsimp only [scBase, Expr.v3, Expr.eval, Env.get]; exact hBase.2.2.2.2)))

end Walk

/-! ## §3. Exported `#52` DF Receive-Arm `fig8DFNatFit60` Theorems -/

section Exported

attribute [local irreducible] liftSessReC compQFit sessChalQPred dfRecvHookC findRevHonestIdxE kemOnDeliverPostAtomicE

/-- Answer-predicate-parametric `#52` DF receive-arm `fig8DFNatFit60` theorem. -/
theorem dfStepHaltedC_recv_natFit_of_ansPred {ℓ w qep' q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hqep60 : qep' + 2 < 2 ^ 60)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
        (pos_of_ramWordWindow hWin))))
    (s : (dfHaltedT ℓ Pt).denote) (hInv : DFChalNatInv qep' s)
    (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) (y : (dfRecvArgTH ℓ Pt).denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J) A
      (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) fig8DFNatFit60)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (Γ := [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt,
          smQT (ℓ := ℓ) (Pt := Pt)])
        (.bind
          (.ret (findRevHonestIdxE q (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
            (.fst (.var .zero)) (.fst (.snd (.var .zero)))))
          (.bind
            (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
              (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep' q)))
            (.ret
              (.pair (smRRecvPackEH (.fst (.var .zero)))
                (.pair (.snd (.var .zero))
                  (.ite (.snd (.snd (.var (.succ (.succ .zero)))))
                    (kemOnDeliverPostAtomicE q (.fst (.var (.succ (.succ .zero))))
                      (.var (.succ .zero)) (.fst (.var .zero))
                      (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                    (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.cons y (.cons (Sum.inl y) (.cons s (.cons qv .nil)))) := by
  intro hw0 J
  refine dfBind_uncond_qpred (dfRet_qpred A _ _) fun _ =>
    dfBind_uncond_qpred (dfRetBind_eval_qpred rfl fun vy hvy => ?_) fun _ => dfRet_qpred A _ _
  have hvyEq : vy = (s.1, y) := hvy; rw [hvyEq]
  exact dfWkTop1_qpred (dfRecvHookC_natFit idA idB hqep60 A s.1 y hInv.1 hInv.2)

/-- **`#52` DF receive-arm `fig8DFNatFit60` certificate** at `dfChalAnsA_opCap`. -/
theorem dfStepHaltedC_recv_natFit {ℓ w n qep' q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hqep60 : qep' + 2 < 2 ^ 60)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (s : (dfHaltedT ℓ Pt).denote) (hInv : DFChalNatInv qep' s)
    (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) (y : (dfRecvArgTH ℓ Pt).denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    compQFit (I := J) A
      (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) fig8DFNatFit60)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (Γ := [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt,
          smQT (ℓ := ℓ) (Pt := Pt)])
        (.bind
          (.ret (findRevHonestIdxE q (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
            (.fst (.var .zero)) (.fst (.snd (.var .zero)))))
          (.bind
            (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
              (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep' q)))
            (.ret
              (.pair (smRRecvPackEH (.fst (.var .zero)))
                (.pair (.snd (.var .zero))
                  (.ite (.snd (.snd (.var (.succ (.succ .zero)))))
                    (kemOnDeliverPostAtomicE q (.fst (.var (.succ (.succ .zero))))
                      (.var (.succ .zero)) (.fst (.var .zero))
                      (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                    (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.cons y (.cons (Sum.inl y) (.cons s (.cons qv .nil)))) :=
  dfStepHaltedC_recv_natFit_of_ansPred hWin hqep60 C K idA idB Dh encPt encT decT lam _ s hInv qv y

end Exported

end Computational.Proofs.WordRAM.Session.SimDelivForgeQPredRecv52
