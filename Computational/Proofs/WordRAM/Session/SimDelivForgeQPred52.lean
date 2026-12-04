/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfStepHaltedC, dfRecvArgTH appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd -- proof-setup: allow-public-import dfRecvHookC appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost -- proof-setup: allow-public-import dfRecvInT, dfRecvOutT appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess -- proof-setup: allow-public-import sessTblL appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import sessFig8DFQPred, fig8DFNatFit60, sessSendMaxF8, sessQueryMaxF8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DFChalNatInvStep -- proof-setup: allow-public-import DFQa, dfExtra appear in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import CtNatLt60, DFChalNatInv, F8ChalNatBase appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs -- proof-setup: allow-public-import fig8CapNat appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij -- proof-setup: allow-public-import fig8SmDFWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, RAMWordWindow, liftSessReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeDF appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA -- proof-setup: allow-public-import SuppCA appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap, sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 -- proof-setup: allow-public-import sessChalQPred appears in exported signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM -- proof-setup: allow-public-import sessionWireMin, sessionRAMTimeMax appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.DFChalNatInvRecv
import Computational.Proofs.WordRAM.Session.DFChalNatInvSendCorr
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted
import Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF
import Computational.Proofs.WordRAM.Session.SimDelivForgeQPredRecv52

/-!
# `#52` `hStepQPred` and `DFChalNatInv` Step Assembly (`SimDelivForgeQPred52`)

**Not trusted** (`Computational/Proofs/` only).

Assembles `#52` (`SimDeliverForge`) per-step `compQFit` for
`sessChalQPred (fig8SmDFWireBij ℓ Pt) (sessFig8DFQPred ℓ n)` and `DFChalNatInv` preservation across
`liftSessReC … (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)`:

* Combines `OuterDFSimQPredDF.dfStepHaltedC_compQFit_minQep` (giving `≤ sessQueryMaxF8 ℓ n` on all
  challenger tags) with a tag-refining predicate `dfSendFitAndNatFit ℓ` (`≤ sessSendMaxF8 ℓ` on
  `.tr`/`.ch`, `fig8DFNatFit60` on all tags) via `OuterDFSimQPredDF.compQFit_and`.
* Splits `dfSendFitAndNatFit ℓ` across the three dispatcher arms via
  `OuterDFSimQPredDF.compQFit_liftSessReC_caseSum2`:
  - **Send arm**: discharged unconditionally via `OuterDFSimQFitDFSendHalted.dfStepHaltedC_send_qfitN`
    at `N := sessSendMaxF8 ℓ` + static `QueriesIn (· ∈ {.tr, .ch})`.
  - **Recv arm**: static `QueriesIn (· ∉ {.tr, .ch})` + `fig8DFNatFit60` (`hRecvNat`, L5's
    `dfStepHaltedC_recv_natFit`).
  - **Corr arm**: discharged unconditionally via static `QueriesIn (· = .cr)`.
* Wires `DFChalNatInvSendCorr` (`b1` send + corr) into `DFChalNatInvStep.dfChalNat_hNStep_of_arms`,
  reducing `DFChalNatInv` step preservation to `b2` (`dfRecvHookC`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Iface SMTagDF Ty U32 Var atomicSessionOps
  atomicSig e2eSessionCodec fig8CtT fig8SmIfaceDF smQT smRT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface liftCompEmpty
  renComp spqrRecvAtomicC spqrSendAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (honestExchangeFailsPolyC
  issue1275FixEsPolyC swapChunk64StepC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfDrawRcOptC dfDrawRqC dfHaltedT dfRecvArgTH dfSendArgTH dfSendStepHaltedC dfStepHaltedC
  nextKemCandPolyC smRRecvPackEH stepKemFailSendPolyC wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvInT
  dfRecvOutT fwdAnswerC fwdEvalCKSC fwdEvictC fwdHookC fwdOnAcceptC fwdProbeC fwdRecvDispatchC
  fwdRecvNewC fwdRecvSameC fwdResyncC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  knownSeedDecryptAtomicFastC parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eraseFirstNatC ghostAcceptC
  modifyChainAcceptC scBase ssHonest)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (mkPubAtomicC)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (fig8DFNatFit60 sessFig8DFQPred
  sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.DFChalNatInvRecv (dfChalNat_recvHook)
open Computational.Proofs.WordRAM.Session.DFChalNatInvSendCorr (dfChalNatInv_send_arm
  dfChalNat_sendCorrSpec_corr)
open Computational.Proofs.WordRAM.Session.DFChalNatInvStep (DFQa dfChalNat_hNStep_of_arms dfExtra
  dfExtra_step dfQa_ch_lt60 dfQa_dl_lt60 dfQa_ij_lt60 dfQa_tr_lt60)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 DFChalNatInv F8ChalNatBase)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach dfReach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted (dfStepHaltedC_send_qfitN)
open Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF (compQFit_and
  compQFit_liftSessReC_caseSum2 compQFit_liftSessReC_of_queriesIn_gen
  dfStepHaltedC_compQFit_minQep liftTagSet ramWidthOK_mono_qep')
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SimDelivForgeQPredRecv52 (dfStepHaltedC_recv_natFit)
open Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 (queriesIn_liftCompEmpty_loc
  queriesIn_renameM_loc sessChalQPred)

namespace Computational.Proofs.WordRAM.Session.SimDelivForgeQPred52

/-! ## §1. Pointwise decomposition of `sessFig8DFQPred` -/

/-- Auxiliary `Fig8DFG` query predicate: `≤ sessSendMaxF8 ℓ` on `.tr`/`.ch`, together with
`fig8DFNatFit60`. Together with `≤ sessQueryMaxF8 ℓ n` on all tags, this implies `sessFig8DFQPred`. -/
@[expose] def dfSendFitAndNatFit {Pt : Type} [BitCodec Pt] (ℓ : ℕ)
    (q : (Fig8DFG Pt ℓ).Domain) : Prop :=
  (match q with
    | .inl (.inl (.inl (.inl _))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
    | _ => True) ∧
  fig8DFNatFit60 q

theorem sessChalQPred_df_of_dom_and_aux {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ g x,
      sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) g x →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (dfSendFitAndNatFit ℓ) g x →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessFig8DFQPred ℓ n) g x
  | .inl _, _, _, _ => trivial
  | .inr (.inl _), _, _, _ => trivial
  | .inr (.inr g₀), x, hDom, ⟨hSend, hNat⟩ => by
      dsimp only [sessChalQPred, sessFig8DFQPred]
      refine ⟨?_, hNat⟩
      rcases hq : (fig8SmDFWireBij ℓ Pt).toQ g₀ x with ((((_ | _) | _) | _) | _) | _
      · rw [hq] at hSend; exact hSend
      · rw [hq] at hSend; exact hSend
      · dsimp only [sessChalQDom] at hDom; rw [hq] at hDom; exact hDom
      · dsimp only [sessChalQDom] at hDom; rw [hq] at hDom; exact hDom
      · dsimp only [sessChalQDom] at hDom; rw [hq] at hDom; exact hDom
      · dsimp only [sessChalQDom] at hDom; rw [hq] at hDom; exact hDom

/-! ## §2. Static `QueriesIn` certificates for the three arms of `dfStepHaltedC` -/

section StaticTagSets

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFI" => withAtomicSmp (fig8SmIfaceDF ℓ Pt)

omit [SampleableType Pt] in
private theorem queriesIn_renComp_loc {ι : Type} {T : OracleSpec ι} {I' : Iface ASig T}
    (U : I'.Tag → Prop) {Γ₁ Γ₂ : List (Ty ASig)} {t : Ty ASig}
    {ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {c : Comp AOps I' Γ₁ t}
    (hc : QueriesIn U c) : QueriesIn U (renComp ξ c) := by
  rw [renComp_eq_renameM]
  exact (queriesIn_renameM_loc U _ c).mpr hc

omit [SampleableType Pt] in
private theorem queriesIn_spqrSendAtomicC_loc {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    (U : I'.Tag → Prop) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod (B 32) BV512)) :
    QueriesIn U (spqrSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' inpE) := by
  dsimp only [spqrSendAtomicC, wk1Comp, QueriesIn]
  exact ⟨trivial, queriesIn_renComp_loc U (queriesIn_liftCompEmpty_loc U _)⟩

omit [SampleableType Pt] in
private theorem queriesIn_wireSnap_mkPubAtomicC_loc {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) (U : I'.Tag → Prop) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32)))))) :
    QueriesIn U (mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' inpE) := by
  dsimp only [mkPubAtomicC, QueriesIn]
  exact ⟨trivial, queriesIn_spqrSendAtomicC_loc I' U _, trivial⟩

omit [SampleableType Pt] in
private theorem queriesIn_stepKemFailSendPolyC_loc (q : ℕ) {ι : Type} {T : OracleSpec ι}
    {I' : Iface ASig T} (U : I'.Tag → Prop) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ _) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512) :
    QueriesIn U (stepKemFailSendPolyC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) q (I := I') trE qBE rqE) := by
  have hSwap : ∀ {Δ}, QueriesIn U (swapChunk64StepC (I := I') (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)) :=
    ⟨⟨trivial, trivial⟩, trivial⟩
  have hFix : ∀ {Δ} (esE : Expr AOps Δ _),
      QueriesIn U (issue1275FixEsPolyC (I := I') (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) esE) :=
    fun _ => ⟨trivial, trivial, ⟨hSwap, trivial⟩, trivial⟩
  have hHef : ∀ {Δ} (sE : Expr AOps Δ BV512) (rE : Expr AOps Δ BV256),
      QueriesIn U (honestExchangeFailsPolyC (I := I') (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sE rE) :=
    fun _ _ => ⟨trivial, trivial, trivial, hFix _, trivial⟩
  have hNext : ∀ {Δ} (tE : Expr AOps Δ _) (qE : Expr AOps Δ .bool) (rE : Expr AOps Δ BV512),
      QueriesIn U (nextKemCandPolyC (I := I') (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) tE qE rE) :=
    fun _ _ _ => ⟨trivial, ⟨⟨trivial, ⟨hHef _ _, trivial⟩, trivial⟩, trivial⟩, trivial⟩
  exact ⟨trivial, hNext _ _ _, trivial⟩

/-- `dfSendStepHaltedC` only issues `.tr` and `.ch` challenger queries. -/
theorem queriesIn_dfSendStepHaltedC (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ _) (chalE : Expr AOps Γ _) (rE : Expr AOps Γ _) :
    QueriesIn (I := DFI) (fun g => g = SMTagDF.tr ∨ g = SMTagDF.ch)
      (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE) := by
  dsimp only [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, QueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩,
    queriesIn_stepKemFailSendPolyC_loc q _ _ _ _, trivial, ⟨trivial, trivial, trivial⟩, trivial,
    queriesIn_wireSnap_mkPubAtomicC_loc DFI _ _, trivial, ⟨Or.inl rfl, Or.inr rfl⟩,
    trivial, trivial⟩

omit [SampleableType Pt] in
private theorem queriesIn_spqrRecvAtomicC_loc {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    (U : I'.Tag → Prop) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod (B 32) (B 32))) :
    QueriesIn U (spqrRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' inpE) := by
  dsimp only [spqrRecvAtomicC, wk1Comp, QueriesIn]
  exact ⟨trivial, queriesIn_renComp_loc U (queriesIn_liftCompEmpty_loc U _)⟩

omit [SampleableType Pt] in
private theorem queriesIn_parseRecvAtomicC_loc {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    (U : I'.Tag → Prop) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (pqE wE : Expr AOps Γ (B 32)) :
    QueriesIn U (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' idA idB Bc qBE pqE wE) := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, QueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, queriesIn_spqrRecvAtomicC_loc I' U _, trivial⟩

private theorem queriesIn_fwdEvalCKSC_loc (idA idB : IdentityKey) (Lq T Kc B_cap : ℕ)
    (U : SMTagDF → Prop) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ _) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    QueriesIn (I := DFI) U
      (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E) := by
  have hSeed : ∀ {Δ} (kd : Expr AOps Δ _),
      QueriesIn (I := DFI) U (chainSeedIterC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) DFI Kc kd) :=
    fun _ => ⟨trivial, trivial⟩
  have hCand : ∀ {Δ} (co : Expr AOps Δ _),
      QueriesIn (I := DFI) U (candFinishIterC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) DFI Kc co) :=
    fun _ => ⟨trivial, trivial, hSeed _, trivial⟩
  have hKnown : ∀ {Δ} (snE : Expr AOps Δ _) (qE : Expr AOps Δ .bool) (tE : Expr AOps Δ .nat)
      (w0E : Expr AOps Δ (B 32)) (c0E : Expr AOps Δ _),
      QueriesIn (I := DFI) U (knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB Lq Kc B_cap DFI snE qE tE w0E c0E) :=
    fun _ _ _ _ _ => ⟨trivial, hCand _, trivial⟩
  dsimp only [fwdEvalCKSC, QueriesIn]
  exact ⟨trivial, hKnown _ _ _ _ _, trivial⟩

private theorem queriesIn_fwdOnAcceptC_loc (qep Lq : ℕ) (U : SMTagDF → Prop)
    {Γ : List (Ty ASig)} (sE : Expr AOps Γ _) (ci?E : Expr AOps Γ _) (pkE : Expr AOps Γ _)
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (tE iE : Expr AOps Γ .nat) (mE : Expr AOps Γ _) (pq'E : Expr AOps Γ (B 32)) :
    QueriesIn (I := DFI) U
      (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E) := by
  have hGhost : ∀ {Δ} (gE : Expr AOps Δ _) (idxE : Expr AOps Δ .nat),
      QueriesIn (I := DFI) U (ghostAcceptC DFI gE idxE) := by
    intro Δ gE idxE
    dsimp only [ghostAcceptC, eraseFirstNatC, QueriesIn]
    exact ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩
  have hMod : ∀ {Δ} (csE : Expr AOps Δ _) (ciE idxE : Expr AOps Δ .nat),
      QueriesIn (I := DFI) U (modifyChainAcceptC DFI csE ciE idxE) :=
    fun _ _ _ => ⟨trivial, hGhost _ _, trivial⟩
  dsimp only [fwdOnAcceptC, QueriesIn]
  exact ⟨trivial, ⟨⟨hGhost _ _, trivial⟩, hMod _ _ _⟩, trivial⟩

/-- Every challenger query in `dfRecvHookC` is in `{.df, .dl, .ij}` (never `.tr` or `.ch`). -/
theorem queriesIn_dfRecvHookC (idA idB : IdentityKey) (qep q : ℕ) :
    QueriesIn (I := DFI) (fun g => g ≠ SMTagDF.tr ∧ g ≠ SMTagDF.ch)
      (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q) := by
  let U : SMTagDF → Prop := fun g => g ≠ SMTagDF.tr ∧ g ≠ SMTagDF.ch
  have hDf : U .df := ⟨by decide, by decide⟩
  have hDl : U .dl := ⟨by decide, by decide⟩
  have hIj : U .ij := ⟨by decide, by decide⟩
  have hProbe : ∀ {Δ} (Lq : ℕ) (qBE : Expr AOps Δ .bool) (c'E : Expr AOps Δ _)
      (exE : Expr AOps Δ _),
      QueriesIn (I := DFI) U (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE) :=
    fun _ _ _ _ => ⟨trivial, trivial, hDf, trivial⟩
  have hResync : ∀ {Δ} (Lq T : ℕ) (stE : Expr AOps Δ _) (qBE : Expr AOps Δ .bool)
      (wE : Expr AOps Δ (B 32)) (ci?E : Expr AOps Δ _) (pkE : Expr AOps Δ _)
      (pq'E : Expr AOps Δ (B 32)) (cE : Expr AOps Δ _) (rE : Expr AOps Δ _),
      QueriesIn (I := DFI) U
        (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE) :=
    fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨trivial, trivial, hDl, trivial, trivial,
        queriesIn_fwdOnAcceptC_loc qep _ U _ _ _ _ _ _ _ _ _ _, trivial⟩
  have hAns : ∀ {Δ} (Lq T : ℕ) (stE : Expr AOps Δ _) (qBE : Expr AOps Δ .bool)
      (wE : Expr AOps Δ (B 32)) (isDelE : Expr AOps Δ .bool) (ci?E : Expr AOps Δ _)
      (pkE : Expr AOps Δ _) (pq'E : Expr AOps Δ (B 32)) (c'E : Expr AOps Δ _),
      QueriesIn (I := DFI) U
        (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) :=
    fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨trivial, ⟨hDl, hIj⟩, trivial, trivial,
        queriesIn_fwdOnAcceptC_loc qep _ U _ _ _ _ _ _ _ _ _ _, trivial⟩
  have hEvict : ∀ {Δ} (stE : Expr AOps Δ _) (qBE : Expr AOps Δ .bool) (wE : Expr AOps Δ (B 32))
      (isDelE : Expr AOps Δ .bool) (pkE : Expr AOps Δ _) (pq'E : Expr AOps Δ (B 32))
      (c'E : Expr AOps Δ _),
      QueriesIn (I := DFI) U
        (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E) :=
    fun _ _ _ _ _ _ _ => ⟨trivial, ⟨hProbe _ _ _ _, trivial⟩, hAns _ _ _ _ _ _ _ _ _ _⟩
  have hHook : ∀ {Δ} (stE : Expr AOps Δ _) (qBE : Expr AOps Δ .bool) (wE : Expr AOps Δ (B 32))
      (isDelE : Expr AOps Δ .bool) (ci?E : Expr AOps Δ _) (pkE : Expr AOps Δ _)
      (pq'E : Expr AOps Δ (B 32)) (hcE : Expr AOps Δ _) (c'E : Expr AOps Δ _),
      QueriesIn (I := DFI) U
        (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E hcE c'E) :=
    fun _ _ _ _ _ _ _ _ _ =>
      ⟨trivial, hAns _ _ _ _ _ _ _ _ _ _,
        ⟨queriesIn_fwdEvalCKSC_loc idA idB _ _ _ _ U _ _ _ _ _,
          ⟨hProbe _ _ _ _, trivial⟩, hResync _ _ _ _ _ _ _ _ _ _⟩,
        hAns _ _ _ _ _ _ _ _ _ _⟩
  have hNew : QueriesIn (I := DFI) U (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q) :=
    ⟨trivial, trivial, trivial, trivial, hEvict _ _ _ _ _ _ _, hHook _ _ _ _ _ _ _ _ _⟩
  have hSame : QueriesIn (I := DFI) U (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q) :=
    ⟨trivial, hHook _ _ _ _ _ _ _ _ _⟩
  dsimp only [dfRecvHookC, fwdRecvDispatchC, QueriesIn]
  exact ⟨trivial, queriesIn_parseRecvAtomicC_loc DFI U idA idB _ _ _ _, trivial,
    ⟨trivial, queriesIn_renComp_loc (I' := DFI) U hNew⟩,
    ⟨trivial, queriesIn_renComp_loc (I' := DFI) U hSame⟩⟩

/-- The full receive arm of `dfStepHaltedC` never issues `.tr` or `.ch`. -/
theorem queriesIn_dfRecvArm (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} :
    QueriesIn (I := DFI) (fun g => g ≠ SMTagDF.tr ∧ g ≠ SMTagDF.ch)
      (Γ := dfRecvArgTH ℓ Pt :: .sum (dfRecvArgTH ℓ Pt) .bool :: dfHaltedT ℓ Pt :: Γ)
      (.bind
        (.ret
          (findRevHonestIdxE q
            (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
            (.fst (.var .zero))
            (.fst (.snd (.var .zero)))))
        (.bind
          (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
            (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)))
          (.ret
            (.pair (smRRecvPackEH (.fst (.var .zero)))
              (.pair (.snd (.var .zero))
                (.ite (.snd (.snd (.var (.succ (.succ .zero)))))
                  (kemOnDeliverPostAtomicE q
                    (.fst (.var (.succ (.succ .zero))))
                    (.var (.succ .zero))
                    (.fst (.var .zero))
                    (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                  (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))) :=
  ⟨trivial, ⟨trivial,
    (queriesIn_renameM_loc _ _ _).mpr (queriesIn_dfRecvHookC idA idB qep q)⟩, trivial⟩

/-- The corrupt arm of `dfStepHaltedC` only issues `.cr`. -/
theorem queriesIn_dfCorrArm (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} :
    let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q
    QueriesIn (I := DFI) (fun g => g = SMTagDF.cr)
      (Γ := .bool :: .sum (dfRecvArgTH ℓ Pt) .bool :: dfHaltedT ℓ Pt :: Γ)
      (.bind (sc.corrC (.fst (.var (.succ (.succ .zero)))) (.var .zero))
        (.ret (.pair (.fst (.var .zero))
          (.pair (.snd (.var .zero))
            (.snd (.var (.succ (.succ (.succ .zero))))))))) :=
  ⟨⟨trivial, trivial, rfl, trivial, trivial⟩, trivial⟩

end StaticTagSets

/-! ## §3. `#52` `hStepQPred` Assembly (with send & corr discharged) -/

section Assemble

private theorem dfSendFitAndNatFit_of_tr_or_ch {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ g x,
      sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessSendMaxF8 ℓ) g x →
      liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt)
        (fun g₀ => g₀ = SMTagDF.tr ∨ g₀ = SMTagDF.ch) g →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (dfSendFitAndNatFit ℓ) g x
  | .inl _, _, _, _ => trivial
  | .inr (.inl _), _, _, _ => trivial
  | .inr (.inr g₀), x, hDom, hg => by
      rcases hg with rfl | rfl
      · rcases x with ⟨p, ⟨⟨pv, m⟩, r⟩⟩
        exact ⟨hDom, trivial⟩
      · rcases x with ⟨p, ⟨⟨pv0, m0⟩, ⟨⟨pv1, m1⟩, r⟩⟩⟩
        exact ⟨hDom, trivial⟩

private theorem dfSendFitAndNatFit_of_not_tr_ch {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ g x,
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) fig8DFNatFit60 g x →
      liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt)
        (fun g₀ => g₀ ≠ SMTagDF.tr ∧ g₀ ≠ SMTagDF.ch) g →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (dfSendFitAndNatFit ℓ) g x
  | .inl _, _, _, _ => trivial
  | .inr (.inl _), _, _, _ => trivial
  | .inr (.inr g₀), x, hNat, ⟨hntr, hnch⟩ => by
      cases g₀ with
      | tr => exact absurd rfl hntr
      | ch => exact absurd rfl hnch
      | dl => rcases x with ⟨_, _⟩; exact ⟨trivial, hNat⟩
      | ij => rcases x with ⟨_, _⟩; exact ⟨trivial, hNat⟩
      | cr => exact ⟨trivial, hNat⟩
      | df => rcases x with ⟨_, ⟨_, _⟩⟩; exact ⟨trivial, hNat⟩

private theorem dfSendFitAndNatFit_of_cr {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ g x,
      liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt)
        (fun g₀ => g₀ = SMTagDF.cr) g →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (dfSendFitAndNatFit ℓ) g x
  | .inl _, _, _ => trivial
  | .inr (.inl _), _, _ => trivial
  | .inr (.inr g₀), _, hg => by
      rcases hg with rfl
      exact ⟨trivial, trivial⟩

private theorem valFitsW_classifySmQEH_inl {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {s : (dfHaltedT ℓ Pt).denote} {qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote}
    {x : (dfSendArgTH ℓ Pt).denote}
    (hqv : ValFitsW w enc (smQT (ℓ := ℓ) (Pt := Pt)) qv)
    (hx : (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (.var (.succ .zero))).eval (.cons s (.cons qv .nil)) = .inl x) :
    ValFitsW w enc (dfSendArgTH ℓ Pt) x := by
  rcases qv with ⟨qB, m0, rOpt⟩ | (⟨qB, m0, m1, rOpt⟩ | (_ | (_ | _)))
  · injection hx with hx'
    subst hx'
    exact ⟨hqv.1, hqv.2.1, trivial, hqv.2.2⟩
  · injection hx with hx'
    subst hx'
    exact ⟨hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2⟩
  · cases hx
  · cases hx
  · cases hx

private theorem compQFit_bridge_dom {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) (ρ : Env Γ)
    (h : compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt)
        (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8 ℓ n))
      (Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
        C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ := h

private theorem compQFit_of_dfsokLift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Qd : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (ρ : Env Γ)
    (h : compQFit A Qd
      (Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
        C K Dh encPt encT decT lam I hw0 c) ρ) :
    compQFit A Qd (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ := h

private theorem compQFit_to_dfsokLift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Qd : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (ρ : Env Γ)
    (h : compQFit A Qd (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ) :
    compQFit A Qd
      (Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
        C K Dh encPt encT decT lam I hw0 c) ρ := h

private theorem qFree_classifySmQEH {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Computational.Proofs.ReductionDsl.OpQuery.qFree
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (Γ := [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) (.var (.succ .zero))) = true := rfl

attribute [local irreducible] liftSessReC
  Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
  classifySmQEH dfSendStepHaltedC dfRecvHookC simDeliverForgeSendCorrSpec
  findRevHonestIdxE kemOnDeliverPostAtomicE compQFit sessChalQDom sessChalQPred

/-- **#52 `hStepQPred` assembly** across `dfStepHaltedC … (min qep (q + 4)) q`, with send (`H6-C`)
and corrupt discharged unconditionally, reducing `sessFig8DFQPred ℓ n` to L5's recv-arm
`fig8DFNatFit60` walk (`hRecvNat`). -/
theorem dfStepHaltedC_qpred_of_recv {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (dfHaltedT ℓ Pt).denote) (hReach : DFReach ℓ q (k + 1) s) (hHon : HonestSerLeDF s)
    (hInv : DFChalNatInv (min qep (q + 4)) s)
    (hRecvNat : ∀ (y : (dfRecvArgTH ℓ Pt).denote),
      let hw0 := pos_of_ramWordWindow hWin
      let J := reSampI
        (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
      let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
      compQFit (I := J) Ans
        (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) fig8DFNatFit60)
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (.bind
            (.ret (findRevHonestIdxE q
              (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
              (.fst (.var .zero)) (.fst (.snd (.var .zero)))))
            (.bind
              (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
                (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)))
              (.ret
                (.pair (smRRecvPackEH (.fst (.var .zero)))
                  (.pair (.snd (.var .zero))
                    (.ite (.snd (.snd (.var (.succ (.succ .zero)))))
                      (kemOnDeliverPostAtomicE q (.fst (.var (.succ (.succ .zero))))
                        (.var (.succ .zero)) (.fst (.var .zero))
                        (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                      (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))))
        (Env.cons y (Env.cons (t := .sum (dfRecvArgTH ℓ Pt) .bool) (Sum.inl y)
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessFig8DFQPred ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) := by
  intro hw0 J
  have _ := hInv
  let Ans : AnsPred J := dfChalAnsA_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  have hDom := compQFit_bridge_dom hw0 Ans _ _
    (dfStepHaltedC_compQFit_minQep hWin hLawfulPt hPtF hnMin hℓ hq32 hk hW hqep
      C K idA idB Dh encPt encT decT lam inp hQ s hReach hHon)
  refine compQFit_and Ans (sessChalQPred_df_of_dom_and_aux (n := n)) _ _ hDom ?_
  refine compQFit_of_dfsokLift hw0 Ans _ _ _ ?_
  refine compQFit_liftSessReC_caseSum2 C K Dh encPt encT decT lam hw0 Ans
    (sessChalQPred (fig8SmDFWireBij ℓ Pt) (dfSendFitAndNatFit ℓ)) _ _ _ _
    (qFree_classifySmQEH C K Dh encPt encT decT lam) _ ?_ ?_ ?_
  · intro x hx
    obtain ⟨kPt, hkPtLe, hkPtEq⟩ := hPtF
    have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => by
      rw [hkPtEq p]; exact hkPtLe
    have hW' : RAMWidthOK w (2 * sessionRAMTimeMax ℓ (min qep (q + 4)) q n) n :=
      ramWidthOK_mono_qep' (Nat.min_le_left qep (q + 4)) hW
    have hqep' : Fits w (min qep (q + 4) + 1) :=
      fits_mono (Nat.add_le_add_right (Nat.min_le_left qep (q + 4)) 1) hqep
    have hsFit : ValFitsW w (aEnc ℓ Pt) (dfHaltedT ℓ Pt) s :=
      dfReach_valFitsW hWin.1 hℓ hq32 (Nat.succ_le_of_lt hk) hReach
    have hqFit : ValFitsW w (aEnc ℓ Pt) (smQT (ℓ := ℓ) (Pt := Pt))
        ((e2eSessionCodec ℓ Pt).qenc inp) :=
      valFitsW_smQenc hWin.1 hℓ hW inp hQ
    have hxFit : ValFitsW w (aEnc ℓ Pt) (dfSendArgTH ℓ Pt) x :=
      valFitsW_classifySmQEH_inl hqFit hx
    have hρFit : EnvFitsW w (aEnc ℓ Pt)
        (.cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))) :=
      ⟨hxFit, hsFit, hqFit, trivial⟩
    have hSendDom := dfStepHaltedC_send_qfitN (N := sessSendMaxF8 ℓ) hWin hPt hℓ hq32
      (Nat.succ_pos k) (Nat.succ_le_of_lt hk) hW' hqep' (by dsimp only [sessSendMaxF8]; omega)
      C K idA idB Dh encPt encT decT lam
      (P := fun ρ' => ρ' = .cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)))
      (fun ρ' hp' => by subst hp'; exact hReach)
      (.cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))) rfl hρFit
    refine compQFit_and Ans dfSendFitAndNatFit_of_tr_or_ch _ _ hSendDom ?_
    exact compQFit_liftSessReC_of_queriesIn_gen C K Dh encPt encT decT lam hw0 Ans _ _
      (fun _ _ h => h) _ (queriesIn_dfSendStepHaltedC idA idB (min qep (q + 4)) q _ _ _ _ _) _
  · intro y _
    refine compQFit_and Ans dfSendFitAndNatFit_of_not_tr_ch _ _
      (compQFit_to_dfsokLift hw0 Ans _ _ _ (hRecvNat y)) ?_
    exact compQFit_liftSessReC_of_queriesIn_gen C K Dh encPt encT decT lam hw0 Ans _ _
      (fun _ _ h => h) _ (queriesIn_dfRecvArm idA idB (min qep (q + 4)) q) _
  · intro z _
    exact compQFit_liftSessReC_of_queriesIn_gen C K Dh encPt encT decT lam hw0 Ans _ _
      dfSendFitAndNatFit_of_cr _ (queriesIn_dfCorrArm idA idB (min qep (q + 4)) q) _

/-- **Closed `#52` `hStepQPred` certificate (`dfStepHaltedC_qpred`)** across
`liftSessReC … (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)`:
combines `OuterDFSimQPredDF.dfStepHaltedC_compQFit_minQep` (`ADV-C` `std3`), `H6-C`'s
`dfStepHaltedC_send_qfitN` at `sessSendMaxF8 ℓ`, `L5`'s `dfStepHaltedC_recv_natFit`, and static
arm tag sets (`0` `sorryAx`). -/
theorem dfStepHaltedC_qpred {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (dfHaltedT ℓ Pt).denote) (hReach : DFReach ℓ q (k + 1) s) (hHon : HonestSerLeDF s)
    (hInv : DFChalNatInv (min qep (q + 4)) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessFig8DFQPred ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) :=
  dfStepHaltedC_qpred_of_recv hWin hLawfulPt hPtF hnMin hℓ hq32 hk hW hqep
    C K idA idB Dh encPt encT decT lam inp hQ s hReach hHon hInv
    (fun y =>
      compQFit_of_dfsokLift (pos_of_ramWordWindow hWin) _ _ _ _
        (dfStepHaltedC_recv_natFit (n := n) hWin
          (lt_of_le_of_lt (Nat.add_le_add_right (Nat.min_le_right qep (q + 4)) 2) (by omega))
          C K idA idB Dh encPt encT decT lam s hInv ((e2eSessionCodec ℓ Pt).qenc inp) y))

end Assemble

/-! ## §4. `#52` `DFChalNatInv` & `dfExtra` Step Assembly (with `b1` send + corr discharged) -/

section ExtraStep

attribute [local irreducible] dfStepHaltedC liftSessReC

/-- **`hNStep` for `DFChalNatInv (min qep (q + 4))`** with `b1` (`DFChalNatInvSendCorr` send + corr)
discharged, leaving only `b2` (`dfRecvHookC`). -/
theorem dfChalNat_hNStep_of_recv {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hRecv : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (inp : (dfRecvInT ℓ Pt).denote) (vr : (dfRecvOutT ℓ Pt).denote),
      inp.1 = s.1 →
      SuppCA (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (DFQa C K Dh encPt encT decT lam w (fig8DFAnsCap ℓ q n) fig8CapNat)
        (dfRecvHookC C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
        (.cons inp .nil) vr →
      F8ChalNatBase (min qep (q + 4)) vr.2.1.1 ∧ (∀ c ∈ vr.2.2, CtNatLt60 c)) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (t : (SessG ℓ).Domain), Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        DFChalNatInv (min qep (q + 4)) v.2 :=
  dfChalNat_hNStep_of_arms hWin C K Dh encPt encT decT lam
    (fun idA idB _ s _ _ hEx qv x v hv =>
      dfChalNatInv_send_arm (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (DFQa C K Dh encPt encT decT lam w (fig8DFAnsCap ℓ q n) fig8CapNat)
        dfQa_tr_lt60 dfQa_ch_lt60 idA idB (min qep (q + 4)) q x s qv hEx.2 v hv)
    hRecv
    (fun idA idB s qv qB vc hInv hv =>
      dfChalNat_sendCorrSpec_corr (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (DFQa C K Dh encPt encT decT lam w (fig8DFAnsCap ℓ q n) fig8CapNat)
        idA idB (min qep (q + 4)) q
        (.fst (.var (.succ (.succ .zero)))) (.var .zero)
        (Env.cons qB (Env.cons (t := .sum (dfRecvArgTH ℓ Pt) .bool) (Sum.inr qB)
          (.cons s (.cons qv .nil))))
        (by rintro _ ⟨_, rfl, rfl⟩; exact hInv) vc hv)

/-- **Closed `#52` `hNStep` for `DFChalNatInv (min qep (q + 4))`** (`a` + `b1` + `b2` combined,
`0` `sorryAx`). -/
theorem dfChalNat_hNStep {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (t : (SessG ℓ).Domain), Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        DFChalNatInv (min qep (q + 4)) v.2 :=
  dfChalNat_hNStep_of_recv hWin C K Dh encPt encT decT lam
    (fun idA idB _ s _ _ hEx inp vr hinp hv =>
      dfChalNat_recvHook (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (DFQa C K Dh encPt encT decT lam w (fig8DFAnsCap ℓ q n) fig8CapNat)
        dfQa_dl_lt60 dfQa_ij_lt60 idA idB (min qep (q + 4)) q inp vr
        (hinp ▸ hEx.2.1) (hinp ▸ hEx.2.2) hv)

/-- **Closed `#52` `hExtraStep` for `dfExtra (DFChalNatInv (min qep (q + 4)))`** (`a` + `b1` + `b2`
combined, taking only `hHonStep`). -/
theorem dfExtra_chalNat_step {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hHonStep : ∀ (idA idB : IdentityKey) (s : (dfHaltedT ℓ Pt).denote)
      (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote),
      HonestSerLeDF s →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons qv .nil))),
        HonestSerLeDF v.2) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (t : (SessG ℓ).Domain), Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        dfExtra (DFChalNatInv (min qep (q + 4))) v.2 :=
  dfExtra_step hWin C K Dh encPt encT decT lam (DFChalNatInv (min qep (q + 4))) hHonStep
    (dfChalNat_hNStep hWin C K Dh encPt encT decT lam)

end ExtraStep

end Computational.Proofs.WordRAM.Session.SimDelivForgeQPred52
