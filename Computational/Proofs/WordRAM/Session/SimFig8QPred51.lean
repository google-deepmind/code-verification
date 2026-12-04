/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedT, recvHookOfBranchesC, callSub1C, findRevHonestIdxE, kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import sessFig8QPred appears in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import F8ChalNatBase, F8ChalNatInv appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 -- proof-setup: allow-public-import sessChalQPred appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8AnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, RAMWordWindow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase -- proof-setup: allow-public-import L_inj appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase -- proof-setup: allow-public-import F8Reach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeF8 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import fig8ChalAnsA_opCap, sessOpAnsCap appear in exported signatures
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# #51 Per-Step `sessFig8QPred` Certificate (`SimFig8QPred51`)

**Not trusted.** Proves `#51`'s `hStepQPred` premise (`sessChalQPred (fig8SmWireBij ℓ Pt)
(sessFig8QPred ℓ n)` across `simFig8HaltedRawStepC`) from `F8Reach`, `HonestSerLeF8`,
`F8ChalNatInv (min qep (q + 4))`, and `Q_sess`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (pGet)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 Comp Env Expr GhostStT Iface PtT SMTag Sig Ty U64 Var
  atomicSessionOps atomicSig e2eSessionCodec fig8CtT fig8HdrT fig8SmIface lctT smQT smQenc smRT
  wireSaltCtT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp spqrRecvAtomicC
  wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseOutT parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (extractHaltedRecvOptE
  isHaltedSendOrChallE simFig8HaltedRawStepC simHaltedStepDispatchC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow eLet eMapOpt
  eraseFirstNatC eval_listGetDConstE findChainIdxE getChainDE ghostAcceptC mEpoch
  modifyChainAcceptC sOpPure scBase ssChains ssHonest ssMir ssPq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrBody
  simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  honestLookupE mkCAtomicE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT
  recvNewOfFwdC recvOutT recvSameInpT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKSAtomicC
  fwdAnsInpT fwhToAnsInp honestFindE onAcceptPureAtomicC onAnswerPureAtomicC poLct poPk poPq' poT?
  recvSameBranchAtomicC resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC rsmW
  semFwdAnswerAtomicC semFwdHookAtomicC semResyncAtomicC)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (sessFig8QPred sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 F8ChalNatBase F8ChalNatInv)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bytes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  f8CryptoQuerySuite_opCap fits_wire_of_ramWidthOK parseRecvAtomicC_pw_sessOK
  pq_len_le_3600000_of_sat_pqShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestFig8CtShp layEnc_len_le_tyDomBits natCap outerPrimCap outerSessXS simFullShp spqrSiteD1600
  tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (liftSessReE_fst_sessOK
  liftSessReE_ite_sessOK liftSessReE_pair_sessOK liftSessReE_snd_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew (findRevHonestIdxE_sessOK
  recvNewEvictedE_sessOK recvNewSCAmbE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (exprFitsW_of_noGrowE
  exprWork_of_noOpE fits_of_le_outerSessXS getChainDE_sessOK ghostChainShp honestFindE_sessOK
  mkCE_pred_sessOK natCap_mono noGrowE noGrow_sessOK noOpE noOpE_of_noGrowE qFree_of_noOpE
  sat_bv256 sat_bytes32_of_len_le sat_optPt sat_u64 wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeBase HonestSerLeF8
  honestSerLe_mem)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 (callSub1C_qFree_qpred callSub1C_qpred
  compQFit_congr liftSessReC_bind_sessOK_qpred liftSessReC_bind_uncond_qpred
  liftSessReC_caseOpt_qFree_qpred liftSessReC_caseOpt_qpred liftSessReC_ite_qpred_uncond
  liftSessReC_qpred_of_queriesIn_false liftSessReC_query_qFree_qpred liftSessReC_ret_bind_qFree_qpred
  liftSessReE_qpred queriesIn_liftCompEmpty_loc queriesIn_renameM_loc sessChalQPred
  sessOK_qFree_with_eq simFig8HaltedStepSendC_qpred simFig8StepCorrC_qpred)

namespace Computational.Proofs.WordRAM.Session.SimFig8QPred51

/-! ## §1. Private Receive-Subtree Helpers -/

section PrivateHelpers

private theorem queriesIn_false_renComp {S0 : Sig} {O0 : ReductionDsl.Ops S0} {ι : Type}
    {T : OracleSpec ι} {I0 : Iface S0 T} {Γ₁ : List (Ty S0)} {t : Ty S0} (c : Comp O0 I0 Γ₁ t) :
    ∀ {Γ₂ : List (Ty S0)} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u),
      QueriesIn (fun _ => False) c → QueriesIn (fun _ => False) (renComp f c) := by
  induction c with
  | ret _ | sample _ _ => intro _ _ _; exact trivial
  | query _ _ => intro _ _ h; exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro _ _ h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro _ _ h; exact ih _ h

private theorem foldr_findIdx_lt {α : Type} (p : α → Bool) :
    ∀ (ys : List α) (k : ℕ),
      (ys.foldr (fun x (acc : Option ℕ × ℕ) =>
        (if p x then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 = some k → k < ys.length
  | [], _, h => nomatch h
  | x :: ys, k, h => by
      dsimp only [List.foldr] at h
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; exact Nat.succ_pos _
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨k0, hk0, rfl⟩ := h; exact Nat.succ_lt_succ (foldr_findIdx_lt p ys k0 hk0)

private theorem getD_chain_epoch_lt {ℓ : ℕ} {Pt : Type} :
    ∀ (cs : List (ghostChainT ℓ Pt).denote) (ci : ℕ),
      (∀ g ∈ cs, g.2.1 < 2 ^ 60) → (cs.getD ci (none, (0, (0, [])))).2.1 < 2 ^ 60
  | [], ci, _ => by cases ci <;> exact (by norm_num : (0 : ℕ) < 2 ^ 60)
  | g :: _, 0, hcs => hcs g (List.mem_cons_self ..)
  | _ :: rest, ci + 1, hcs => getD_chain_epoch_lt rest ci (fun y hy => hcs y (List.mem_cons_of_mem _ hy))

private def GoodRecvCt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (W_cap nc : ℕ)
    (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c ∧
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) c

private theorem wireFig8CtShp_of_wireFig8CtShp {ℓ M W_cap nc : ℕ} {Pt : Type} [BitCodec Pt]
    {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hs0 : Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp M nc) c0)
    (hserLe : c0.2.2.1.1.length ≤ W_cap) :
    Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c0 :=
  ⟨hs0.1, hs0.2.1, ⟨sat_bytes32_of_len_le hserLe, hs0.2.2.1.2⟩, hs0.2.2.2⟩

private theorem cap_dl_ij_of_wireLen {ℓ n W_cap : ℕ} (h9 : 9 * W_cap + 1 ≤ n) :
    9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n := by
  dsimp only [sessQueryMaxF8]
  have : (1400 : ℕ) ≤ 2 ^ 22 := by norm_num
  linarith

private theorem extract_some_len {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : ReductionDsl.Ops (atomicSig ℓ Pt)} (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (st : (simHaltedT ℓ Pt).denote) (x : Bool × Bytes × Bool)
    (hx : (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt) (O' := O')).eval
      (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) = some x) :
    x.2.1.length ≤ L_inj ℓ n ∧ 9 * x.2.1.length + 1 ≤ n := by
  dsimp only [Q_sess] at hQ
  rcases inp with ((((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _)
  · cases hx
  · cases hx
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']; change c.length ≤ L_inj ℓ n ∧ 9 * c.length + 1 ≤ n
    have hQ' : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    have h1 : (BitCodec.encode c).length ≤ n := by simp only [List.length_cons, List.length_append] at hQ'; omega
    have h2 := bv8List_encode_length c; dsimp only [L_inj]; omega
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']; change c.length ≤ L_inj ℓ n ∧ 9 * c.length + 1 ≤ n
    have hQ' : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    have h1 : (BitCodec.encode c).length ≤ n := by simp only [List.length_cons, List.length_append] at hQ'; omega
    have h2 := bv8List_encode_length c; dsimp only [L_inj]; omega
  · cases hx

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private abbrev F8Op := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem queriesIn_false_parseRecvAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface (atomicSig ℓ Pt) T) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (pqE wE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)) :
    QueriesIn (fun _ => False) (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' idA idB Bc qBE pqE wE) := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, spqrRecvAtomicC, wk1Comp, QueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, queriesIn_false_renComp _ _ (queriesIn_liftCompEmpty_loc (fun _ => False) _)⟩, trivial⟩

private theorem queriesIn_false_evalCKSAtomicC [SampleableType Pt] {L B_cap T Kc : ℕ} (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ _) :
    QueriesIn (fun _ => False) (evalCKSAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB L B_cap T Kc inpE) := by
  dsimp only [evalCKSAtomicC, knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC, candFinishIterC, chainSeedIterC, QueriesIn]
  exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem queriesIn_false_onAcceptPureAtomicC [SampleableType Pt] {L qep : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ _) :
    QueriesIn (fun _ => False) (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) L qep inpE) := by
  dsimp only [onAcceptPureAtomicC, modifyChainAcceptC, ghostAcceptC, eraseFirstNatC, QueriesIn]
  exact ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
    ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩

private theorem qFree_findChainIdxE {ιW : Type} {W : OracleSpec ιW} {Γ : List (Ty (atomicSig ℓ Pt))}
    {csE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.list (ghostChainT ℓ Pt))}
    {rkE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ _}
    (hcs : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) csE = true)
    (hrk : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) rkE = true) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE) = true := by
  dsimp only [findChainIdxE, eLet, qFree]; rw [hcs, hrk]; rfl

private theorem findChainIdxE_eval_lt_five {Γ : List (Ty (atomicSig ℓ Pt))}
    {csE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.list (ghostChainT ℓ Pt))}
    {rkE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ _}
    {ρ : Env Γ} {ci : ℕ}
    (hci : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE).eval ρ = some ci) :
    ci < 5 := by
  let cs := csE.eval ρ; let rk := rkE.eval ρ
  let p : (ghostChainT ℓ Pt).denote → Bool := fun g => match g.1 with
    | none => false
    | some pk => (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        .pkEq (.pair (.var .zero) (.var (.succ .zero)))).eval (.cons pk (.cons rk .nil))
  have heval : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE).eval ρ =
      ((cs.take 5).foldr (fun g (acc : Option ℕ × ℕ) => (if p g then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 := by
    dsimp only [findChainIdxE, eLet, Expr.eval, Expr.v0]; congr 1
    exact congrArg (fun f => List.foldr f (none, 0) (cs.take 5))
      (funext fun g => funext fun acc => by rcases g with ⟨_ | pk, _⟩ <;> rcases acc with ⟨_ | _, _⟩ <;> rfl)
  rw [heval] at hci; exact lt_of_lt_of_le (foldr_findIdx_lt p (cs.take 5) ci hci) (List.length_take_le 5 cs)

private theorem honestLookupE_good {Lq qep : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {sCE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (simFullT ℓ Pt)}
    {qBE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool}
    {wE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)}
    {ρ : Env Γ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc0 : (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) Lq sCE qBE wE).eval ρ = some c0)
    {b : (simBaseT ℓ Pt).denote} (hb : (sCE.eval ρ).1 = b)
    (hHon : HonestSerLeBase (ℓ := ℓ) (Pt := Pt) b) (hNat : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep b) :
    c0.2.2.1.1.length ≤ (wE.eval ρ).length ∧ CtNatLt60 (ℓ := ℓ) (Pt := Pt) c0 := by
  dsimp only [honestLookupE, eLet, eMapOpt, ssHonest, scBase, Expr.v0, Expr.v1, Expr.eval, Env.get] at hc0
  rcases hf : List.find? _ (List.take Lq ((Env.cons (t := .prod (simFullT ℓ Pt) (.prod .bool (B 32)))
      (sCE.eval ρ, (qBE.eval ρ, wE.eval ρ)) ρ).get Var.zero).1.1.2.2.2.2.1) with _ | wc
  · rw [hf] at hc0; exact nomatch hc0
  · rw [hf] at hc0; injection hc0 with hc0'; have hwc2 : wc.2 = c0 := hc0'; rw [← hwc2]
    have hmem : wc ∈ b.2.2.2.2.1 := hb ▸ List.mem_of_mem_take (List.mem_of_find?_eq_some hf)
    have hpred := List.find?_some hf
    have hbeq : (wc.1 == wE.eval ρ) = true := (Bool.and_eq_true_iff.mp hpred).1
    exact ⟨honestSerLe_mem hHon hmem (beq_iff_eq.mp hbeq), hNat.2.2.2.2 wc hmem⟩

section WithBitCodec

variable [BitCodec Pt]

private theorem qd_dl_ij_qpred [SampleableType Pt] {W_cap nc n : ℕ}
    (hnc : nc < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {g₀ : SMTag} (hg : g₀ = .dl ∨ g₀ = .ij) :
    ∀ (x : ((fig8SmIface ℓ Pt).dom g₀).denote),
      (match g₀, x with | .dl, (_, c) => GoodRecvCt W_cap nc c | .ij, (_, c) => GoodRecvCt W_cap nc c | _, _ => False) →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n) (.inr (.inr g₀)) x := by
  have hbnc : ReductionDsl.bits nc ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc
  rcases hg with rfl | rfl <;> (
    intro x hx
    obtain ⟨hxSat, hNat⟩ : GoodRecvCt W_cap nc x.2 := by rcases x with ⟨_, _⟩; exact hx
    have hlay := layEnc_len_le_tyDomBits ((fig8SmIface ℓ Pt).dom _) (tyFlat_noTbl _ (fig8SmDom_tyFlat _)) ((), wireFig8CtShp W_cap nc) x ⟨trivial, hxSat⟩
    have hb := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 _ x
    have hl : ((fig8SmChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] _).bits x).length ≤
        24 + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).dom _) (tyFlat_noTbl _ (fig8SmDom_tyFlat _))) x).length := by
      rw [fig8SmChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
      exact Nat.add_le_add_right (by decide) _
    have hinr : (BitCodec.encode (fig8ToQ ℓ Pt _ x)).length ≤
        (BitCodec.encode (.inr (fig8ToQ ℓ Pt _ x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length := by
      change _ ≤ (true :: BitCodec.encode (fig8ToQ ℓ Pt _ x)).length; simp only [List.length_cons]; omega
    have htb : 24 + tyDomBits ((fig8SmIface ℓ Pt).dom .dl) ((), wireFig8CtShp W_cap nc) ≤ 9 * W_cap + 1400 := by
      dsimp only [fig8SmIface, CryptoGames.SM.smIface, fig8CtT, fig8HdrT, lctT, wireSaltCtT,
        wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith
    rw [← hb] at hinr
    have hlen := ((hinr.trans hl).trans (Nat.add_le_add_left hlay 24)).trans (htb.trans hCap)
    rcases x with ⟨_, _⟩; exact ⟨hlen, trivial, hNat⟩)

section WithW

variable {w : ℕ} [SampleableType Pt]

private abbrev F8J (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)

private abbrev F8QC := QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))

private abbrev F8QFit {n : ℕ} {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (fig8SmIface ℓ Pt) Γ t)
    (ρ : Env Γ) : Prop :=
  compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n))
    (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c) ρ

private theorem semResyncAtomicC_qpred {W_cap j n : ℕ} {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (idA idB : IdentityKey) (L qep T : ℕ) (hnc : natCap j < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (resyncInpT ℓ Pt))
    (hqfInp : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) inpE = true)
    (ρ : Env Γ) (hc0 : GoodRecvCt W_cap (natCap j) (inpE.eval ρ).2.2.2.2.2.2.1) :
    F8QFit (n := n) A (semResyncAtomicC idA idB L qep T inpE) ρ := by
  dsimp only [semResyncAtomicC]
  refine liftSessReC_ret_bind_qFree_qpred (fig8SmWireBij ℓ Pt) hqfInp
    (liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
      (fun _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ _) fun _ _ =>
        liftSessReC_bind_uncond_qpred (fig8SmWireBij ℓ Pt)
          (liftSessReC_query_qFree_qpred rfl (qd_dl_ij_qpred hnc hCap (Or.inl rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.1) hc0))
          (fun _ => liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _
            (by dsimp only [QueriesIn]; exact ⟨trivial, trivial, queriesIn_false_onAcceptPureAtomicC _, trivial⟩) _))

private theorem semFwdAnswerAtomicC_qpred {W_cap j n : ℕ} {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (idA idB : IdentityKey) (L qep T : ℕ) (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fwdAnsInpT ℓ Pt))
    (hqfInp : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) inpE = true)
    (ρ : Env Γ) (hc' : GoodRecvCt W_cap (natCap (j + 1)) (inpE.eval ρ).2.2.2.2.2.2.2) :
    F8QFit (n := n) A (semFwdAnswerAtomicC idA idB L qep T inpE) ρ := by
  dsimp only [semFwdAnswerAtomicC]
  refine liftSessReC_ret_bind_qFree_qpred (fig8SmWireBij ℓ Pt) hqfInp
    (liftSessReC_bind_uncond_qpred (fig8SmWireBij ℓ Pt)
      (liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt)
        (liftSessReC_query_qFree_qpred rfl (qd_dl_ij_qpred hnc1 hCap (Or.inl rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.2) hc'))
        (liftSessReC_query_qFree_qpred rfl (qd_dl_ij_qpred hnc1 hCap (Or.inr rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.2) hc')))
      (fun _ => liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _
        (by dsimp only [QueriesIn, onAnswerPureAtomicC]; exact ⟨⟨trivial, trivial, trivial, queriesIn_false_onAcceptPureAtomicC _⟩, trivial⟩) _))

private theorem semFwdHookAtomicC_qpred {W_cap j n : ℕ} {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    {WD : SiteD (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {Binp : ℕ}
    (inpE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (fwdHookInpT ℓ Pt))
    (hinp : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 inpE)
      (fun _ x => (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0) ∧
        GoodRecvCt W_cap (natCap (j + 1)) x.2.2.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    F8QFit (n := n) A (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE) ρ := by
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  dsimp only [semFwdHookAtomicC]
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hinp hp hρ (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A inpE ρ) fun x ⟨hhon, hc'⟩ _ =>
    liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
      (fun _ => semFwdAnswerAtomicC_qpred A idA idB L qep T hnc1 hCap (fwhToAnsInp .v0) rfl (.cons x ρ) hc') fun c0 hopt =>
      liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt)
        (liftSessReC_bind_uncond_qpred (fig8SmWireBij ℓ Pt)
          (liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _ (queriesIn_false_evalCKSAtomicC idA idB _) _) fun r? =>
          liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
            (fun _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ _)
            (fun r0 _ => semResyncAtomicC_qpred A idA idB L qep T hnc hCap _ rfl (.cons r0 (.cons r? (.cons c0 (.cons x ρ)))) (hhon c0 hopt)))
        (semFwdAnswerAtomicC_qpred A idA idB L qep T hnc1 hCap (fwhToAnsInp .v1) rfl (.cons c0 (.cons x ρ)) hc')

private theorem recvSameBranchAtomicC_qpred {W_cap q j n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (qc : F8QC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {ρ₀ : Env [recvSameInpT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
      F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep x.1.1 ∧ x.2.2.1.length ≤ W_cap ∧
      x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60 ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0))
    (hρ₀ : EnvFitsW w (aEnc ℓ Pt) ρ₀) :
    F8QFit (n := n) A (recvSameBranchAtomicC idA idB L qep B_cap T Kc .v0) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩)
  obtain ⟨hSatFull, hNatBase, hWlen, hLctLt60, hLctLen, hHonOpt⟩ := hp₀
  have hLctLeNc : x0.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) := (le_of_lt hLctLt60).trans (Nat.le_add_right _ _)
  dsimp only [recvSameBranchAtomicC]
  refine liftSessReC_ret_bind_qFree_qpred (fig8SmWireBij ℓ Pt) rfl ?_
  let ρ₁ : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] := .cons x0 (.cons x0 .nil)
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₁) ?_
  let P1 : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] → Prop := fun ρ' => envHd ρ' = x0
  let csE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] (.list (ghostChainT ℓ Pt)) := pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)
  have hcs0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 csE)
      (fun _ cs => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) cs) 0 :=
    noGrow_sessOK _ rfl fun ρ' hp' _ => by
      rcases ρ' with (_ | ⟨x, _⟩); have hxEq : x = x0 := hp'; rw [hxEq]
      let b0 : Bool := x0.2.1; change Sat _ _ _ (if b0 = true then x0.1.1.2.2.2.2.2.1.2 else x0.1.1.2.2.2.2.2.1.1)
      cases b0
      · exact hSatFull.1.2.2.2.2.2.1.1
      · exact hSatFull.1.2.2.2.2.2.1.2
  have hgE := sessOK_qFree_with_eq (W := Fig8G Pt ℓ) rfl
    (getChainDE_sessOK hw64 (natCap j) hcs0 (noGrow_sessOK (P := P1) (rsmCi .v0) rfl (fun _ _ _ => trivial)))
  have hgEpLt : ∀ ρ', P1 ρ' → ((getChainDE csE (rsmCi .v0)).eval ρ').2.1 < 2 ^ 60 := by
    rintro (_ | ⟨x, tl⟩) hp'; have hxEq : x = x0 := hp'; rw [hxEq]
    let ρx : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] := .cons x0 tl
    have hcsLen : (csE.eval ρx).length ≤ 5 := by
      let b0 : Bool := x0.2.1; change (if b0 = true then x0.1.1.2.2.2.2.2.1.2 else x0.1.1.2.2.2.2.2.1.1).length ≤ 5
      cases b0
      · exact hSatFull.1.2.2.2.2.2.1.1.1
      · exact hSatFull.1.2.2.2.2.2.1.2.1
    have hcsLt : ∀ gc ∈ csE.eval ρx, gc.2.1 < 2 ^ 60 := by
      let b0 : Bool := x0.2.1; change ∀ gc : (ghostChainT ℓ Pt).denote, gc ∈ (if b0 = true then x0.1.1.2.2.2.2.2.1.2 else x0.1.1.2.2.2.2.2.1.1) → gc.2.1 < 2 ^ 60
      cases b0
      · exact hNatBase.2.2.1
      · exact hNatBase.2.2.2.1
    change ((getChainDE csE (rsmCi .v0)).eval ρx).2.1 < 2 ^ 60
    rw [getChainDE, eval_listGetDConstE 5 csE (rsmCi .v0) (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) ρx hcsLen]
    exact getD_chain_epoch_lt (csE.eval ρx) ((rsmCi .v0).eval ρx) hcsLt
  have hgENat : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (getChainDE csE (rsmCi .v0)))
      (fun _ (g : (ghostChainT ℓ Pt).denote) => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp (natCap j)) g ∧ g.2.1 < 2 ^ 60) 0 :=
    hgE.conseq (fun _ h => h) (fun ρ' _ hp' h => ⟨h.1, h.2 ▸ hgEpLt ρ' hp'⟩) le_rfl
  have hgT := liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1) ∧ t < 2 ^ 60)
    (liftSessReE_snd_sessOK (Q₂ := fun _ (p : ℕ × ℕ × List ℕ) => p.1 ≤ natCap j ∧ p.1 < 2 ^ 60)
      hgENat (fun _ _ h => ⟨h.1.2.1, h.2⟩)) (fun _ _ h => ⟨h.1.trans hncLe, h.2⟩)
  let Qc : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ c' => GoodRecvCt W_cap (natCap (j + 1)) c'
  have hfb := (liftSessReE_pair_sessOK
    (liftSessReE_pair_sessOK hgT (noGrow_sessOK (P := P1) (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) op) (poT? (rsmParsed .v0)) rfl (fun _ _ _ => sat_optPt hPt _)))
    (noGrow_sessOK (P := P1) (Q := fun _ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => lct.1 ≤ natCap (j + 1) ∧ lct.1 < 2 ^ 60 ∧ lct.2.1.1.length ≤ x0.2.2.1.length)
      (poLct (rsmParsed .v0)) rfl fun ρ' hp' _ => by rcases ρ' with (_ | ⟨x, _⟩); have hxEq : x = x0 := hp'; rw [hxEq]; exact ⟨hLctLeNc, hLctLt60, hLctLen⟩)).conseq
    (Q' := Qc) (B' := 0) (fun _ h => h) (fun _ _ _ ⟨⟨⟨htLe, htLt⟩, hT1⟩, hlctLe, hlctLt, hlctLen⟩ =>
      ⟨⟨⟨htLe, hT1⟩, hlctLe, ⟨sat_bytes32_of_len_le (hlctLen.trans hWlen), sat_u64 _⟩, sat_bv256 _⟩, ⟨htLt, hlctLt⟩⟩) (by omega)
  have hmkC := (mkCE_pred_sessOK hw64 hw192 Qc
    (noGrow_sessOK (P := P1) (rsmHonest .v0) rfl fun ρ' hp' _ c0 hc0 => by
      rcases ρ' with (_ | ⟨x, _⟩); have hxEq : x = x0 := hp'; rw [hxEq] at hc0
      obtain ⟨hs0, hn0⟩ := hHonOpt c0 hc0; exact ⟨⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩, hn0⟩)
    hfb).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega : 0 + 0 + 16000 ≤ 16000)
  have hz := fun {t : Ty (atomicSig ℓ Pt)} (e : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P1) (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  have hfwdInp := (liftSessReE_pair_sessOK (hz (rsmSC .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmQ .v0) rfl)
    (liftSessReE_pair_sessOK (hz (rsmW .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmIsDel .v0) rfl)
      (liftSessReE_pair_sessOK (hz (.some (rsmCi .v0)) rfl) (liftSessReE_pair_sessOK (hz (poPk (rsmParsed .v0)) rfl)
        (liftSessReE_pair_sessOK (hz (poPq' (rsmParsed .v0)) rfl) (liftSessReE_pair_sessOK (hz (rsmHonest .v0) rfl) hmkC)))))))).conseq
    (Q' := fun _ (y : (fwdHookInpT ℓ Pt).denote) => (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0) ∧ GoodRecvCt W_cap (natCap (j + 1)) y.2.2.2.2.2.2.2.2)
    (fun _ h => h) (fun ρ' _ hp' ⟨_, _, _, _, _, _, _, hhonEq, hcWire⟩ => by
      rcases ρ' with (_ | ⟨x, _⟩); have hxEq : x = x0 := hp'; rw [hxEq] at hhonEq; exact ⟨fun c0 hc0 => hHonOpt c0 (hhonEq.symm.trans hc0), hcWire⟩) le_rfl
  exact semFwdHookAtomicC_qpred A idA idB L qep B_cap T Kc hnc1 hCap _ hfwdInp rfl ⟨hρ₀.1, hρ₀⟩

private theorem recvNew_ep1_sessOK {q j qep : ℕ} (hw64 : 64 ≤ w) (hqep60 : qep + 2 < 2 ^ 60) {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (qc : F8QC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    (hncFit : Fits w (natCap (j + 1))) (inp0 : (recvNewInpT ℓ Pt).denote)
    (hSatFull : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) inp0.1)
    (hNatBase : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep inp0.1.1) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ' : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] => envHd (envTl (envTl ρ')) = inp0)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
      (fun _ ep1 => ep1 ≤ natCap (j + 1) ∧ ep1 < 2 ^ 60) 0 := by
  have h1fit : Fits w 1 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw64)
  have hnc1Step : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  let epE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] .nat := pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))
  have hnoAdd : noOpE (.add epE (.nat 1)) = true := by dsimp only [noOpE]; simp [noOpE_of_noGrowE epE rfl]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoAdd)]
  have hEv : ∀ ρ' : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt], envHd (envTl (envTl ρ')) = inp0 →
      (epE.eval ρ' : ℕ) ≤ natCap j ∧ (epE.eval ρ' : ℕ) ≤ qep + 1 := by
    rintro (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩) hp'; have hx2 : x2 = inp0 := hp'; rw [hx2]
    let b0 : Bool := inp0.2.1
    change (if b0 = true then inp0.1.1.1.2.2.1.2 else inp0.1.1.1.2.2.1.1) ≤ natCap j ∧
      (if b0 = true then inp0.1.1.1.2.2.1.2 else inp0.1.1.1.2.2.1.1) ≤ qep + 1
    cases b0
    · exact ⟨hSatFull.1.1.2.2.1.1, hNatBase.1.1⟩
    · exact ⟨hSatFull.1.1.2.2.1.2, hNatBase.1.2⟩
  refine SessOK.ret A _
    (fun ρ' hp' _ => ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) epE rfl ρ', h1fit, fits_mono ((Nat.add_le_add_right (hEv ρ' hp').1 1).trans hnc1Step) hncFit⟩)
    (fun ρ' hp' _ => ⟨(Nat.add_le_add_right (hEv ρ' hp').1 1).trans hnc1Step, lt_of_le_of_lt (Nat.add_le_add_right (hEv ρ' hp').2 1) hqep60⟩)
    (fun ρ' _ _ => le_of_eq (exprWork_of_noOpE _ _ hnoAdd ρ'))

private theorem recvNew_c'_hon_sessOK {W_cap j : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (qc : F8QC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    (inp0 : (recvNewInpT ℓ Pt).denote) (hWlen : inp0.2.2.1.length ≤ W_cap)
    (hLctLt60 : inp0.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60) (hLctLen : inp0.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ inp0.2.2.1.length)
    (hHonOpt : ∀ c0, inp0.2.2.2.2.2 = some c0 → GoodRecvCt W_cap (natCap j) c0)
    (hep1_ok : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ' : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] => envHd (envTl (envTl ρ')) = inp0)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
      (fun _ ep1 => ep1 ≤ natCap (j + 1) ∧ ep1 < 2 ^ 60) 0) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ' : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] => envHd (envTl (envTl ρ')) = inp0)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.ite (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v2))))) (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
          .none (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (fun _ opt => ∀ c0, opt = some c0 → GoodRecvCt W_cap (natCap j) c0) 0 ∧
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ' : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] => envHd (envTl (envTl ρ')) = inp0)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.ite (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v2))))) (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
          (.pair (.pair (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)) (.some .v0)) (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))))
          (mkCAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
            (.snd (.snd (.snd (.snd (.snd .v2))))) (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)) (.some .v0)
            (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))))))
      (fun _ c' => GoodRecvCt W_cap (natCap (j + 1)) c') 16000 := by
  let P2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → Prop := fun ρ' => envHd (envTl (envTl ρ')) = inp0
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hev2 := recvNewEvictedE_sessOK
    (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2) (Q := fun _ _ => True) (.snd (.snd (.snd (.snd (.snd .v2))))) rfl (fun _ _ _ => trivial))
    (hep1_ok.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  let Qc2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop := fun _ c' => GoodRecvCt W_cap (natCap (j + 1)) c'
  have hfb2 := (liftSessReE_pair_sessOK
    (liftSessReE_pair_sessOK hep1_ok (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2) (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) op) (.some .v0) rfl (fun _ _ _ => sat_optPt hPt _)))
    (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2)
      (Q := fun _ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => lct.1 ≤ natCap (j + 1) ∧ lct.1 < 2 ^ 60 ∧ lct.2.1.1.length ≤ W_cap)
      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))) rfl fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩); have hx2 : x2 = inp0 := hp'; rw [hx2]
        exact ⟨(le_of_lt hLctLt60).trans (Nat.le_add_right _ _), hLctLt60, hLctLen.trans hWlen⟩)).conseq
    (Q' := Qc2) (B' := 0) (fun _ h => h) (fun _ _ _ ⟨⟨⟨htLe, htLt⟩, hT1⟩, hlctLe, hlctLt, hlctW⟩ =>
      ⟨⟨⟨htLe, hT1⟩, hlctLe, ⟨sat_bytes32_of_len_le hlctW, sat_u64 _⟩, sat_bv256 _⟩, ⟨htLt, hlctLt⟩⟩) (by omega)
  have hmkC2 := (mkCE_pred_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc) hw64 hw192 Qc2
    (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by
      rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩); have hx2 : x2 = inp0 := hp'; rw [hx2] at hc0
      obtain ⟨hs0, hn0⟩ := hHonOpt c0 hc0; exact ⟨⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩, hn0⟩)
    hfb2).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega : 0 + 0 + 16000 ≤ 16000)
  exact ⟨(liftSessReE_ite_sessOK (Q := fun (_ : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt]) opt => ∀ c0, opt = some c0 → GoodRecvCt W_cap (natCap j) c0)
      hev2 (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h))
      (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by
        rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩); have hx2 : x2 = inp0 := hp'; rw [hx2] at hc0; exact hHonOpt c0 hc0)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega),
    (liftSessReE_ite_sessOK (Q := Qc2) hev2 (hfb2.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le 16000)) hmkC2).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega : (0 + 0) + 16000 ≤ 16000)⟩

private theorem recvNewOfFwdC_qpred {W_cap q j n : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    (hqep60 : qep + 2 < 2 ^ 60) {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (qc : F8QC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hncFit : Fits w (natCap (j + 1))) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {ρ₀ : Env [recvNewInpT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
      RawSnapsWF x.1.2.2.2 ∧ F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep x.1.1 ∧ x.2.2.1.length ≤ W_cap ∧
      x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60 ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → GoodRecvCt W_cap (natCap j) c0))
    (hρ₀ : EnvFitsW w (aEnc ℓ Pt) ρ₀) :
    F8QFit (n := n) A (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (semFwdHookAtomicC idA idB L qep B_cap T Kc .v0)) ρ₀ := by
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩)
  have hSatFull : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) inp0.1 := hp₀.1
  have hSnapsWF : RawSnapsWF inp0.1.2.2.2 := hp₀.2.1
  have hNatBase : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep inp0.1.1 := hp₀.2.2.1
  have hWlen : inp0.2.2.1.length ≤ W_cap := hp₀.2.2.2.1
  have hLctLt60 : inp0.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60 := hp₀.2.2.2.2.1
  have hLctLen : inp0.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ inp0.2.2.1.length := hp₀.2.2.2.2.2.1
  have hHonOpt : ∀ c0, inp0.2.2.2.2.2 = some c0 → GoodRecvCt W_cap (natCap j) c0 := hp₀.2.2.2.2.2.2
  let ρ₀ : Env [recvNewInpT ℓ Pt] := .cons inp0 .nil
  dsimp only [F8QFit, recvNewOfFwdC]
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₀) ?_
  let P0 : Env [recvNewInpT ℓ Pt] → Prop := fun ρ' => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ').1 ∧ RawSnapsWF (envHd ρ').1.2.2.2
  have hambBind := recvNewSCAmbE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc) hw64 q j hncFit
    (noGrow_sessOK (P := P0) (.fst .v0) rfl fun ρ' hp' _ => by rcases ρ' with (_ | ⟨_, _⟩); exact hp')
    (noGrow_sessOK (P := P0) (Q := fun _ _ => True) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hambBind ⟨hSatFull, hSnapsWF⟩ hρ₀ (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₀) fun sAmb _ hsAmbFit => ?_
  let ρ₁ : Env [simFullT ℓ Pt, recvNewInpT ℓ Pt] := .cons sAmb ρ₀
  have hρ₁ : EnvFitsW w (aEnc ℓ Pt) ρ₁ := ⟨hsAmbFit, hρ₀⟩
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₁) ?_
  let P1 : Env [simFullT ℓ Pt, recvNewInpT ℓ Pt] → Prop := fun ρ' => envHd (envTl ρ') = inp0
  have hscrTOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))))
      (fun _ (opt : (Ty.opt (PtT (ℓ := ℓ) (Pt := Pt))).denote) => ∀ x : (PtT (ℓ := ℓ) (Pt := Pt)).denote, opt = some x → True) 0 :=
    noGrow_sessOK (Q := fun _ (opt : (Ty.opt (PtT (ℓ := ℓ) (Pt := Pt))).denote) => ∀ x : (PtT (ℓ := ℓ) (Pt := Pt)).denote, opt = some x → True)
      _ rfl (fun _ _ _ _ _ => trivial)
  refine liftSessReC_caseOpt_qpred (fig8SmWireBij ℓ Pt) hscrTOpt (fun ρ' _ _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ')
    (fun ρ₂ hp₂ hρ₂ => ?_) rfl hρ₁
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₂) ?_
  let P2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → Prop := fun ρ' => envHd (envTl (envTl ρ')) = inp0
  have hep1_ok := recvNew_ep1_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw64 hqep60 A qc hncFit inp0 hSatFull hNatBase
  obtain ⟨hhonArg2, hc'Arg2⟩ := recvNew_c'_hon_sessOK hw64 hw192 hPt A qc inp0 hWlen hLctLt60 hLctLen hHonOpt hep1_ok
  have hz2 := fun {t : Ty (atomicSig ℓ Pt)} (e : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2) (Q := fun _ _ => True) e hng (fun _ _ _ => trivial)
  let PaFwd : (fwdHookInpT ℓ Pt).denote → Prop := fun y =>
    (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0) ∧ GoodRecvCt W_cap (natCap (j + 1)) y.2.2.2.2.2.2.2.2
  have hfwdInp2 := (liftSessReE_pair_sessOK (hz2 .v1 rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd .v2)) rfl)
    (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd .v2))) rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.snd .v2)))) rfl)
      (liftSessReE_pair_sessOK (hz2 .none rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))) rfl)
        (liftSessReE_pair_sessOK (hz2 (.fst (.fst (.snd (.snd (.snd (.snd .v2)))))) rfl) (liftSessReE_pair_sessOK hhonArg2 hc'Arg2)))))))).conseq
    (Q' := fun _ y => PaFwd y) (fun _ h => h) (fun _ _ _ ⟨_, _, _, _, _, _, _, hhonSat, hcWire⟩ => ⟨hhonSat, hcWire⟩) le_rfl
  refine callSub1C_qpred (fig8SmWireBij ℓ Pt) hfwdInp2 (fun ρf hpf hρf => ?_) hp₂.1 hρ₂
  exact semFwdHookAtomicC_qpred A idA idB L qep B_cap T Kc hnc1 hCap .v0
    (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := fun ρ' => PaFwd (envHd ρ')) .v0 rfl
      (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨_, _⟩); exact hp')) hpf hρf

private theorem parseRecv_lift_eq (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (idA idB : IdentityKey) (Bc : ℕ)
    (qBE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (pqE wE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)) :
    liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE) =
    liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB Bc qBE pqE wE) := by
  have hI : withAtomicSmp (fig8SmIface ℓ Pt) = fig8SmIface ℓ Pt := rfl
  exact congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0)
    (eq_of_heq (@Eq.rec _ (withAtomicSmp (fig8SmIface ℓ Pt))
      (fun J _ => HEq (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE)
        (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) J idA idB Bc qBE pqE wE)) HEq.rfl _ hI))

private theorem sessOK_parseRecv_fig8 {hw0 hw1 : 0 < w}
    {A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)}
    {qc : F8QC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {Q : Env Γ → (Ty.opt (parseOutT ℓ Pt)).denote → Prop}
    {Bparse : ℕ} {idA idB : IdentityKey} {Bc : ℕ}
    {qBE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool}
    {pqE wE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)}
    (h : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw1 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw1
        (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE)) Q Bparse) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB Bc qBE pqE wE)) Q Bparse := by
  cases Subsingleton.elim hw1 hw0; exact (parseRecv_lift_eq hw0 idA idB Bc qBE pqE wE) ▸ h

omit [BitCodec Pt] [SampleableType Pt] in
private theorem honestLookupE_eq_honestFindE {Lq : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    (sCE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (simFullT ℓ Pt))
    (qBE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ .bool)
    (wE : Expr (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (B 32)) :
    honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) Lq sCE qBE wE =
      honestFindE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) Lq sCE qBE wE := rfl

set_option maxHeartbeats 400000 in
private theorem recvHookOfBranchesC_qpred_of_branches {W_cap qep q j n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (qc : F8QC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (sameBranchC : Comp (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp (F8Op (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt))
    (hsame : ∀ ρs : Env [recvSameInpT ℓ Pt],
      (let x := envHd ρs; Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
        F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep x.1.1 ∧ x.2.2.1.length ≤ W_cap ∧
        x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60 ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
        (∀ c0, x.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0)) →
      EnvFitsW w (aEnc ℓ Pt) ρs → F8QFit (n := n) A sameBranchC ρs)
    (hnew : ∀ ρn : Env [recvNewInpT ℓ Pt],
      (let x := envHd ρn; Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧ F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep x.1.1 ∧ x.2.2.1.length ≤ W_cap ∧
        x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60 ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
        (∀ c0, x.2.2.2.2.2 = some c0 → GoodRecvCt W_cap (natCap j) c0)) →
      EnvFitsW w (aEnc ℓ Pt) ρn → F8QFit (n := n) A newBranchC ρn)
    {ρ₀ : Env [recvHookInpT ℓ Pt]}
    (hp₀ : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1 ∧ F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep (envHd ρ₀).1.1 ∧
      (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w (aEnc ℓ Pt) ρ₀) :
    F8QFit (n := n) A (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameBranchC newBranchC) ρ₀ := by
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩)
  obtain ⟨hSatFull, hSnapsWF, hHonBase, hNatBase, hWlen⟩ := hp₀
  let ρ₀ : Env [recvHookInpT ℓ Pt] := .cons inp0 .nil
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) (lt_of_lt_of_le (lt_trans (by linarith) (by norm_num : (2 : ℕ) ^ 32 < 2 ^ 64)) h2pow)
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by
    have h30 : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
    linarith) hWio
  dsimp only [F8QFit] at hsame hnew ⊢
  dsimp only [recvHookOfBranchesC]
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₀) ?_
  have hparse0 := parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hWio A qc hCrypto idA idB (2 ^ 32) (by norm_num)
    (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) _ rfl (fun _ _ _ => trivial))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) _ rfl fun ρ' hp' _ => by
      rw [hp']; let b0 : Bool := inp0.2.1
      have hpqSat : Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
          (if b0 = true then inp0.1.1.2.1.2 else inp0.1.1.2.1.1) := by
        cases b0
        · exact hSatFull.1.2.1.1
        · exact hSatFull.1.2.1.2
      exact pq_len_le_3600000_of_sat_pqShp hℓ _ hpqSat)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) _ rfl fun ρ' hp' _ => ⟨by rw [hp']; exact hWlen, rfl⟩)
  have hparseCall := sessOK_parseRecv_fig8 (hw0 := hw0) hparse0
  have hparseQ : F8QFit (n := n) A (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (fig8SmIface ℓ Pt) idA idB (2 ^ 32)
      (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))) ρ₀ := by
    dsimp only [F8QFit]; rw [← parseRecv_lift_eq hw0 idA idB (2 ^ 32) _ _ _]
    exact liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _ (queriesIn_false_parseRecvAtomicC _ idA idB (2 ^ 32) _ _ _) ρ₀
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hparseCall rfl hρ₀ hparseQ fun parseOpt hparsePost hparseFit => ?_
  let ρ₁ : Env [.opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt] := .cons parseOpt ρ₀
  refine liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) rfl (fun _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₁) fun parsed hpOpt => ?_
  have hpOpt' : parseOpt = some parsed := hpOpt
  have hparsedFit : ValFitsW w (aEnc ℓ Pt) (parseOutT ℓ Pt) parsed := by rw [hpOpt'] at hparseFit; exact hparseFit
  have hpInfo := hparsePost parsed hpOpt'
  have hlctLt60 : parsed.2.2.2.2.1 < 2 ^ 60 := lt_of_le_of_lt hpInfo.2.2.2.2.1 (by norm_num : (2 : ℕ) ^ 32 < 2 ^ 60)
  rcases hpInfo.2.2.2.2.2 with ⟨w0, hwEq, hlen8, _⟩
  have hwEq' : inp0.2.2.1 = w0 := hwEq
  have hlctLen : parsed.2.2.2.2.2.1.1.length ≤ inp0.2.2.1.length := hwEq' ▸ le_trans (Nat.le_add_right _ 8) hlen8
  let ρ₂ : Env [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt] := .cons parsed ρ₁
  have hhonLkp0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) (fun ρ' => ρ' = ρ₂)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
          (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2)))))
      (fun _ opt => ∀ c0, opt = some c0 → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
      (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) := by
    rw [honestLookupE_eq_honestFindE]
    exact (honestFindE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc)
      hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := fun ρ' => ρ' = ρ₂) (sCE := .fst .v2) (qBE := .fst (.snd .v2)) (wE := .fst (.snd (.snd .v2)))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hSatFull) (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hWlen)).conseq
      (B' := q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) (fun _ h => h) (fun _ _ _ h => h) (by linarith)
  have hhonLkp := sessOK_qFree_with_eq (W := Fig8G Pt ℓ) rfl hhonLkp0
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hhonLkp rfl ⟨hparsedFit, hparseFit, hρ₀⟩
    (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₂) fun honOpt ⟨hhonPost, hhonEq⟩ hhonFit => ?_
  have hhonWire : ∀ c0, honOpt = some c0 → GoodRecvCt W_cap (natCap j) c0 := fun c0 hc0 => by
    obtain ⟨hl, hnat0⟩ := honestLookupE_good (hhonEq.symm.trans hc0) rfl hHonBase hNatBase
    exact ⟨wireFig8CtShp_of_wireFig8CtShp (M := L_honest ℓ) (hhonPost c0 hc0) (Nat.le_trans hl hWlen), hnat0⟩
  refine liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) (by apply qFree_findChainIdxE <;> rfl) (ρ := .cons honOpt ρ₂)
    (fun _ => callSub1C_qFree_qpred (fig8SmWireBij ℓ Pt) rfl (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt)) rfl
      (hnew _ ⟨hSatFull, hSnapsWF, hNatBase, hWlen, hlctLt60, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit⟩, trivial⟩))
    (fun ci hci => callSub1C_qFree_qpred (fig8SmWireBij ℓ Pt) rfl (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt, ci)) rfl
      (hsame _ ⟨hSatFull, hNatBase, hWlen, hlctLt60, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit,
          lt_of_lt_of_le (lt_trans (findChainIdxE_eval_lt_five hci) (by norm_num : (5 : ℕ) < 2 ^ 64)) h2pow⟩, trivial⟩))

private theorem recvHookOfBranchesC_qpred {W_cap qep q j n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) {hw0 : 0 < w}
    (A : AnsPred (F8J (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0))
    (qc : F8QC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep60 : qep + 2 < 2 ^ 60) (hj : j < q)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {ρ₀ : Env [recvHookInpT ℓ Pt]}
    (hp₀ : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1 ∧ F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep (envHd ρ₀).1.1 ∧
      (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w (aEnc ℓ Pt) ρ₀) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    F8QFit (n := n) A (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp) ρ₀ := by
  intro fwdSpec sameSpec newSpec
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hnc1 : natCap (j + 1) < 2 ^ 62 := by
    dsimp only [natCap]; have := Nat.mul_le_mul_right 25010 (by linarith : j + 1 ≤ 2 ^ 32)
    have : (2 : ℕ) ^ 60 + 2 ^ 32 * 25010 < 2 ^ 62 := by norm_num
    linarith
  have hncFit : Fits w (natCap (j + 1)) := lt_of_lt_of_le (lt_trans hnc1 (by norm_num : (2 : ℕ) ^ 62 < 2 ^ 64)) h2pow
  have hsameEq : liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 sameSpec.comp =
      liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (recvSameBranchAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0) :=
    congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0) rfl
  have hnewEq : liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 newSpec.comp =
      liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0)) :=
    congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0) rfl
  exact recvHookOfBranchesC_qpred_of_branches hw64 hw192 hPt hℓ idA idB A qc hCrypto hq32 hWio
    sameSpec.comp newSpec.comp
    (fun _ hps hρs => compQFit_congr hsameEq (recvSameBranchAtomicC_qpred hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) A qc hnc1 hCap hps hρs))
    (fun _ hpn hρn => compQFit_congr hnewEq (recvNewOfFwdC_qpred hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) hqep60 A qc hnc1 hncFit hCap hpn hρn))
    hp₀ hρ₀

end WithW

end WithBitCodec

end PrivateHelpers

/-! ## §2. Exported `#51` Per-Step `sessFig8QPred` Theorems -/

/-- **F8 receive `.dl`/`.ij` arm under `sessChalQPred … (sessFig8QPred ℓ n)`.** -/
theorem simHaltedStepDispatchC_recv_qpred {ℓ w n qep qep_eff q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep60 : qep_eff + 2 < 2 ^ 60)
    (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    {P : Env (.prod .bool (.prod (B 32) .bool) ::
      [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) → Prop}
    (hP : ∀ ρ₁, P ρ₁ → F8Reach ℓ q k (envHd (envTl ρ₁)) ∧
      envHd (envTl (envTl ρ₁)) = (e2eSessionCodec ℓ Pt).qenc inp ∧
      (envHd ρ₁).2.1.length ≤ L_inj ℓ n ∧ 9 * (envHd ρ₁).2.1.length + 1 ≤ n ∧
      HonestSerLeF8 (envHd (envTl ρ₁)) ∧
      F8ChalNatInv (ℓ := ℓ) (Pt := Pt) qep_eff (envHd (envTl ρ₁))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
    let A : AnsPred J := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let Qd := sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n)
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_eff q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_eff q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep_eff q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    let recvHookC := recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp
    ∀ ρ₁, P ρ₁ → EnvFitsW w (aEnc ℓ Pt) ρ₁ →
      compQFit (I := J)
        (t := .prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
          (.bind
            (.ret
              (.ite (.snd (.snd .v0))
                (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0)))
                .none))
            (.bind (callSub1C recvHookC (.pair (.fst .v2) .v1))
              (.ret
                (.pair
                  (.pair .none (.pair (.fst .v0) .none))
                  (.pair (.snd .v0)
                    (kemOnDeliverPostAtomicE q (.fst .v2) .v1 (.fst .v0) (.snd .v3)))))))) ρ₁ := by
  have _ := hQ
  intro hw0 J A Qd fwdSpec sameSpec newSpec recvHookC ρ₁ hp₁ hρ₁
  have hw64 := hWin.1; have hw192 := hWin.2
  obtain ⟨hReach, _, hLinj, h9n, hHon, hNat⟩ := hP ρ₁ hp₁
  let W_cap := (envHd ρ₁).2.1.length; let j := q - k
  have hq1Fit : Fits w (q + 1) :=
    lt_of_lt_of_le (lt_trans (by linarith) (by norm_num : (2 : ℕ) ^ 32 < 2 ^ 64)) (Nat.pow_le_pow_right (by norm_num) hw64)
  have hWioInj : Fits w (400 * L_inj ℓ n + 2 ^ 31) := by
    refine fits_of_le_outerSessXS (qep := qep) hw64 hℓ hW ?_
    dsimp only [L_inj, L_honest, outerSessXS]
    have := Nat.div_le_self n 9; have := Nat.mul_le_mul_right ℓ (by norm_num : (2400 : ℕ) ≤ 2 ^ 20)
    have := Nat.mul_le_mul_left (2 ^ 42) (Nat.le_add_left 2 q)
    have : 400 * 2 ^ 22 + 2 ^ 31 ≤ (2 : ℕ) ^ 42 * 2 := by norm_num
    linarith
  have hWio : Fits w (400 * W_cap + 2 ^ 31) := fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hLinj) _) hWioInj
  have hW100 : Fits w (100 * L_inj ℓ n + 2 ^ 30) := fits_mono (by
    have h30 : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
    linarith) hWioInj
  let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
  have hCrypto := f8CryptoQuerySuite_opCap (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw0 (fig8AnsCap ℓ q n)
  have hjOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.ite (.snd (.snd .v0)) (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))) .none))
      (fun _ _ => True) (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) :=
    (liftSessReE_ite_sessOK (Q := fun _ _ => True) (noGrow_sessOK (.snd (.snd .v0)) rfl (fun _ _ _ => trivial))
      (findRevHonestIdxE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := A) (qc := qc) hw64 hw192 hℓ q q j (L_inj ℓ n) hq1Fit hW100
        (P := P) (honestE := ssHonest (scBase (.fst .v1))) (qBE := .fst .v0) (wE := .fst (.snd .v0)) rfl rfl rfl
        fun ρ' hp' => by
          obtain ⟨hR', _, hLi', _⟩ := hP ρ' hp'; rcases ρ' with (_ | ⟨x, _ | ⟨st, tl⟩⟩)
          exact ⟨hR'.1.1.1.2.2.2.2.1, hLi'⟩)
      ((noGrow_sessOK .none rfl (fun _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hjOpt hp₁ hρ₁ (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₁) fun jOpt _ hjOptFit => ?_
  let ρ₂ : Env (.opt .nat :: .prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) := .cons jOpt ρ₁
  have hhookArg : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) (fun ρ' => ρ' = ρ₂)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.pair (.fst .v2) .v1))
      (fun _ x => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧
        HonestSerLeBase (ℓ := ℓ) (Pt := Pt) x.1.1 ∧ F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep_eff x.1.1 ∧ x.2.2.1.length ≤ W_cap) 0 :=
    noGrow_sessOK _ rfl fun ρ' hp' _ => by
      rw [hp']; rcases ρ₁ with (_ | ⟨arg, _ | ⟨st, tl⟩⟩); exact ⟨hReach.1.1, hReach.2, hHon, hNat, le_rfl⟩
  exact liftSessReC_bind_uncond_qpred (fig8SmWireBij ℓ Pt)
    (callSub1C_qpred (fig8SmWireBij ℓ Pt) hhookArg
      (fun ρh hph hρh => recvHookOfBranchesC_qpred hw64 hw192 hPt hℓ idA idB A qc hCrypto hq32 hqep60 (by omega) hWio (cap_dl_ij_of_wireLen h9n) hph hρh)
      rfl ⟨hjOptFit, hρ₁⟩)
    (fun _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ _)

/-- **Parametric `#51` per-step `sessFig8QPred` theorem** at arbitrary `qep_eff` with
`qep_eff + 2 < 2 ^ 60` and `Fits w (qep_eff + 1)`. -/
theorem simFig8HaltedRawStepC_sessChalQPred_at {ℓ w n qep qep_eff q k : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hqep60 : qep_eff + 2 < 2 ^ 60) (hk : k < q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqepEffFit : Fits w (qep_eff + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (simHaltedT ℓ Pt).denote) (hReach : F8Reach ℓ q (k + 1) s)
    (hHon : HonestSerLeF8 s) (hNat : F8ChalNatInv (ℓ := ℓ) (Pt := Pt) qep_eff s) :
    compQFit (I := reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
          (pos_of_ramWordWindow hWin)))
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_eff q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hkq : k + 1 ≤ q := Nat.succ_le_of_lt hk
  have hfit : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil) : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) :=
    ⟨f8Reach_valFitsW hWin.1 hℓ hq32 hkq hReach, valFitsW_smQenc hWin.1 hℓ hW inp hQ, trivial⟩
  dsimp only [simFig8HaltedRawStepC, simHaltedStepDispatchC]
  rw [liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ rfl,
    liftSessReC_ite_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ rfl]
  dsimp only [compQFit]; split
  · split
    · exact simFig8HaltedStepSendC_qpred (qep := qep) (qep_eff := qep_eff) (k := k + 1)
        hWin hPt hℓ hq32 (Nat.succ_pos k) hkq hW hqepEffFit C K idA idB Dh encPt encT decT lam inp hQ
        (P := fun ρ => ρ = .cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))
        (by rintro ρ rfl; exact ⟨hReach, rfl⟩) _ rfl hfit
    · refine simFig8StepCorrC_qpred (q := q) hw0 C K Dh encPt encT decT lam _ ?_ _ _
      exact ⟨⟨trivial, trivial, (queriesIn_renameM_loc _ _ _).mpr (by simp only [simFig8StepCorrC, simFig8StepCorrBody, QueriesIn, and_true])⟩, trivial⟩
  · rename_i x hx
    have hl := extract_some_len inp hQ s x hx
    exact simHaltedStepDispatchC_recv_qpred (qep := qep) (qep_eff := qep_eff) (k := k + 1)
      hWin hPt hℓ hq32 hqep60 (Nat.succ_pos k) hkq hW C K idA idB Dh encPt encT decT lam inp hQ
      (P := fun ρ₁ => ρ₁ = .cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)))
      (by rintro ρ₁ rfl; exact ⟨hReach, rfl, hl.1, hl.2, hHon, hNat⟩) _ rfl
      ⟨⟨trivial, valFitsW_bytes_of_le (M := L_inj ℓ n) (fits_mono (by omega) (fits_wire_of_ramWidthOK hℓ hW).1) hl.1, trivial⟩, hfit⟩

/-- **`#51` `hStepQPred` Discharger** (`BankedSessionSpecsS4Sess.dynSimFig8_sessAdv1Spec`). -/
theorem simFig8HaltedRawStepC_sessChalQPred {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote)
      (t : (SessG ℓ).Domain),
      k < q → F8Reach ℓ q (k + 1) s →
      (HonestSerLeF8 s ∧ F8ChalNatInv (ℓ := ℓ) (Pt := Pt) (min qep (q + 4)) s) →
      Q_sess ℓ n t →
      compQFit (I := reSampI
          (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n))
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
            (min qep (q + 4)) q))
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) := by
  have _ := hLaw; have _ := hnMin
  intro idA idB k s t hk hR ⟨hHon, hNat⟩ ht
  obtain ⟨kPt, hk512, hkPt⟩ := hPtF
  have hqep60 : min qep (q + 4) + 2 < 2 ^ 60 := by
    have := Nat.min_le_right qep (q + 4)
    have : (2 : ℕ) ^ 32 < 2 ^ 60 := by norm_num
    omega
  exact simFig8HaltedRawStepC_sessChalQPred_at (qep := qep) (qep_eff := min qep (q + 4))
    hWin (fun p => (hkPt p).trans_le hk512) hℓ hq32 hqep60 hk hW
    (fits_mono (Nat.add_le_add_right (Nat.min_le_left _ _) 1) hqep)
    C K idA idB Dh encPt encT decT lam t ht s hR hHon hNat

end Computational.Proofs.WordRAM.Session.SimFig8QPred51
