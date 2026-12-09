/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SessionCostedFig8.BucketFSAuthZeroQueries
import Computational.Proofs.SessionCostedFig8.BucketFSAuthCostA
import Computational.Proofs.SessionCostedFig8.BucketFSAuthShort
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopAtomic
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.E2E.SessionAuthLazy
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.E2E.SessionAuthFS
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD
import Computational.Proofs.CryptoGames.SM.Theorem1.Queries
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.ReductionDsl.PubRed
import Computational.Proofs.ReductionDsl.SM.Theorem1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSplit

public section

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult withPub
  transmitQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt hp hInit)
open _root_.CryptoGames.SM (Pos GameState Record RecvResult
  healedBy ltOpt maxOpt lastLeakGuessAdmissible authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Construction (PartyState Header SchemeAdversary healEpoch
  FSMultiSpec FSMultiBook mkParties realParty sampleT)
open _root_.CryptoGames.SM.Engine (Hooks HM EState VP Ctx vSend vSendStep1 vSend_eq_bind
  vRecv vRecvStep1 vRecv_eq_bind liftH run_liftH_bind abortE commitE deliverE injectE)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl nilSpec
  eraseSt eraseSt_epoch eraseSt_idx eraseSt_tL eraseSt_trans eraseSt_chall eraseSt_comp
  eraseSt_maxAcc eraseSt_b eraseSt_win eraseSt_leaks eraseSt_corrs eraseSt_update_st
  eraseSt_safeCh eraseSt_safeInj eraseSt_inTransit eraseSt_trivial eraseSt_corrAllowed eraseSt_afterCorr
  eraseSt_record eraseSt_accept sendsIn_other eq_senderOf_of_sendsIn)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  dummyKey lChainPRG lAeadR lIdeal lFS lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalRoundTripShort
  maxForwardJumps rustLenBound)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift lazyInit multiSessSpec sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsInit fsImpl)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.Fig8SchemeBridge (badSendMsg_query_bind_step
  badSendMsg_transmit_false)
open _root_.ReductionDsl (isGameQuery)
open Computational.Proofs.E2E.SessionAuthBridge (MultiSessFsAdv multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak bucketAuthCfg
  LocalBucketAuthState LocalBucketAuthEState lookupLocalBucketAuthF rootLocalBucketAuth
  hooksLocalBucketAuth hooksLocalBucketAuthMain initLocalBucketAuth implLocalBucketAuthGen
  localAuthBucketMainPar)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (redFSAuthMultiBucketShallow
  redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  liftFSMultiBucket lookupMultiBucketF regSessMultiBucket regSessOptMultiBucket
  validGuessBucketParAuth rootFSMultiBucketAuth isHonestHdrMultiBucket hooksFSMultiBucketAuth
  initFSMultiBucketAuth implFSMultiBucketAuth redFSAuthMultiBucket)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (sIdxMain mSessMain keySlotSpec
  healedBy_imp_healEpoch_le sIdxMain_lt_mSessMain sIdxMain_inj healedBy_of_not_postLeak
  receiverOf_eq_of_sender_par ltOpt_of_healedBy_le lFS_receive_eq
  pubFsMultiImpl_transmit_run pubFsMultiImpl_corruptSender_run pubFsMultiImpl_deliver_some_run
  pubFsMultiImpl_inject_none_run pubFsMultiImpl_inject_some_run
  LeAdd LeOne leAdd_of_lhs_zero leAdd_of_le_main leAdd_of_la_one leOne_of_lhs_zero
  leAdd_bind leAdd_bind_dummy_loc leOne_bind leOne_bind_dummy_loc
  sampleVec multiFsEager_le_real isQueryBoundP_sessOffRange_of_ge_zero
  pubFsMultiImpl simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl
  pubFsMultiImpl_inl_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (mainParOut
  halted_leOne lfWin_aborted_eq_one corrs_sub_epMgmt cLoc_zero_of_receiver_corr
  SessHSt ActiveSessInvAt ActiveSessInv activeSessInv_init activeSessInv_to_phase2
  activeSessInv_corruptSender activeSessInv_transmit activeSessInv_deliver
  activeSessInv_inject_phase2 activeSessInv_inject_phase1)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot (LocalMainSlotState
  SlotHM LocalMainSlotEState vRecv_localMain_pure deliverE_localMain_pure injectE_localMain_pure
  sim_sampleT_lImpl sampleOrSlot lookupLocalMainSlotF rootLocalMainSlot hooksLocalMainSlot
  initLocalMainSlot implLocalMainSlot localAuthBucketMainSlot
  keySlotFixedImpl localAuthBucketMainPar_eq_eager_ks sim_sampleT_fixed)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopAtomic (
  redFSAuthMultiBucket_main_atomic_eq)

/-! ## 0. Shared Coupling Invariant & Continuation Runners -/

private theorem sim_sampleT_run_of_inl {ι S : Type} {G : OracleSpec.{0, 0} ι} {α : Type} [SampleableType α]
    (impl : QueryImpl (unifSpec + G) (StateT S ProbComp))
    (hinl : ∀ (n : ℕ) (s : S), (impl (.inl n)).run s = (($ᵗ Fin (n + 1) : ProbComp _) >>= fun u => pure (u, s))) (st : S) :
    (simulateQ impl (sampleT (tspec := G) α)).run st = (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) := by
  suffices h1 : ∀ (oa : ProbComp α), (simulateQ impl (liftM oa : OracleComp (unifSpec + G) α)).run st = (oa >>= fun a => pure (a, st)) from h1 ($ᵗ α)
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t k ih =>
    change (simulateQ impl ((liftM (OracleSpec.query (spec := unifSpec + G) (.inl t)) : OracleComp (unifSpec + G) _) >>= fun u => (liftM (k u) : OracleComp (unifSpec + G) α))).run st = _
    rw [simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]; rw [StateT.run_bind, hinl]
    change (($ᵗ Fin (t + 1) : ProbComp _) >>= fun u => pure (u, st)) >>= _ = ((liftM (OracleSpec.query (spec := unifSpec) t) : ProbComp _) >>= k) >>= _
    simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u

private abbrev Pl (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
private abbrev Ct := ℕ × LibsignalCiphertextWithSalt32
private abbrev LocVP (Pt : Type) := VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
private abbrev SideVP (Pt : Type) := VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
private abbrev LocCtx (Pt : Type) (ℓ : ℕ) := Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (Pl ℓ) Ct
private abbrev SideCtx (Pt : Type) (ℓ : ℕ) := Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) (Pl ℓ) Ct
private abbrev LocHSt (Pt : Type) := LocalMainSlotState Pt (BitVec 256) (BitVec 256) Pt
private abbrev MultiHSt (Pt : Type) := FSMultiBucketAuthState Pt (BitVec 256) (BitVec 256) Pt Ct
private abbrev ActMap := ℕ → Option (RatchetSenderState (BitVec 256) × RatchetReceiverState (BitVec 256) (BitVec 256))
private abbrev PubSt (Pt : Type) (ℓ : ℕ) := (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)
private abbrev locFS {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
private abbrev LocESt (Pt : Type) (ℓ : ℕ) := EState (LocVP Pt) (Pl ℓ) (Header Pt × Ct) (LocHSt Pt)
private abbrev SideESt (Pt : Type) (ℓ : ℕ) := EState (SideVP Pt) (Pl ℓ) (Header Pt × Ct) (MultiHSt Pt)

private theorem sim_sampleT_pubFs_run {Pt : Type} {ℓ : ℕ} {α : Type} [SampleableType α]
    (impl : QueryImpl (_root_.CryptoVerification.E2E.Signed.SessionFS.fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT (SessHSt Pt ℓ) ProbComp))
    (st : PubSt Pt ℓ) :
    (simulateQ (pubFsMultiImpl impl) (sampleT (tspec := FSMultiSpec (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) Pt (Pl ℓ) Ct) α)).run st =
    (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) :=
  sim_sampleT_run_of_inl (pubFsMultiImpl impl) (fun n s => pubFsMultiImpl_inl_run impl n s) st

private structure CoupledInv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ q qep : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) (bs : ℕ → Bool) (phase1 : Bool) (rem : ℕ)
    (actEp : ActMap) (esLoc : LocESt Pt ℓ) (esM esL : SideESt Pt ℓ) (winEp : Option ℕ) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  habort_loc : esLoc.abort = false
  habort_M : esM.abort = false
  hwin_loc : esLoc.g.win = false
  hwe : winEp = none
  herase : eraseSt esM.g = eraseSt esLoc.g
  hep_le : ∀ Q, esLoc.g.epoch Q ≤ esLoc.g.epoch Q.other + 1
  hep_sends : ∀ Q, esLoc.g.epoch Q.other < esLoc.g.epoch Q → Q.sendsIn (esLoc.g.epoch Q) = true
  hphase1 : phase1 = true → postLeak tL esLoc.g = false ∧ esL = esM ∧ esM.h.lfWin = false ∧
    (∀ t0, actEp t0 ≠ none → ((esM.h.book (sIdxMain q tL t0)).getD {}).sCorr = false)
  hphase2 : phase1 = false → ∃ cur, esLoc.g.tL = some cur ∧ ltOpt tL cur = true ∧ ∀ t0, actEp t0 ≠ none → t0 ≤ cur
  hparty_id : ∀ P, (esLoc.g.st P).id = P ∧ (esM.g.st P).id = P
  hparty_tcur : ∀ P, (esLoc.g.st P).tcur = esLoc.g.epoch P ∧ (esM.g.st P).tcur = (esLoc.g.st P).tcur
  hparty_base : ∀ P, (esM.g.st P).γ = (esLoc.g.st P).γ ∧ (esM.g.st P).curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ (esM.g.st P).root = (esLoc.g.st P).root
  htcur_le : ∀ P, (esLoc.g.st P).tcur + rem ≤ q
  hvR_gt : ∀ P t, (esLoc.g.st P).tcur < t → (esLoc.g.st P).vR t = none ∧ (esM.g.st P).vR t = none
  hvS : ∀ P, match (esLoc.g.st P).vS with
    | none => (esM.g.st P).vS = none ∧ P.sendsIn (esLoc.g.st P).tcur = false
    | some ss => ∃ ts, ts ≤ (esLoc.g.st P).tcur ∧ P.sendsIn ts = true ∧
      (P.sendsIn (esLoc.g.st P).tcur = true → ts = (esLoc.g.st P).tcur) ∧
      match actEp ts with
      | none => (esM.g.st P).vS = some (.inl ss)
      | some (ssA, _) => ss = ssA ∧ (esM.g.st P).vS = some (.inr (sIdxMain q tL ts))
  hvR : ∀ P t, match (esLoc.g.st P).vR t with
    | none => (esM.g.st P).vR t = none
    | some rs => P.sendsIn t = false ∧ t ≤ (esLoc.g.st P).tcur ∧ match actEp t with
      | none => (esM.g.st P).vR t = some (.inl rs)
      | some (_, rsA) => rs = rsA ∧ (esM.g.st P).vR t = some (.inr (sIdxMain q tL t))
  hcache : ∀ t, (esLoc.h.loc.cache t = none ∧ esM.h.cache t = none) ∨
    (1 ≤ t ∧ t ≤ (esLoc.g.st (Party.senderOf t)).tcur ∧ ∃ Tc σc kVal, esLoc.h.loc.cache t = some (Tc, σc, kVal) ∧
      match actEp t with
      | none => esM.h.cache t = some (Tc, σc, kVal, none)
      | some (_, rsA) => kVal = ks (sIdxMain q tL t) ∧ (∃ kM, esM.h.cache t = some (Tc, σc, kM, some (sIdxMain q tL t))) ∧
          ((esLoc.g.st (Party.receiverOf t)).vR t = none → rsA = (locFS C ℓ encT idOf).initReceiver kVal))
  hfuture : ∀ t, (esLoc.g.st (Party.senderOf t)).tcur < t →
    actEp t = none ∧ esLoc.h.loc.cache t = none ∧ esM.h.cache t = none ∧
    esLoc.h.loc.fTable t = [] ∧ esM.h.fTable t = [] ∧ esM.h.sessions t = []
  hact : ∀ t0 ssLoc rsLoc, actEp t0 = some (ssLoc, rsLoc) →
    healEpoch tL ≤ t0 ∧ t0 ≤ qep + 1 ∧ validGuessBucketParAuth 1 tL par t0 = true ∧
    t0 ≤ (esLoc.g.st (Party.senderOf t0)).tcur ∧
    let sIdx := sIdxMain q tL t0; let bk := (esM.h.book sIdx).getD {}
    ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssLoc rsLoc bk (tblM sIdx) (tblL sIdx) ∧
    ((esLoc.g.st (Party.senderOf t0)).tcur = t0 → esLoc.g.idx (Party.senderOf t0) = bk.fsCount) ∧
    bk.fsTrans = (esLoc.g.trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))
  hunalloc : ∀ sIdx, sIdx < mSessMain q qep tL →
    (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx → actEp t0 = none) →
    esLoc.h.usedSlot sIdx = false ∧ esM.h.book sIdx = none ∧
    tblM sIdx = hInit (bs sIdx) (.seed (ks sIdx)) ∧ (phase1 = true → tblL sIdx = hInit (bs sIdx) (.seed (ks sIdx)))
  htrans : ∀ r ∈ esLoc.g.trans, r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧ r.pos.epoch ≤ (esLoc.g.st r.pos.sender).tcur

private theorem activeSessInv_any_to_phase2 {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {phase1 : Bool} {k : BitVec 256} {ssLoc : RatchetSenderState (BitVec 256)} {rsLoc : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {bk : FSMultiBook Pt Ct} {sM sL sL' : SessHSt Pt ℓ} (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL) :
    ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM sL' :=
  let ⟨stR, h⟩ := hinv; ⟨stR, { h with syncRML := fun hp1 => Bool.noConfusion hp1 }⟩

private theorem CoupledInv.mono_rem {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ q qep : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256} {bs : ℕ → Bool} {phase1 : Bool} {rem rem' : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CoupledInv C ℓ q qep encT idOf tL par ks bs phase1 rem actEp esLoc esM esL winEp tblM tblL) (hrem : rem' ≤ rem) :
    CoupledInv C ℓ q qep encT idOf tL par ks bs phase1 rem' actEp esLoc esM esL winEp tblM tblL :=
  { hinv with htcur_le := fun P => (Nat.add_le_add_left hrem _).trans (hinv.htcur_le P) }

private theorem CoupledInv.swap_false {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ q qep : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256} {bs : ℕ → Bool} {rem : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL esL' : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL tblL' : ℕ → SessHSt Pt ℓ}
    (hinv : CoupledInv C ℓ q qep encT idOf tL par ks bs false rem actEp esLoc esM esL winEp tblM tblL) :
    CoupledInv C ℓ q qep encT idOf tL par ks bs false rem actEp esLoc esM esL' winEp tblM tblL' :=
  { hinv with
    hphase1 := fun h => Bool.noConfusion h
    hact := fun t0 ss0 rs0 ha => let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv.hact t0 ss0 rs0 ha; ⟨h1, h2, h3, h4, activeSessInv_any_to_phase2 C ℓ encT idOf h5, h6, h7⟩
    hunalloc := fun sIdx hlt hun => let ⟨hu1, hu2, hu3, _⟩ := hinv.hunalloc sIdx hlt hun; ⟨hu1, hu2, hu3, fun h => Bool.noConfusion h⟩ }

private abbrev Fig8Dom (Pt : Type) (ℓ : ℕ) := unifSpec + _root_.CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)
private abbrev Fig8Adv (Pt : Type) (ℓ : ℕ) := OracleComp (Fig8Dom Pt ℓ) Bool
private abbrev pubImpl {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (ℓ : ℕ) (la : Bool) :=
  pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la))

private def runLocCont {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (oa : Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (winEp : Option ℕ) : ProbComp Bool :=
  simulateQ (keySlotFixedImpl ks) (do
    let (_, es, we) ← (simulateQ (implLocalMainSlot (hooksLocalMainSlot (dhScheme Dh) (rootPRNG C.F encPt) (locFS C ℓ encT idOf) 1 q qep (mSessMain q qep tL) tL par)
      1 qep (locFS C ℓ encT idOf).maxSkip tL) oa).run (esLoc, winEp)
    return mainParOut 3 tL par es we)

private def runSideContSt_r71tx {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) (oa : Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (winEp : Option ℕ) (stP : PubSt Pt ℓ) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubImpl C encT idOf ℓ la) (do
    let (_, es, we) ← (simulateQ (implFSMultiBucketAuth (hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (locFS C ℓ encT idOf) 1 qep true tL par la)
      1 qep (locFS C ℓ encT idOf).maxSkip true tL) oa).run (esS, winEp)
    if la then return es.h.lfWin else return mainParOut 3 tL par es we)).run stP

private def runSideCont {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) (oa : Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) : ProbComp Bool :=
  runSideContSt_r71tx C Dh encPt encT idOf ℓ q qep tL par la oa esS winEp (fun _ => false, tbl)

private theorem runSideContSt_eq_r71tx {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) (oa : Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    runSideContSt_r71tx C Dh encPt encT idOf ℓ q qep tL par la oa esS winEp (fun _ => false, tbl) =
      runSideCont C Dh encPt encT idOf ℓ q qep tL par la oa esS winEp tbl := rfl

private theorem evalDist_bind_const_true_r71tx {α : Type} (mx : ProbComp α) (my : ProbComp Bool) :
    𝒟[mx >>= fun _ => my] {true} = 𝒟[my] {true} := by
  let _ : MeasurableSpace α := ⊤; have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]

private theorem leAdd_bind_dummy_rhs_r71tx {α : Type} [SampleableType α] {cLoc : ProbComp Bool} {fM fL : α → ProbComp Bool}
    (h : ∀ x, LeAdd cLoc (fM x) (fL x)) : LeAdd cLoc (($ᵗ α : ProbComp α) >>= fM) (($ᵗ α : ProbComp α) >>= fL) := by
  unfold LeAdd; rw [← evalDist_bind_const_true_r71tx ($ᵗ α) cLoc]; exact leAdd_bind ($ᵗ α) fun a _ => h a

private theorem run_stateT_lift_r71tx {σ : Type} {m : Type → Type} [Monad m] {α : Type} (c : m α) (s : σ) :
    (StateT.lift c).run s = (c >>= fun a => pure (a, s)) := rfl

private theorem sim_slot_pos_run_r71tx {T Sig I : Type} (ks : ℕ → BitVec 256) (M_sess : ℕ) (useSlot : Bool) (sIdx : ℕ)
    (st : LocalMainSlotState T Sig (BitVec 256) I) (hc : (useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx) = true) :
    simulateQ (keySlotFixedImpl ks) ((sampleOrSlot M_sess useSlot sIdx).run st) =
      pure (ks sIdx, { st with usedSlot := Function.update st.usedSlot sIdx true }) := by
  simp only [sampleOrSlot, hc, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind, run_stateT_lift_r71tx,
    query_eq_liftM, simulateQ_bind, simulateQ_query, simulateQ_pure, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    keySlotFixedImpl, QueryImpl.add_apply_inr, _root_.CryptoVerification.E2E.Signed.SessionRouter.fwd]; rfl

private theorem sim_slot_neg_run_r71tx {T Sig I : Type} (ks : ℕ → BitVec 256) (M_sess : ℕ) (useSlot : Bool) (sIdx : ℕ)
    (st : LocalMainSlotState T Sig (BitVec 256) I) (hc : (useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx) = false) :
    simulateQ (keySlotFixedImpl ks) ((sampleOrSlot M_sess useSlot sIdx).run st) = (($ᵗ (BitVec 256) : ProbComp _) >>= fun k => pure (k, st)) := by
  simp only [sampleOrSlot, StateT.run_bind, StateT.run_get, pure_bind, hc, Bool.false_eq_true, ↓reduceIte,
    run_stateT_lift_r71tx, simulateQ_bind, simulateQ_pure, sim_sampleT_fixed]

private theorem sendsIn_consec_false_r71tx (P : Party) (t : ℕ) (h : P.sendsIn (t + 1) = true) : P.sendsIn t = false := by
  cases P <;> cases t <;> simp [Party.sendsIn] at h ⊢ <;> omega

private theorem sendsIn_of_succ_false_r71tx (P : Party) (t : ℕ) (h : P.sendsIn (t + 1) = false) : P.sendsIn t = true := by
  cases P <;> cases t <;> simp [Party.sendsIn] at h ⊢ <;> omega

private theorem safeCh_of_not_postLeak_r71tx {St Msg C : Type} {tL : Option ℕ} {g : GameState St Msg C} {P : Party}
    (hpl : postLeak tL g = false) (hadm : lastLeakGuessAdmissible 3 tL (g.epoch P) = true) : g.safeCh 3 P = true :=
  healedBy_of_not_postLeak tL g (g.epoch P) hpl hadm

private theorem record_fields_r71tx {St Msg C : Type} (s : GameState St Msg C) (Δ : ℕ) (P : Party)
    (st' : St) (r : Record Msg C) (hidx : r.pos.idx = s.idx P + 1) :
    (s.record Δ P st' r false).st = Function.update s.st P st' ∧ (s.record Δ P st' r false).epoch = s.epoch ∧
    (s.record Δ P st' r false).idx = Function.update s.idx P (s.idx P + 1) ∧
    (s.record Δ P st' r false).trans = r :: s.trans ∧ (s.record Δ P st' r false).tL = s.tL ∧ (s.record Δ P st' r false).win = s.win :=
  ⟨rfl, rfl, congrArg (Function.update s.idx P) hidx, rfl, rfl, rfl⟩

private def vSendTailM_r71tx {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {Γ T Sig SS RS M E CCoins γV σV ssV rsV HS : Type} [Inhabited E]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV) (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (s₁ : VP γV T σV ssV rsV) (m : M) :
    HM TSpec HS (Option (VP γV T σV ssV rsV × (Header T × E))) :=
  match s₁.vS with
  | none => pure (some (s₁, ((s₁.tcur, s₁.curCkaMsg), default)))
  | some v => do match ← hk.fsSend ctx P s₁.tcur v (s₁.tcur, s₁.curCkaMsg) m none with
    | none => pure none | some (v', e) => pure (some ({ s₁ with vS := some v' }, ((s₁.tcur, s₁.curCkaMsg), e)))

private theorem vSend_run_eq_tail_r71tx {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {Γ T Sig SS RS M E CCoins γV σV ssV rsV HS : Type} [Inhabited E]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV) (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (s : VP γV T σV ssV rsV) (m : M) (r : Option CCoins) (h : HS) :
    (vSend hk ctx P s m none r).run h = ((vSendStep1 hk ctx P s r).run h >>= fun p => match p.1 with | none => pure (none, p.2) | some vp1 => (vSendTailM_r71tx hk ctx P vp1 m).run p.2) := by
  rw [vSend_eq_bind, StateT.run_bind]; exact bind_congr fun ⟨s₁?, _⟩ => by cases s₁? <;> rfl

private theorem vSend_eq_bind_tailM_r71tx {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {Γ T Sig SS RS M E CCoins γV σV ssV rsV HS : Type} [Inhabited E]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV) (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (s : VP γV T σV ssV rsV) (m : M) (r : Option CCoins) :
    vSend hk ctx P s m none r = (vSendStep1 hk ctx P s r >>= fun p => match p with | none => pure none | some vp1 => vSendTailM_r71tx hk ctx P vp1 m) := by
  rw [vSend_eq_bind]; exact bind_congr fun s₁? => by cases s₁? <;> rfl

private theorem maxOpt_ge_right_r71tx (o : Option ℕ) (x : ℕ) : x ≤ maxOpt o x := by rcases o with _ | y <;> simp [maxOpt]
private theorem maxOpt_ge_some_left_r71tx (y x : ℕ) : y ≤ maxOpt (some y) x := by simp [maxOpt]
private theorem ltOpt_mono_right_r71tx (o : Option ℕ) {x y : ℕ} (h : ltOpt o x = true) (hle : x ≤ y) : ltOpt o y = true := by
  cases o with | none => rfl | some v => simp [ltOpt] at h ⊢; omega

private theorem postLeak_epMgmt_r71dc {St Msg C : Type} (tL : Option ℕ) (s s₁ : GameState St Msg C)
    (Δ qep : ℕ) (P : Party) (bad : Bool) (hpost : postLeak tL s = true) (h : s.epMgmt Δ qep P bad = some s₁) :
    postLeak tL s₁ = true := by
  unfold GameState.epMgmt GameState.leak at h; split at h <;> split at h <;> cases h
  · split
    · cases hs : s.tL with
      | none => simp [postLeak, hs] at hpost
      | some cur => simp only [postLeak, hs] at hpost; exact ltOpt_mono_right_r71tx tL hpost (Nat.le_max_left _ _)
    · exact hpost
  · exact hpost

private theorem postLeak_afterCorr_r71dc {St Msg C : Type} (tL : Option ℕ) (s : GameState St Msg C) (P : Party)
    (hpost : postLeak tL s = true) : postLeak tL (s.afterCorr P) = true := by
  unfold GameState.afterCorr; cases hs : s.tL with
  | none => simp [postLeak, hs] at hpost
  | some cur => simp only [postLeak, hs] at hpost; exact ltOpt_mono_right_r71tx tL hpost (Nat.le_max_left _ _)

private theorem run_liftH_r71dc {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Γv T Sv SSv RSv M E HS α : Type}
    (x : HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (_root_.CryptoGames.SM.Engine.liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

private theorem bucketAuthCfg_deliverWin_r71dc {M : Type} (Δ : ℕ) (tL : Option ℕ) : (bucketAuthCfg (M := M) Δ tL).deliverWin = false := rfl
private theorem bucketAuthCfg_injectFull_r71inj {M : Type} (tL : Option ℕ) (t' : ℕ) :
    (bucketAuthCfg (M := M) 1 tL).injectFull t' = lastLeakGuessAdmissible 3 tL t' := rfl

private theorem ct_beq_iff_r71dc : ∀ (c1 c2 : Ct), (c1 == c2) = true ↔ c1 = c2
  | ⟨n1, s1, b1⟩, ⟨n2, s2, b2⟩ => by change (n1 == n2 && (s1 == s2 && b1 == b2)) = true ↔ _; simp [Bool.and_eq_true, beq_iff_eq]

private theorem hdr_beq_iff_r71dc {Pt : Type} [DecidableEq Pt] : ∀ (h1 h2 : Header Pt), (h1 == h2) = true ↔ h1 = h2
  | ⟨t1, o1⟩, ⟨t2, o2⟩ => by cases o1 <;> cases o2 <;> (change (t1 == t2 && _) = true ↔ _; dsimp only [BEq.beq, Option.instBEq, Option.instBEq.beq]; simp [Bool.and_eq_true])

private theorem beq_hdr_ct_inst_eq_r71dc {Pt : Type} [DecidableEq Pt] (p q : Header Pt × Ct) :
    @BEq.beq (Header Pt × Ct) (@instBEqProd (Header Pt) Ct inferInstance instBEqOfDecidableEq) p q = (p == q) := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  have hb : @BEq.beq Ct instBEqOfDecidableEq p2 q2 = (p2 == q2) := by rw [Bool.eq_iff_iff, ct_beq_iff_r71dc]; simp [BEq.beq]
  show (p1 == q1 && @BEq.beq Ct instBEqOfDecidableEq p2 q2) = (p1 == q1 && p2 == q2); rw [hb]

private theorem find_filter_map_trans_r71dc {Pt M : Type} [DecidableEq Pt]
    (L : List (Record M (Header Pt × Ct))) (P : Party) (c : Header Pt × Ct) (hP : P.other = Party.senderOf c.1.1)
    (htr : ∀ r ∈ L, r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch) :
    ((L.filter (fun r => r.pos.epoch == c.1.1)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))).find? (fun x => x.2 == c) =
    (L.find? (fun r => r.pos.sender == P.other && decide (r.ct = c))).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    rcases htr r List.mem_cons_self with ⟨hep, hsend⟩
    have ih' := ih (fun r' hr' => htr r' (List.mem_cons_of_mem _ hr'))
    by_cases hct : r.ct = c
    · subst hct; have h3 : ((r.ct.1, r.ct.2) == r.ct) = true := by change (r.ct.1 == r.ct.1 && r.ct.2 == r.ct.2) = true; simp [hdr_beq_iff_r71dc, ct_beq_iff_r71dc]
      simp [hep, hsend, hP, h3]
    · by_cases he : (r.pos.epoch == c.1.1) = true
      · have hne2 : ((r.ct.1, r.ct.2) == c) = false := by
          change (r.ct.1 == c.1 && r.ct.2 == c.2) = false; cases hbeq : (r.ct.1 == c.1 && r.ct.2 == c.2) with
          | false => rfl | true => simp only [Bool.and_eq_true, hdr_beq_iff_r71dc, ct_beq_iff_r71dc] at hbeq; exact False.elim (hct (Prod.ext hbeq.1 hbeq.2))
        simp [he, hct, hne2, ih']
      · simp only [Bool.not_eq_true] at he; simp [he, hct, ih']

private theorem accept_update_idem_r71dc {St Msg C : Type} (s : GameState St Msg C) (P : Party) (st' : St) (pos : _root_.CryptoGames.SM.Pos) :
    { s.accept P st' pos with st := Function.update (s.accept P st' pos).st P st' } = s.accept P st' pos := by
  have : Function.update (Function.update s.st P st') P st' = Function.update s.st P st' := funext fun Q => by by_cases hQ : Q = P <;> simp [hQ]
  cases s; simp [GameState.accept, GameState.delete, this]

private theorem eraseSt_win_true_r71inj {St₁ St₂ Msg C : Type} {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (her : eraseSt g₁ = eraseSt g₂) : eraseSt { g₁ with win := true } = eraseSt { g₂ with win := true } := by
  cases g₁; cases g₂; dsimp only [eraseSt] at her ⊢; injection her with _ h2 h3 h4 h5 h6 h7 h8 h9 _ h11 h12; congr 1

private theorem hfilt_ne_r71inj {Msg C : Type} (trans : List (Record Msg C)) (P : Party) (ep idx t0 : ℕ) (hne : ep ≠ t0) :
    ((trans.filter (fun r' => r'.pos != ⟨P.other, ep, idx⟩)).filter (fun r' => r'.pos.epoch == t0)) = trans.filter (fun r' => r'.pos.epoch == t0) := by
  rw [List.filter_comm]; apply List.filter_eq_self.mpr; intro r' hr'; rw [List.mem_filter, beq_iff_eq] at hr'
  simp only [bne_iff_ne, ne_eq]; intro hp; rw [hp] at hr'; exact hne hr'.2

private theorem hfilt_accept_r71inj {Msg T C2 : Type} (trans : List (Record Msg (Header T × C2))) (P : Party) (ep idx : ℕ)
    (hP_other : P.other = Party.senderOf ep) (htrans : ∀ r' ∈ trans, r'.pos.sender = Party.senderOf r'.pos.epoch)
    {fsTrans : List (ℕ × Header T × C2)} (htr_bk : fsTrans = (trans.filter (fun r' => r'.pos.epoch == ep)).map (fun r' => (r'.pos.idx, r'.ct.1, r'.ct.2))) :
    (((trans.filter (fun r' => r'.pos != ⟨P.other, ep, idx⟩)).filter (fun r' => r'.pos.epoch == ep)).map (fun r' => (r'.pos.idx, r'.ct.1, r'.ct.2))) =
      fsTrans.filter (·.1 != idx) := by
  rw [htr_bk, List.filter_map, List.filter_comm]; congr 1; apply List.filter_congr; intro r' hr'; rw [List.mem_filter, beq_iff_eq] at hr'
  have hsend' := htrans r' hr'.1; rw [hr'.2, ← hP_other] at hsend'; rcases r' with ⟨⟨rs', re', ri'⟩, rm', rct'⟩; rcases hr' with ⟨_, rfl⟩
  dsimp only [Function.comp_def] at hsend' ⊢; subst hsend'; rw [Bool.eq_iff_iff]; simp [bne_iff_ne]

private theorem slot_eq_loc_of_postLeak_or_halted_r71dc {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka q qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → K)
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (g0 : Ctx Γ T Sig SS RS M E) (st0 : LocalMainSlotState T Sig K I) (abort0 : Bool) (we0 : Option ℕ)
    (hPost : (abort0 || g0.win) = true ∨ postLeak tL g0 = true) :
    simulateQ (keySlotFixedImpl ks) (do
      let (_, es, we) ← (simulateQ (implLocalMainSlot (hooksLocalMainSlot cka prng fs Δcka q qep M_sess tL par) Δcka qep fs.maxSkip tL) oa).run
        ({ g := g0, h := st0, abort := abort0 }, we0)
      return mainParOut (2 + Δcka) tL par es we) =
    simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl (do
      let (_, es, we) ← (simulateQ (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.implLocalBucketAuthGen
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksLocalBucketAuthMain cka prng fs Δcka qep tL)
        Δcka qep fs.maxSkip tL false) oa).run ({ g := g0, h := st0.loc, abort := abort0 }, we0)
      return mainParOut (2 + Δcka) tL par es we) := by
  let hkLoc := hooksLocalBucketAuthMain cka prng fs Δcka qep tL; let hkSlot := hooksLocalMainSlot cka prng fs Δcka q qep M_sess tL par
  let iS := implLocalMainSlot hkSlot Δcka qep fs.maxSkip tL; let iL := implLocalBucketAuthGen hkLoc Δcka qep fs.maxSkip tL false
  induction oa using OracleComp.inductionOn generalizing g0 st0 abort0 we0 with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, mainParOut]
  | query_bind qy k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
    change (simulateQ (keySlotFixedImpl ks) (StateT.run (iS qy) ({ g := g0, h := st0, abort := abort0 }, we0)) >>= _) =
      (simulateQ lImpl (StateT.run (iL qy) ({ g := g0, h := st0.loc, abort := abort0 }, we0)) >>= _)
    rcases qy with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · have hS : (iS (.inl n)).run ({ g := g0, h := st0, abort := abort0 }, we0) =
          (liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inl n)) >>= fun u => pure (u, ({ g := g0, h := st0, abort := abort0 }, we0))) := by
        simp [iS, implLocalMainSlot, QueryImpl.add_apply_inl]
      have hL : (iL (.inl n)).run ({ g := g0, h := st0.loc, abort := abort0 }, we0) =
          (liftM (OracleSpec.query (spec := unifSpec + nilSpec) (.inl n)) >>= fun u => pure (u, ({ g := g0, h := st0.loc, abort := abort0 }, we0))) := by
        simp [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inl]
      rw [hS, hL, simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, keySlotFixedImpl, lImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, simulateQ_pure, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u g0 st0 abort0 we0 hPost
    · cases hh : (abort0 || g0.win)
      · have hpl0 : postLeak tL g0 = true := hPost.resolve_left (by simp [hh])
        cases hep : g0.epMgmt (2 + Δcka) qep P r.isSome with
        | none =>
          rw [show (iS _).run _ = pure (none, ({ g := g0, h := st0, abort := abort0 }, we0)) by dsimp only [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; simp [StateT.run_bind, StateT.run_get, pure_bind, hep],
              show (iL _).run _ = pure (none, ({ g := g0, h := st0.loc, abort := abort0 }, we0)) by dsimp only [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; simp [StateT.run_bind, StateT.run_get, pure_bind, hep]]
          simp only [pure_bind, simulateQ_pure]; exact ih none g0 st0 abort0 we0 hPost
        | some s₁ =>
          have hpl1 : postLeak tL s₁ = true := postLeak_epMgmt_r71dc tL g0 s₁ (2 + Δcka) qep P r.isSome hpl0 hep
          have hS : (iS (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run ({ g := g0, h := st0, abort := abort0 }, we0) =
              ((vSend hkSlot s₁ P (s₁.st P) m none r).run st0 >>= fun (res, h') => match res with
                | none => pure (none, ({ g := g0, h := h', abort := true }, we0))
                | some (st', ct) => pure (some ct, ({ g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false, h := h', abort := abort0 }, we0))) := by
            dsimp only [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hh, Bool.false_eq_true, ↓reduceIte, hep, StateT.run_lift, bind_assoc]
            exact bind_congr fun ⟨res, h'⟩ => by rcases res with _ | ⟨st', ct⟩ <;> simp [StateT.run_set]
          have hL : (iL (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run ({ g := g0, h := st0.loc, abort := abort0 }, we0) =
              ((vSend hkLoc s₁ P (s₁.st P) m none r).run st0.loc >>= fun (res, h') => match res with
                | none => pure (none, ({ g := g0, h := h', abort := true }, we0))
                | some (st', ct) => pure (some ct, ({ g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false, h := h', abort := abort0 }, we0))) := by
            dsimp only [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hh, Bool.false_eq_true, ↓reduceIte, hep, StateT.run_lift, bind_assoc]
            exact bind_congr fun ⟨res, h'⟩ => by rcases res with _ | ⟨st', ct⟩ <;> simp [StateT.run_set]
          rw [hS, hL, simulateQ_bind, simulateQ_bind]
          have hvSend : simulateQ (keySlotFixedImpl ks) ((vSend hkSlot s₁ P (s₁.st P) m none r).run st0) =
              (fun z : Option _ × LocalBucketAuthState T Sig K I => (z.1, { st0 with loc := z.2 })) <$>
                simulateQ lImpl ((vSend hkLoc s₁ P (s₁.st P) m none r).run st0.loc) := by
            rw [vSend_eq_bind, vSend_eq_bind]; simp only [StateT.run_bind, simulateQ_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
            have hstep1 : simulateQ (keySlotFixedImpl ks) ((vSendStep1 hkSlot s₁ P (s₁.st P) r).run st0) =
                (fun z : Option _ × LocalBucketAuthState T Sig K I => (z.1, { st0 with loc := z.2 })) <$>
                  simulateQ lImpl ((vSendStep1 hkLoc s₁ P (s₁.st P) r).run st0.loc) := by
              unfold vSendStep1; cases (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1)
              · simp
              · simp only [↓reduceIte, hkSlot, hkLoc, hooksLocalMainSlot, hooksLocalBucketAuthMain, hooksLocalBucketAuth, rootLocalMainSlot, rootLocalBucketAuth, hpl1, Bool.true_or]
                cases r with
                | none => simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_fixed, sim_sampleT_lImpl, map_eq_bind_pure_comp, Function.comp_def]
                | some c => simp [StateT.run_modify, pure_bind]
            rw [hstep1, map_eq_bind_pure_comp]; simp only [Function.comp_def, bind_assoc, pure_bind]
            refine bind_congr fun ⟨s1?, loc1⟩ => ?_; rcases s1? with _ | s1
            · simp
            · cases hvS : s1.vS <;> simp [hvS, hkSlot, hkLoc, hooksLocalMainSlot, hooksLocalBucketAuthMain, hooksLocalBucketAuth]
          rw [hvSend, bind_map_left, bind_assoc, bind_assoc]
          refine bind_congr fun ⟨res, loc'⟩ => ?_; rcases res with _ | ⟨st', ct⟩
          · dsimp only; rw [simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]; exact ih none g0 { st0 with loc := loc' } true we0 (Or.inl rfl)
          · dsimp only; rw [simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
            exact ih (some ct) (s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false) { st0 with loc := loc' } abort0 we0 (Or.inr (by simpa [postLeak, GameState.record] using hpl1))
      · have hh' : abort0 = true ∨ g0.win = true := by simpa [Bool.or_eq_true] using hh
        rw [show (iS _).run _ = pure (none, ({ g := g0, h := st0, abort := abort0 }, we0)) by simp [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hh'],
            show (iL _).run _ = pure (none, ({ g := g0, h := st0.loc, abort := abort0 }, we0)) by simp [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hh']]
        simp only [pure_bind, simulateQ_pure]; exact ih none g0 st0 abort0 we0 hPost
    · rw [show (iS _).run _ = pure (none, ({ g := g0, h := st0, abort := abort0 }, we0)) by simp [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
          show (iL _).run _ = pure (none, ({ g := g0, h := st0.loc, abort := abort0 }, we0)) by simp [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]]
      simp only [pure_bind, simulateQ_pure]; exact ih none g0 st0 abort0 we0 hPost
    · cases hh : (abort0 || g0.win)
      · have hpl0 : postLeak tL g0 = true := hPost.resolve_left (by simp [hh])
        rcases deliverE_localMain_pure cka prng fs Δcka q qep M_sess tL par (P, c) { g := g0, h := st0, abort := abort0 } with ⟨out, g', abort', htL, hdL, hdR⟩
        rw [show (iS _).run _ = pure (out, ({ g := g', h := st0, abort := abort' }, we0)) by dsimp only [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hdR]; simp,
            show (iL _).run _ = pure (out, ({ g := g', h := st0.loc, abort := abort' }, we0)) by dsimp only [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hdL]; simp]
        simp only [pure_bind, simulateQ_pure]; exact ih out g' st0 abort' we0 (Or.inr (by unfold postLeak at hpl0 ⊢; rw [htL]; exact hpl0))
      · have hh' : abort0 = true ∨ g0.win = true := by simpa [Bool.or_eq_true] using hh
        rw [show (iS _).run _ = pure (none, ({ g := g0, h := st0, abort := abort0 }, we0)) by simp [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE, hh'],
            show (iL _).run _ = pure (none, ({ g := g0, h := st0.loc, abort := abort0 }, we0)) by simp [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE, hh']]
        simp only [pure_bind, simulateQ_pure]; exact ih none g0 st0 abort0 we0 hPost
    · cases hh : (abort0 || g0.win)
      · have hpl0 : postLeak tL g0 = true := hPost.resolve_left (by simp [hh])
        rcases injectE_localMain_pure cka prng fs Δcka q qep M_sess tL par (P, c) { g := g0, h := st0, abort := abort0 } with ⟨out, g', abort', htL, hiL, hiR⟩
        let we' := if !g0.win && g'.win then some c.1.1 else we0
        rw [show (iS _).run _ = pure (out, ({ g := g', h := st0, abort := abort' }, we')) by dsimp only [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hiR]; simp [we'],
            show (iL _).run _ = pure (out, ({ g := g', h := st0.loc, abort := abort' }, we')) by dsimp only [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hiL]; simp [we']]
        simp only [pure_bind, simulateQ_pure]; exact ih out g' st0 abort' we' (Or.inr (by unfold postLeak at hpl0 ⊢; rw [htL]; exact hpl0))
      · have hh' : abort0 = true ∨ g0.win = true := by simpa [Bool.or_eq_true] using hh
        rw [show (iS _).run _ = pure (none, ({ g := g0, h := st0, abort := abort0 }, we0)) by simp [iS, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE, hh'],
            show (iL _).run _ = pure (none, ({ g := g0, h := st0.loc, abort := abort0 }, we0)) by simp [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE, hh']]
        simp only [pure_bind, simulateQ_pure]; exact ih none g0 st0 abort0 we0 hPost
    · cases hskip : (abort0 || g0.win || !(g0.corrAllowed P))
      · have hpl0 : postLeak tL g0 = true := hPost.resolve_left (by simp [Bool.or_eq_true] at hskip ⊢; tauto)
        rw [show (iS _).run _ = pure (some (realParty (g0.st P) (g0.st P).γ (g0.st P).root (g0.st P).vS (g0.st P).vR), ({ g := g0.afterCorr P, h := st0, abort := abort0 }, we0)) by
              dsimp only [iS, implLocalMainSlot, QueryImpl.add_apply_inr, hkSlot, hooksLocalMainSlot]; rw [StateT.run_bind, StateT.run_get, pure_bind]; simp [hskip],
            show (iL _).run _ = pure (some (realParty (g0.st P) (g0.st P).γ (g0.st P).root (g0.st P).vS (g0.st P).vR), ({ g := g0.afterCorr P, h := st0.loc, abort := abort0 }, we0)) by
              dsimp only [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, hkLoc, hooksLocalBucketAuthMain, hooksLocalBucketAuth]; rw [StateT.run_bind, StateT.run_get, pure_bind]; simp [hskip]]
        simp only [pure_bind, simulateQ_pure]; exact ih _ (g0.afterCorr P) st0 abort0 we0 (Or.inr (postLeak_afterCorr_r71dc tL g0 P hpl0))
      · have hskip' : (abort0 = true ∨ g0.win = true) ∨ g0.corrAllowed P = false := by simpa [Bool.or_eq_true] using hskip
        rw [show (iS _).run _ = pure (none, ({ g := g0, h := st0, abort := abort0 }, we0)) by simp [iS, implLocalMainSlot, QueryImpl.add_apply_inr, hskip'],
            show (iL _).run _ = pure (none, ({ g := g0, h := st0.loc, abort := abort0 }, we0)) by simp [iL, implLocalBucketAuthGen, QueryImpl.add_apply_inr, hskip']]
        simp only [pure_bind, simulateQ_pure]; exact ih none g0 st0 abort0 we0 hPost

section HopSplit

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (ℓ q qep : ℕ)
  (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) (bs : ℕ → Bool)

local notation "fsN" => locFS C ℓ encT idOf
local notation "hkLocN" => hooksLocalMainSlot (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 q qep (mSessMain q qep tL) tL par
local notation "hkMN" => hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 qep true tL par
local notation "pubIN" => pubImpl C encT idOf ℓ
local notation "CInv" => CoupledInv C ℓ q qep encT idOf tL par ks bs
local notation "rLoc" => runLocCont C Dh encPt encT idOf ℓ q qep tL par ks
local notation "rSide" => runSideCont C Dh encPt encT idOf ℓ q qep tL par
local notation "rSideSt" => runSideContSt_r71tx C Dh encPt encT idOf ℓ q qep tL par

private theorem runLocCont_step (i : (Fig8Dom Pt ℓ).Domain) (k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (winEp : Option ℕ) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) i) >>= k) esLoc winEp =
    (do let p ← simulateQ (keySlotFixedImpl ks) ((implLocalMainSlot hkLocN 1 qep (fsN).maxSkip tL i).run (esLoc, winEp))
        rLoc (k p.1) p.2.1 p.2.2) := by
  unfold runLocCont; rw [simulateQ_query_bind]; simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind]

private theorem runSideCont_step (la : Bool) (i : (Fig8Dom Pt ℓ).Domain) (k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) i) >>= k) esS winEp tbl =
    Prod.fst <$> (do
      let p ← (simulateQ (pubIN la) ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL i).run (esS, winEp))).run (fun _ => false, tbl)
      (simulateQ (pubIN la) (do
        let (_, es, we) ← (simulateQ (implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL) (k p.1.1)).run p.1.2
        if la then return es.h.lfWin else return mainParOut 3 tL par es we)).run p.2) := by
  unfold runSideCont runSideContSt_r71tx; rw [simulateQ_query_bind]; simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind]

private theorem lfWin_exit_leAdd {cLoc cM : ProbComp Bool} (oa : Fig8Adv Pt ℓ) (esL : SideESt Pt ℓ) (winEpL : Option ℕ) (tblL : ℕ → SessHSt Pt ℓ)
    (habort : esL.abort = true) (hlf : esL.h.lfWin = true) : LeAdd cLoc cM (rSide true oa esL winEpL tblL) := by
  refine leAdd_of_la_one ?_; unfold runSideCont runSideContSt_r71tx; simp only [↓reduceIte]
  exact lfWin_aborted_eq_one (hkMN true) 1 qep maxForwardJumps tL (pubIN true) (fun n s => pubFsMultiImpl_inl_run _ n s) oa esL winEpL (fun _ => false, tblL) habort hlf

/-! ## 1. Sub-lemmas for `BucketFSAuthBridgeHop` -/

private theorem liftFSMultiBucket_inr_run (la : Bool) (sIdx : ℕ)
    (q0 : (_root_.CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt) (Pl ℓ) Ct).Domain)
    (h : MultiHSt Pt) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubIN la) ((liftFSMultiBucket sIdx (query (spec := unifSpec + _root_.CryptoGames.FSAEAD.spec
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt) (Pl ℓ) Ct) (.inr q0))).run h)).run (fun _ => false, tbl) =
    (do let p ← (pubIN la (.inr ⟨sIdx, q0⟩)).run (fun _ => false, tbl); pure ((p.1, h), p.2)) := by
  unfold liftFSMultiBucket; rw [stateT_lift_run, query_eq_liftM, simulateQ_query]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, query_eq_liftM]
  change (simulateQ (pubIN la) ((id <$> liftM (OracleSpec.query (spec := unifSpec + FSMultiSpec
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) Pt (Pl ℓ) Ct) (.inr ⟨sIdx, q0⟩))) >>= fun u => pure (u, h))).run (fun _ => false, tbl) = _
  rw [id_map, simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
  simp only [StateT.run_bind, StateT.run_pure, simulateQ_pure]; rfl

private theorem sim_lift_transmit_run_r71tx (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (pm : Pl ℓ) (h : MultiHSt Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option Ct} {s' : SessHSt Pt ℓ}
    (htr : (_root_.CryptoGames.FSAEAD.Thm5.transmitHWith (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la)
      (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps _ _ _ ProbComp)) ((hdr, pm.1), pm.2)).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubIN la) ((liftFSMultiBucket sIdx (transmitQuery (SenderState := RatchetSenderState (BitVec 256))
      (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) hdr pm)).run h)).run (fun _ => false, tbl) =
    pure ((u, h), (fun _ => false, Function.update tbl sIdx s')) := by
  unfold transmitQuery; rw [liftFSMultiBucket_inr_run]; erw [pubFsMultiImpl_transmit_run C ℓ encT idOf la sIdx hdr pm tbl htr, pure_bind]

private theorem liftFS_corruptSender_run (sIdx : ℕ) (h : MultiHSt Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (RatchetSenderState (BitVec 256))} {s' : SessHSt Pt ℓ}
    (hstep : ((_root_.CryptoGames.FSAEAD.Thm5.corruptSenderH (lChainPRG C.F) (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _)).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubIN false) ((liftFSMultiBucket sIdx (corruptSenderQuery (SenderState := RatchetSenderState (BitVec 256))
      (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) (AssocData := Header Pt) (Message := Pl ℓ) (Ciphertext := Ct))).run h)).run (fun _ => false, tbl) =
    pure ((u, h), (fun _ => false, Function.update tbl sIdx s')) := by
  unfold corruptSenderQuery; rw [liftFSMultiBucket_inr_run]; erw [pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tbl hstep, pure_bind]

private theorem liftFS_deliver_some_run (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (ctPair : Ct) (p : LibsignalMsgPublicPart)
    (hp_pub : lPubOf protoSignalCodec ctPair.2 = some p) (h : MultiHSt Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (_root_.CryptoGames.FSAEAD.Thm5.deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
      (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps _ _ _ ProbComp)) ((hdr, p), (ctPair.1, ctPair.2))).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubIN la) ((liftFSMultiBucket sIdx (deliverQuery (SenderState := RatchetSenderState (BitVec 256))
      (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) (Message := Pl ℓ) hdr ctPair)).run h)).run (fun _ => false, tbl) =
    pure ((u.map (withPub p), h), (fun _ => false, Function.update tbl sIdx s')) := by
  rcases ctPair with ⟨i, ct⟩; unfold deliverQuery; rw [liftFSMultiBucket_inr_run]; erw [pubFsMultiImpl_deliver_some_run C ℓ encT idOf la sIdx hdr i ct p hp_pub tbl hstep, pure_bind]

private theorem liftFS_inject_none_run (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (ctPair : Ct)
    (hp_none : lPubOf protoSignalCodec ctPair.2 = none) (h : MultiHSt Pt) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubIN la) ((liftFSMultiBucket sIdx (injectQuery (SenderState := RatchetSenderState (BitVec 256))
      (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) (Message := Pl ℓ) hdr ctPair)).run h)).run (fun _ => false, tbl) =
    pure ((some .rejected, h), (fun _ => false, tbl)) := by
  rcases ctPair with ⟨i, ct⟩; unfold injectQuery; rw [liftFSMultiBucket_inr_run]; erw [pubFsMultiImpl_inject_none_run C ℓ encT idOf la sIdx hdr i ct hp_none tbl, pure_bind]

private theorem liftFS_inject_some_run (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (ctPair : Ct) (p : LibsignalMsgPublicPart)
    (hp_pub : lPubOf protoSignalCodec ctPair.2 = some p) (h : MultiHSt Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (_root_.CryptoGames.FSAEAD.Thm5.injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
      (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps _ _ _ ProbComp)) ((hdr, p), (ctPair.1, ctPair.2))).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubIN la) ((liftFSMultiBucket sIdx (injectQuery (SenderState := RatchetSenderState (BitVec 256))
      (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) (Message := Pl ℓ) hdr ctPair)).run h)).run (fun _ => false, tbl) =
    pure ((u.map (withPub p), h), (fun _ => false, Function.update tbl sIdx s')) := by
  rcases ctPair with ⟨i, ct⟩; unfold injectQuery; rw [liftFSMultiBucket_inr_run]; erw [pubFsMultiImpl_inject_some_run C ℓ encT idOf la sIdx hdr i ct p hp_pub tbl hstep, pure_bind]

private def RootPost_r71tx (t0 : ℕ) (stLoc stLoc' : LocHSt Pt) (stM stM' : MultiHSt Pt) (kLoc kM : BitVec 256) (optIdx : Option ℕ) : Prop :=
  stLoc'.loc.cache = stLoc.loc.cache ∧ stM'.cache = stM.cache ∧ stM'.book = stM.book ∧ stM'.lfWin = stM.lfWin ∧
  (∀ t, t ≠ t0 → stLoc'.loc.fTable t = stLoc.loc.fTable t ∧ stM'.fTable t = stM.fTable t ∧ stM'.sessions t = stM.sessions t) ∧
  ((optIdx = none ∧ kM = kLoc ∧ stLoc'.usedSlot = stLoc.usedSlot) ∨
   (optIdx = some (sIdxMain q tL t0) ∧ healEpoch tL ≤ t0 ∧ t0 ≤ qep + 1 ∧ validGuessBucketParAuth 1 tL par t0 = true ∧
     kLoc = ks (sIdxMain q tL t0) ∧ stLoc'.usedSlot = Function.update stLoc.usedSlot (sIdxMain q tL t0) true))

private theorem root_coupled_leAdd_r71tx (t0 : ℕ) (ik0 : Pt) (σ0 : BitVec 256) (stLoc : LocHSt Pt) (stM : MultiHSt Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (contLoc : BitVec 256 → BitVec 256 → LocHSt Pt → ProbComp Bool)
    (contM contL : BitVec 256 → BitVec 256 → Option ℕ → MultiHSt Pt → PubSt Pt ℓ → ProbComp Bool)
    (hfLoc : stLoc.loc.fTable t0 = []) (hfM : stM.fTable t0 = []) (hsesM : stM.sessions t0 = [])
    (hun : validGuessBucketParAuth 1 tL par t0 = true → t0 ≤ qep + 1 → stLoc.usedSlot (sIdxMain q tL t0) = false)
    (hpost : ∀ σ' kLoc kM optIdx stLoc' stM' stPM' stPL', stPM' = (fun _ => false, tblM) → stPL' = (fun _ => false, tblL) →
      RootPost_r71tx q qep tL par ks t0 stLoc stLoc' stM stM' kLoc kM optIdx →
      LeAdd (contLoc σ' kLoc stLoc') (contM σ' kM optIdx stM' stPM') (contL σ' kM optIdx stM' stPL')) :
    LeAdd
      (do let p ← simulateQ (keySlotFixedImpl ks) ((rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep (mSessMain q qep tL) tL par t0 false ik0 σ0).run stLoc); contLoc p.1.1 p.1.2 p.2)
      (do let p ← (simulateQ (pubIN false) ((rootFSMultiBucketAuth (T := Pt) (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (M := Pl ℓ) (E := Ct)
            (rootPRNG C.F encPt) 1 qep tL par t0 false ik0 σ0).run stM)).run (fun _ => false, tblM)
          let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 p.1.1.2.2 p.1.2; contM p.1.1.1 p.1.1.2.1 optIdx s2 p.2)
      (do let p ← (simulateQ (pubIN true) ((rootFSMultiBucketAuth (T := Pt) (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (M := Pl ℓ) (E := Ct)
            (rootPRNG C.F encPt) 1 qep tL par t0 false ik0 σ0).run stM)).run (fun _ => false, tblL)
          let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 p.1.1.2.2 p.1.2; contL p.1.1.1 p.1.1.2.1 optIdx s2 p.2) := by
  dsimp only [rootLocalMainSlot, rootFSMultiBucketAuth]
  by_cases hgt : qep + 1 < t0
  · simp only [Bool.false_or, hgt, decide_true, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, regSessOptMultiBucket]
    exact hpost _ _ _ none stLoc stM _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hle : t0 ≤ qep + 1 := by omega
    simp only [Bool.false_or, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hvg : validGuessBucketParAuth 1 tL par t0 = true
    · have hh : healedBy tL 3 t0 = true := by simp [validGuessBucketParAuth, lastLeakGuessAdmissible] at hvg; exact hvg.1
      have hhe : healEpoch tL ≤ t0 := healedBy_imp_healEpoch_le tL t0 hh; have hnotlt : ¬ (t0 < healEpoch tL) := by omega
      have hc_pos : (true && decide (sIdxMain q tL t0 < mSessMain q qep tL) && !stLoc.usedSlot (sIdxMain q tL t0)) = true := by
        simp [sIdxMain_lt_mSessMain q qep tL par t0 (by simp [hgt]) hvg, hun hvg hle]
      simp only [hvg, ↓reduceIte]
      by_cases heqH : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · have heqH_beq : (tL.isSome && (t0 == healEpoch tL)) = true := by simpa [beq_iff_eq] using heqH
        simp only [heqH, heqH_beq, ↓reduceIte, StateT.run_bind, run_stateT_lift_r71tx, simulateQ_bind, bind_assoc, sim_sampleT_fixed,
          sim_sampleT_pubFs_run, pure_bind, StateT.run_pure, simulateQ_pure, sim_slot_pos_run_r71tx ks _ true _ stLoc hc_pos,
          regSessOptMultiBucket, regSessMultiBucket, hsesM, List.not_mem_nil, List.length_nil, List.nil_append, Nat.add_zero]
        exact leAdd_bind ($ᵗ Pt) fun _ _ => leAdd_bind_dummy_rhs_r71tx fun _ =>
          hpost _ _ _ (some (sIdxMain q tL t0)) _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, fun t hne => ⟨rfl, rfl, by simp [hne]⟩, Or.inr ⟨rfl, hhe, hle, hvg, rfl, rfl⟩⟩
      · simp only [Bool.not_eq_true] at heqH; have heqH_beq : (tL.isSome && (t0 == healEpoch tL)) = false := by simpa [beq_iff_eq] using heqH
        simp only [heqH, heqH_beq, Bool.false_eq_true, ↓reduceIte, hnotlt, decide_false, Bool.not_false, lookupLocalMainSlotF, lookupMultiBucketF,
          StateT.run_bind, StateT.run_get, pure_bind, hfLoc, hfM, List.lookup_nil, simulateQ_bind, bind_assoc, sim_slot_pos_run_r71tx ks _ true _ stLoc hc_pos,
          StateT.run_modify, StateT.run_pure, simulateQ_pure, run_stateT_lift_r71tx, sim_sampleT_pubFs_run, regSessOptMultiBucket, regSessMultiBucket,
          hsesM, List.not_mem_nil, List.length_nil, List.nil_append, Nat.add_zero]
        exact leAdd_bind_dummy_rhs_r71tx fun _ =>
          hpost _ _ _ (some (sIdxMain q tL t0)) _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, fun t hne => by simp [hne], Or.inr ⟨rfl, hhe, hle, hvg, rfl, rfl⟩⟩
    · simp only [Bool.not_eq_true] at hvg; have hc_neg : (false && decide (sIdxMain q tL t0 < mSessMain q qep tL) && !stLoc.usedSlot (sIdxMain q tL t0)) = false := rfl
      simp only [hvg, Bool.false_eq_true, ↓reduceIte]
      by_cases heqH : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · have heqH_beq : (tL.isSome && (t0 == healEpoch tL)) = true := by simpa [beq_iff_eq] using heqH
        simp only [heqH, heqH_beq, ↓reduceIte, StateT.run_bind, run_stateT_lift_r71tx, simulateQ_bind, bind_assoc, sim_sampleT_fixed,
          sim_sampleT_pubFs_run, pure_bind, sim_slot_neg_run_r71tx ks _ false _ stLoc hc_neg, StateT.run_pure, simulateQ_pure, regSessOptMultiBucket]
        exact leAdd_bind ($ᵗ Pt) fun _ _ => leAdd_bind ($ᵗ (BitVec 256)) fun _ _ =>
          hpost _ _ _ none stLoc stM _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · simp only [Bool.not_eq_true] at heqH; have heqH_beq : (tL.isSome && (t0 == healEpoch tL)) = false := by simpa [beq_iff_eq] using heqH
        simp only [heqH, heqH_beq, Bool.false_eq_true, ↓reduceIte]
        by_cases hltH : t0 < healEpoch tL
        · simp only [hltH, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, regSessOptMultiBucket]
          exact hpost _ _ _ none stLoc stM _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · simp only [hltH, decide_false, Bool.not_false, ↓reduceIte, lookupLocalMainSlotF, lookupMultiBucketF, StateT.run_bind, StateT.run_get,
            pure_bind, hfLoc, hfM, List.lookup_nil, simulateQ_bind, bind_assoc, sim_slot_neg_run_r71tx ks _ false _ stLoc hc_neg,
            StateT.run_modify, StateT.run_pure, simulateQ_pure, run_stateT_lift_r71tx, sim_sampleT_pubFs_run, regSessOptMultiBucket]
          exact leAdd_bind ($ᵗ (BitVec 256)) fun _ _ =>
            hpost _ _ _ none _ _ _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, fun t hne => ⟨by simp [hne], by simp [hne], rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩

private theorem fsSend_record_coupled_r71tx (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {phase1 : Bool} {rem' : ℕ} {actEp : ActMap} (P : Party) (m : Pl ℓ) (hshort : m.1.shortB = true)
    (s₁Loc : LocCtx Pt ℓ) (s₁M : SideCtx Pt ℓ) (vp1Loc : LocVP Pt) (vp1M : SideVP Pt)
    (hLoc1 : LocHSt Pt) (hM1 : MultiHSt Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hsends_cur : P.sendsIn (s₁Loc.epoch P) = true)
    (hinv1 : CInv phase1 rem' actEp { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false } none tblM tblL) :
    ∃ vp2Loc vp2M ct hLoc2 hM2 actEp' tblM' tblL',
      simulateQ (keySlotFixedImpl ks) ((vSendTailM_r71tx hkLocN s₁Loc P vp1Loc m).run hLoc1) = pure (some (vp2Loc, ct), hLoc2) ∧
      (simulateQ (pubIN false) ((vSendTailM_r71tx (hkMN false) s₁M P vp1M m).run hM1)).run (fun _ => false, tblM) = pure ((some (vp2M, ct), hM2), (fun _ => false, tblM')) ∧
      (phase1 = true → (simulateQ (pubIN true) ((vSendTailM_r71tx (hkMN true) s₁M P vp1M m).run hM1)).run (fun _ => false, tblL) = pure ((some (vp2M, ct), hM2), (fun _ => false, tblL'))) ∧
      let recE : Record (Pl ℓ) (Header Pt × Ct) := ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩
      CInv phase1 rem' actEp' { g := s₁Loc.record 3 P vp2Loc recE false, h := hLoc2, abort := false }
        { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false }
        { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false } none tblM' tblL' := by
  let esLoc1 : LocESt Pt ℓ := { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
  let esM1 : SideESt Pt ℓ := { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
  have hvpL : esLoc1.g.st P = vp1Loc := by simp [esLoc1]
  have hvpM : esM1.g.st P = vp1M := by simp [esM1]
  have htcurL : vp1Loc.tcur = s₁Loc.epoch P := by simpa [esLoc1] using (hinv1.hparty_tcur P).1
  have htcurM : vp1M.tcur = vp1Loc.tcur := by simpa [esLoc1, esM1] using (hinv1.hparty_tcur P).2
  have hγM : vp1M.γ = vp1Loc.γ := by simpa [esLoc1, esM1] using (hinv1.hparty_base P).1
  have hcurM : vp1M.curCkaMsg = vp1Loc.curCkaMsg := by simpa [esLoc1, esM1] using (hinv1.hparty_base P).2.1
  have hrootM : vp1M.root = vp1Loc.root := by simpa [esLoc1, esM1] using (hinv1.hparty_base P).2.2
  have hidL : vp1Loc.id = P := by simpa [esLoc1] using (hinv1.hparty_id P).1
  have hidM : vp1M.id = P := by simpa [esM1] using (hinv1.hparty_id P).2
  have hsender_ep : Party.senderOf (s₁Loc.epoch P) = P := (eq_senderOf_of_sendsIn hsends_cur).symm
  have hvSP := hinv1.hvS P; rw [hvpL, hvpM] at hvSP
  cases hvL : vp1Loc.vS with
  | none => rw [hvL, htcurL, hsends_cur] at hvSP; exact Bool.noConfusion hvSP.2
  | some ss1 =>
    rw [hvL] at hvSP; rcases hvSP with ⟨ts, _, _, hts_eq, hvM_match⟩
    have hts : ts = s₁Loc.epoch P := by rw [← htcurL]; exact hts_eq (by rw [htcurL]; exact hsends_cur)
    subst hts
    let hdr : Header Pt := (vp1Loc.tcur, vp1Loc.curCkaMsg); let o := (fsN).send ss1 hdr m
    let vp2Loc : LocVP Pt := { vp1Loc with vS := some o.1 }
    let ct : Header Pt × Ct := (hdr, o.2); let recE : Record (Pl ℓ) (Header Pt × Ct) := ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩
    have hidxM1 : s₁M.idx P = s₁Loc.idx P := by simpa [eraseSt] using congrFun (congrArg GameState.idx herase1) P
    have hMkRec : ∀ {vSM' : RatchetSenderState (BitVec 256) ⊕ ℕ} {hM2 : MultiHSt Pt} {actEp' : ActMap} {tblM' tblL' : ℕ → SessHSt Pt ℓ},
        let vp2M : SideVP Pt := { vp1M with vS := some vSM' }
        hM2.cache = hM1.cache → hM2.fTable = hM1.fTable → hM2.sessions = hM1.sessions → hM2.lfWin = hM1.lfWin →
        (∀ t, t ≠ s₁Loc.epoch P → actEp' t = actEp t) → (actEp' (s₁Loc.epoch P) = none ↔ actEp (s₁Loc.epoch P) = none) →
        (match actEp' (s₁Loc.epoch P) with | none => vSM' = .inl o.1 | some (ssA, _) => o.1 = ssA ∧ vSM' = .inr (sIdxMain q tL (s₁Loc.epoch P))) →
        (match actEp (s₁Loc.epoch P), actEp' (s₁Loc.epoch P) with | some (_, r1), some (_, r2) => r1 = r2 | _, _ => True) →
        (phase1 = true → ∀ t0, actEp' t0 ≠ none → ((hM2.book (sIdxMain q tL t0)).getD {}).sCorr = false) →
        (∀ t0 ss0 rs0, actEp' t0 = some (ss0, rs0) →
          let sIdx := sIdxMain q tL t0; let bk := (hM2.book sIdx).getD {}
          ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ss0 rs0 bk (tblM' sIdx) (tblL' sIdx) ∧
          (((s₁Loc.record 3 P vp2Loc recE false).st (Party.senderOf t0)).tcur = t0 → (s₁Loc.record 3 P vp2Loc recE false).idx (Party.senderOf t0) = bk.fsCount) ∧
          bk.fsTrans = ((s₁Loc.record 3 P vp2Loc recE false).trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))) →
        (∀ sIdx', sIdx' < mSessMain q qep tL → (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx' → actEp' t0 = none) →
          hM2.book sIdx' = hM1.book sIdx' ∧ tblM' sIdx' = tblM sIdx' ∧ (phase1 = true → tblL' sIdx' = tblL sIdx')) →
        CInv phase1 rem' actEp' { g := s₁Loc.record 3 P vp2Loc recE false, h := hLoc1, abort := false }
          { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false }
          { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false } none tblM' tblL' := by
      intro vSM' hM2 actEp' tblM' tblL' vp2M hcE hfE hsE hlfE haNe haIff hvSM' hrEq hp1Sc hAct' hUn'
      rcases record_fields_r71tx s₁Loc 3 P vp2Loc recE rfl with ⟨hrL_st, hrL_ep, _, hrL_tr, _, hrL_win⟩
      rcases record_fields_r71tx s₁M 3 P vp2M recE (by simp [recE, hidxM1]) with ⟨hrM_st, _, _, _, _, _⟩
      have hst_tcur : ∀ Q, ((s₁Loc.record 3 P vp2Loc recE false).st Q).tcur = (esLoc1.g.st Q).tcur := fun Q => by rw [hrL_st]; by_cases hQ : Q = P <;> simp [esLoc1, vp2Loc, hQ]
      have hstL_vR : ∀ Q, ((s₁Loc.record 3 P vp2Loc recE false).st Q).vR = (esLoc1.g.st Q).vR := fun Q => by rw [hrL_st]; by_cases hQ : Q = P <;> simp [esLoc1, vp2Loc, hQ]
      have hstM_vR : ∀ Q, ((s₁M.record 3 P vp2M recE false).st Q).vR = (esM1.g.st Q).vR := fun Q => by rw [hrM_st]; by_cases hQ : Q = P <;> simp [esM1, vp2M, hQ]
      exact {
        habort_loc := rfl, habort_M := rfl, hwin_loc := by rw [hrL_win]; exact hinv1.hwin_loc
        hwe := rfl, herase := eraseSt_record herase1 3 P vp2M vp2Loc recE false
        hep_le := hinv1.hep_le, hep_sends := hinv1.hep_sends
        hphase1 := fun hp1 => ⟨(hinv1.hphase1 hp1).1, rfl, hlfE.trans (hinv1.hphase1 hp1).2.2.1, hp1Sc hp1⟩
        hphase2 := fun hp2 => let ⟨cur, hc, hlt, hle⟩ := hinv1.hphase2 hp2; ⟨cur, hc, hlt, fun t0 ha0 => hle t0 (fun h0 => ha0 (by
          by_cases ht : t0 = s₁Loc.epoch P
          · subst ht; exact haIff.mpr h0
          · exact (haNe t0 ht).trans h0))⟩
        hparty_id := fun Q => by
          rw [hrL_st, hrM_st]; by_cases hQ : Q = P
          · subst Q; simp [vp2Loc, vp2M, hidL, hidM]
          · simpa [esLoc1, esM1, hQ] using hinv1.hparty_id Q
        hparty_tcur := fun Q => by
          rw [hrL_st, hrM_st, hrL_ep]; by_cases hQ : Q = P
          · subst Q; simp [vp2Loc, vp2M, htcurL, htcurM]
          · simpa [esLoc1, esM1, hQ] using hinv1.hparty_tcur Q
        hparty_base := fun Q => by
          rw [hrL_st, hrM_st]; by_cases hQ : Q = P
          · subst Q; simp [vp2Loc, vp2M, hγM, hcurM, hrootM]
          · simpa [esLoc1, esM1, hQ] using hinv1.hparty_base Q
        htcur_le := fun Q => by rw [hst_tcur]; exact hinv1.htcur_le Q
        hvR_gt := fun Q t ht => by rw [hst_tcur] at ht; rw [hstL_vR, hstM_vR]; exact hinv1.hvR_gt Q t ht
        hvS := fun Q => by
          rw [hrL_st, hrM_st]; by_cases hQ : Q = P
          · subst Q; simp only [Function.update_self, vp2Loc, vp2M]; refine ⟨s₁Loc.epoch P, by rw [htcurL], hsends_cur, fun _ => htcurL.symm, ?_⟩
            cases ha' : actEp' (s₁Loc.epoch P) with
            | none => rw [ha'] at hvSM'; exact congrArg some hvSM'
            | some _ => rw [ha'] at hvSM'; exact ⟨hvSM'.1, congrArg some hvSM'.2⟩
          · have hvQ := hinv1.hvS Q; simp only [Function.update_of_ne hQ] at hvQ ⊢
            cases hvQL : (s₁Loc.st Q).vS with
            | none => rw [hvQL] at hvQ; exact hvQ
            | some ssQ =>
              rw [hvQL] at hvQ; rcases hvQ with ⟨tsQ, hleQ, hsendsQ, heqQ, hmQ⟩
              have hne_ts : tsQ ≠ s₁Loc.epoch P := fun h => by subst h; exact hQ ((eq_senderOf_of_sendsIn hsendsQ).trans hsender_ep)
              exact ⟨tsQ, hleQ, hsendsQ, heqQ, by simpa [haNe tsQ hne_ts] using hmQ⟩
        hvR := fun Q t => by
          rw [hstL_vR, hstM_vR, hst_tcur]; have hvRt := hinv1.hvR Q t
          cases hvRL : (esLoc1.g.st Q).vR t with
          | none => rw [hvRL] at hvRt; exact hvRt
          | some rs =>
            rw [hvRL] at hvRt; rcases hvRt with ⟨hns, hle, hm⟩; refine ⟨hns, hle, ?_⟩
            by_cases ht : t = s₁Loc.epoch P
            · subst ht; cases ha1 : actEp (s₁Loc.epoch P) <;> cases ha2 : actEp' (s₁Loc.epoch P)
              · rw [ha1] at hm; exact hm
              · exact absurd (haIff.mpr ha1) (by simp [ha2])
              · exact absurd (haIff.mp ha2) (by simp [ha1])
              · rw [ha1] at hm; rw [ha1, ha2] at hrEq; dsimp only at hrEq ⊢; rw [← hrEq]; exact hm
            · simpa [haNe t ht] using hm
        hcache := fun t => by
          rw [hcE]; rcases hinv1.hcache t with ⟨hc1, hc2⟩ | ⟨h1, h2, Tc, σc, kVal, hcL, hm⟩
          · exact Or.inl ⟨hc1, hc2⟩
          · refine Or.inr ⟨h1, by rw [hst_tcur]; exact h2, Tc, σc, kVal, hcL, ?_⟩
            by_cases ht : t = s₁Loc.epoch P
            · subst ht; cases ha1 : actEp (s₁Loc.epoch P) <;> cases ha2 : actEp' (s₁Loc.epoch P)
              · rw [ha1] at hm; exact hm
              · exact absurd (haIff.mpr ha1) (by simp [ha2])
              · exact absurd (haIff.mp ha2) (by simp [ha1])
              · rw [ha1] at hm; rw [ha1, ha2] at hrEq; dsimp only at hrEq ⊢; rw [← hrEq]; exact ⟨hm.1, hm.2.1, fun hv => hm.2.2 (by rwa [hstL_vR] at hv)⟩
            · rw [haNe t ht]; cases hat : actEp t with
              | none => rw [hat] at hm; exact hm
              | some _ => rw [hat] at hm; exact ⟨hm.1, hm.2.1, fun hv => hm.2.2 (by rwa [hstL_vR] at hv)⟩
        hfuture := fun t ht => by
          rw [hst_tcur] at ht; have hne : t ≠ s₁Loc.epoch P := fun h => by subst h; simp [esLoc1, hsender_ep, htcurL] at ht
          rcases hinv1.hfuture t ht with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨(haNe t hne).trans h1, h2, (congrFun hcE t).trans h3, h4, (congrFun hfE t).trans h5, (congrFun hsE t).trans h6⟩
        hact := fun t0 ss0 rs0 ha0 => by
          have ha_old : ∃ ss1', actEp t0 = some (ss1', rs0) := by
            by_cases ht : t0 = s₁Loc.epoch P
            · subst ht; cases ha1 : actEp (s₁Loc.epoch P) with
              | none => exact absurd (haIff.mpr ha1) (by simp [ha0])
              | some pr => rw [ha1, ha0] at hrEq; dsimp only at hrEq; subst hrEq; exact ⟨pr.1, rfl⟩
            · rw [haNe t0 ht] at ha0; exact ⟨ss0, ha0⟩
          rcases ha_old with ⟨ss1', ha1⟩; rcases hinv1.hact t0 ss1' rs0 ha1 with ⟨h1, h2, h3, h4, _, _, _⟩
          rcases hAct' t0 ss0 rs0 ha0 with ⟨h5, h6, h7⟩; exact ⟨h1, h2, h3, by rw [hst_tcur]; exact h4, h5, h6, h7⟩
        hunalloc := fun sIdx' hlt' hun' => by
          have hun0 : ∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx' → actEp t0 = none := fun t0 hh0 hs0 => by
            by_cases ht : t0 = s₁Loc.epoch P
            · subst ht; exact haIff.mp (hun' _ hh0 hs0)
            · exact (haNe t0 ht).symm.trans (hun' t0 hh0 hs0)
          rcases hinv1.hunalloc sIdx' hlt' hun0 with ⟨u1, u2, u3, u4⟩; rcases hUn' sIdx' hlt' hun' with ⟨bE, tME, tLE⟩
          exact ⟨u1, bE.trans u2, tME.trans u3, fun hp1 => (tLE hp1).trans (u4 hp1)⟩
        htrans := fun r hr => by
          rw [hrL_tr, List.mem_cons] at hr; rcases hr with rfl | hr
          · exact ⟨htcurL.symm, hsender_ep.symm, by rw [hst_tcur]; simp [recE, esLoc1, htcurL]⟩
          · rcases hinv1.htrans r hr with ⟨t1, t2, t3⟩; exact ⟨t1, t2, by rw [hst_tcur]; exact t3⟩ }
    have hActOther : ∀ {hM2 : MultiHSt Pt} {tblM' tblL' : ℕ → SessHSt Pt ℓ} {t0 ss0 rs0},
        t0 ≠ s₁Loc.epoch P → actEp t0 = some (ss0, rs0) →
        hM2.book (sIdxMain q tL t0) = hM1.book (sIdxMain q tL t0) →
        tblM' (sIdxMain q tL t0) = tblM (sIdxMain q tL t0) →
        (phase1 = true → tblL' (sIdxMain q tL t0) = tblL (sIdxMain q tL t0)) →
        let sIdx := sIdxMain q tL t0; let bk := (hM2.book sIdx).getD {}
        ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ss0 rs0 bk (tblM' sIdx) (tblL' sIdx) ∧
        (((s₁Loc.record 3 P vp2Loc recE false).st (Party.senderOf t0)).tcur = t0 → (s₁Loc.record 3 P vp2Loc recE false).idx (Party.senderOf t0) = bk.fsCount) ∧
        bk.fsTrans = ((s₁Loc.record 3 P vp2Loc recE false).trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) := by
      intro hM2 tblM' tblL' t0 ss0 rs0 hne ha0 hbE htmE htlE
      rcases hinv1.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, h5, h6, h7⟩
      refine ⟨by cases phase1 with | false => exact activeSessInv_any_to_phase2 C ℓ encT idOf (by simpa [hbE, htmE] using h5) | true => simpa [hbE, htmE, htlE rfl] using h5,
        fun heq => ?_, by rw [hbE]; simp [GameState.record, beq_false_of_ne (Ne.symm hne), recE, h7]⟩
      have hst_tcur : ∀ Q, ((s₁Loc.record 3 P vp2Loc recE false).st Q).tcur = (esLoc1.g.st Q).tcur := fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, esLoc1, vp2Loc, hQ]
      rw [hst_tcur] at heq
      have hne_P : Party.senderOf t0 ≠ P := fun hp => hne (((by simpa [esLoc1] using htcurL : (esLoc1.g.st P).tcur = s₁Loc.epoch P).symm.trans (hp ▸ heq)).symm)
      rw [hbE]; simpa [esLoc1, GameState.record, Function.update_of_ne hne_P] using h6 heq
    cases ha : actEp (s₁Loc.epoch P) with
    | none =>
      rw [ha] at hvM_match
      refine ⟨vp2Loc, { vp1M with vS := some (.inl o.1) }, ct, hLoc1, hM1, actEp, tblM, tblL,
        by simp [vSendTailM_r71tx, hvL, hooksLocalMainSlot, hdr, o, vp2Loc, ct],
        by simp [vSendTailM_r71tx, hvM_match, hooksFSMultiBucketAuth, htcurM, hcurM, hdr, o, ct],
        fun _ => by simp [vSendTailM_r71tx, hvM_match, hooksFSMultiBucketAuth, htcurM, hcurM, hdr, o, ct],
        hMkRec rfl rfl rfl rfl (fun _ _ => rfl) Iff.rfl (by simp [ha]) (by simp [ha])
          (fun hp1 => (hinv1.hphase1 hp1).2.2.2)
          (fun t0 ss0 rs0 ha0 => hActOther (fun h => by subst h; rw [ha] at ha0; cases ha0) ha0 rfl rfl (fun _ => rfl))
          (fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)⟩
    | some pairA =>
      rcases pairA with ⟨ssA, rsA⟩; rw [ha] at hvM_match; rcases hvM_match with ⟨rfl, hvM_match⟩
      rcases hinv1.hact (s₁Loc.epoch P) ss1 rsA ha with ⟨hhe_ep, _, hvg_ep, _, hact_inv, hidx_eq, htr_eq⟩
      let sIdx := sIdxMain q tL (s₁Loc.epoch P); let bk := (hM1.book sIdx).getD {}
      let vp2M : SideVP Pt := { vp1M with vS := some (.inr sIdx) }; let actEp' := Function.update actEp (s₁Loc.epoch P) (some (o.1, rsA))
      have hidx_cur : s₁Loc.idx P = bk.fsCount := by simpa [esLoc1, hsender_ep] using hidx_eq (by simp [hsender_ep, htcurL])
      have hRecAct : ∀ {sCorr' : Bool} {sM' : SessHSt Pt ℓ} {tblL' : ℕ → SessHSt Pt ℓ},
          let bk_fin : FSMultiBook Pt Ct := { bk with sCorr := sCorr', fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
          let hM2 := { hM1 with book := Function.update hM1.book sIdx (some bk_fin) }; let tblM' := Function.update tblM sIdx sM'
          (phase1 = true → sCorr' = bk.sCorr) → ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) o.1 rsA bk_fin sM' (tblL' sIdx) →
          (phase1 = true → ∀ sIdx', sIdx' ≠ sIdx → tblL' sIdx' = tblL sIdx') →
          CInv phase1 rem' actEp' { g := s₁Loc.record 3 P vp2Loc recE false, h := hLoc1, abort := false }
            { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false }
            { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false } none tblM' tblL' := by
        intro sCorr' sM' tblL' bk_fin hM2 tblM' hsc_p1 hact_f htblL_ne
        exact hMkRec rfl rfl rfl rfl (fun t ht => by simp [actEp', ht]) (by simp [actEp', ha]) (by simp [actEp', sIdx]) (by simp [actEp', ha])
          (fun hp1 t0 ha0 => by
            by_cases ht0 : t0 = s₁Loc.epoch P
            · subst ht0; simpa [hM2, sIdx, bk_fin, bk, hsc_p1 hp1] using (hinv1.hphase1 hp1).2.2.2 (s₁Loc.epoch P) (by simp [ha])
            · simp only [actEp', Function.update_of_ne ht0] at ha0
              have hne : sIdxMain q tL t0 ≠ sIdx := fun h => ht0 (sIdxMain_inj q tL (by rcases Option.ne_none_iff_exists'.mp ha0 with ⟨⟨_, _⟩, ha0'⟩; exact (hinv1.hact t0 _ _ ha0').1) hhe_ep h)
              simpa [hM2, hne] using (hinv1.hphase1 hp1).2.2.2 t0 ha0)
          (fun t0 ss0 rs0 ha0 => by
            by_cases ht0 : t0 = s₁Loc.epoch P
            · subst ht0; simp only [actEp', Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha0; rcases ha0 with ⟨rfl, rfl⟩
              refine ⟨by simpa [hM2, tblM', sIdx, bk_fin] using hact_f, fun _ => by simp [GameState.record, hsender_ep, hidx_cur, hM2, sIdx, bk_fin, recE], ?_⟩
              simp only [GameState.record, hM2, sIdx, Function.update_self, Option.getD_some, bk_fin, List.filter_cons, recE, beq_self_eq_true, ↓reduceIte, List.map_cons, hidx_cur]
              exact congrArg (_ :: ·) htr_eq
            · simp only [actEp', Function.update_of_ne ht0] at ha0
              have hne : sIdxMain q tL t0 ≠ sIdx := fun h => ht0 (sIdxMain_inj q tL (hinv1.hact t0 ss0 rs0 ha0).1 hhe_ep h)
              exact hActOther ht0 ha0 (by simp [hM2, hne]) (by simp [tblM', hne]) (fun hp1 => htblL_ne hp1 _ hne))
          (fun sIdx' _ hun' => by
            have hne : sIdx' ≠ sIdx := fun h => by subst h; have h0 := hun' (s₁Loc.epoch P) hhe_ep rfl; simp [actEp'] at h0
            exact ⟨by simp [hM2, hne], by simp [tblM', hne], fun hp1 => htblL_ne hp1 sIdx' hne⟩)
      by_cases hdo_corr : (!(s₁M.safeCh 3 P) && !bk.sCorr) = true
      · have hp1_false : phase1 = false := by
          cases phase1 with
          | false => rfl
          | true =>
            have hsafeM : s₁M.safeCh 3 P = true := by rw [eraseSt_safeCh herase1]; exact safeCh_of_not_postLeak_r71tx (hinv1.hphase1 rfl).1 ((Bool.and_eq_true _ _).mp hvg_ep).1
            simp [hsafeM] at hdo_corr
        subst hp1_false
        rcases activeSessInv_corruptSender C ℓ encT idOf hact_inv with ⟨sM_c, hcs_run, hact_c⟩
        let hM_c := { hM1 with book := Function.update hM1.book sIdx (some { bk with sCorr := true }) }; let tblM_c := Function.update tblM sIdx sM_c
        rcases activeSessInv_transmit C hrt ℓ hℓ encT idOf (by simpa [hM_c, tblM_c] using hact_c) hdr m hshort with ⟨sM', sL_unused, htrM_run, _, hact_fin⟩
        let bk_fin : FSMultiBook Pt Ct := { bk with sCorr := true, fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
        let hM2 := { hM1 with book := Function.update hM1.book sIdx (some bk_fin) }; let tblM' := Function.update tblM sIdx sM'
        refine ⟨vp2Loc, vp2M, ct, hLoc1, hM2, actEp', tblM', tblL,
          by simp [vSendTailM_r71tx, hvL, hooksLocalMainSlot, hdr, o, vp2Loc, ct], ?_, fun h => Bool.noConfusion h,
          hRecAct (sCorr' := true) (sM' := sM') (tblL' := tblL) (fun h => Bool.noConfusion h)
            (by
              rcases hact_fin with ⟨stR', hi⟩
              have hi' : ActiveSessInvAt C ℓ encT idOf false (ks sIdx) o.1 rsA bk_fin sM' sL_unused stR' := by
                simpa [bk_fin, bk, sIdx, hM_c, tblM_c] using hi
              exact ⟨stR', ⟨hi'.syncRM, fun h => Bool.noConfusion h, hi'.ss_eq, hi'.rs_eq, hi'.not_ended,
                hi'.chal_nil, hi'.ok_inTransit, hi'.pub_inTransit, hi'.bk_count, hi'.bk_corr, hi'.bk_trans⟩⟩)
            (fun h => Bool.noConfusion h)⟩
        simp only [vSendTailM_r71tx, hvM_match, hooksFSMultiBucketAuth, htcurM, hcurM, StateT.run_bind, StateT.run_get, simulateQ_bind, pure_bind, bind_assoc]
        rw [show (!(s₁M.safeCh (2 + 1) P) && !((hM1.book (sIdxMain q tL (s₁Loc.epoch P))).getD {}).sCorr) = true from hdo_corr]
        simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
        rw [liftFS_corruptSender_run C encT idOf ℓ sIdx hM1 tblM hcs_run]
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
        rw [sim_lift_transmit_run_r71tx C encT idOf ℓ false sIdx hdr m hM_c tblM_c (by simpa [tblM_c] using htrM_run)]
        simp [pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, htcurM, hcurM, hM_c, hM2, tblM_c, tblM', bk_fin, bk, sIdx, vp2M, ct, hdr, o, Function.update_idem]
      · simp only [Bool.not_eq_true] at hdo_corr
        rcases activeSessInv_transmit C hrt ℓ hℓ encT idOf hact_inv hdr m hshort with ⟨sM', sL', htrM_run, htrL_run, hact_fin⟩
        let bk_fin : FSMultiBook Pt Ct := { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
        let hM2 := { hM1 with book := Function.update hM1.book sIdx (some bk_fin) }
        let tblM' := Function.update tblM sIdx sM'; let tblL' := if phase1 then Function.update tblL sIdx sL' else tblL
        have hM_tx : ∀ la tbl s', (_root_.CryptoGames.FSAEAD.Thm5.transmitHWith (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la)
            (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) none ((hdr, m.1), m.2)).run (tbl sIdx) = pure (some o.2, s') →
            (simulateQ (pubIN la) ((vSendTailM_r71tx (hkMN la) s₁M P vp1M m).run hM1)).run (fun _ => false, tbl) = pure ((some (vp2M, ct), hM2), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' htrS => by
          simp only [vSendTailM_r71tx, hvM_match, hooksFSMultiBucketAuth, htcurM, hcurM, StateT.run_bind, StateT.run_get, simulateQ_bind, pure_bind, bind_assoc]
          rw [show (!(s₁M.safeCh (2 + 1) P) && !((hM1.book (sIdxMain q tL (s₁Loc.epoch P))).getD {}).sCorr) = false from hdo_corr]
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind, Bool.not_true, simulateQ_bind, StateT.run_bind, bind_assoc]
          rw [sim_lift_transmit_run_r71tx C encT idOf ℓ la sIdx hdr m hM1 tbl htrS]
          simp [pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, htcurM, hcurM, hM2, bk_fin, bk, sIdx, vp2M, ct, hdr, o]
        refine ⟨vp2Loc, vp2M, ct, hLoc1, hM2, actEp', tblM', tblL',
          by simp [vSendTailM_r71tx, hvL, hooksLocalMainSlot, hdr, o, vp2Loc, ct], hM_tx false tblM sM' htrM_run,
          fun hp1 => by simpa [tblL', hp1] using hM_tx true tblL sL' (htrL_run hp1),
          hRecAct (sCorr' := bk.sCorr) (sM' := sM') (tblL' := tblL') (fun _ => rfl)
            (by cases phase1 with | false => exact activeSessInv_any_to_phase2 C ℓ encT idOf hact_fin | true => simpa [tblL', sIdx, bk_fin] using hact_fin)
            (fun hp1 sIdx' hne => by simp [tblL', hp1, hne])⟩

private theorem epoch_other_eq_of_sendsIn_succ_r71tx {phase1 : Bool} {rem : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CInv phase1 rem actEp esLoc esM esL winEp tblM tblL) {P : Party} (hsends : P.sendsIn (esLoc.g.epoch P + 1) = true) :
    esLoc.g.epoch P.other = esLoc.g.epoch P := by
  have hns : P.sendsIn (esLoc.g.epoch P) = false := sendsIn_consec_false_r71tx P _ hsends
  have hge : esLoc.g.epoch P ≤ esLoc.g.epoch P.other := by
    by_contra hlt; rw [hinv.hep_sends P (by omega)] at hns; cases hns
  have hle : esLoc.g.epoch P.other ≤ esLoc.g.epoch P + 1 := by simpa using hinv.hep_le P.other
  by_contra hne
  have heq1 : esLoc.g.epoch P.other = esLoc.g.epoch P + 1 := by omega
  have hso := hinv.hep_sends P.other (by have ho : P.other.other = P := (by cases P <;> rfl); rw [ho, heq1]; omega)
  rw [heq1, sendsIn_other] at hso; simp [hsends] at hso

private theorem epMgmt_same_none_r71tx {gL : LocCtx Pt ℓ} {gM : SideCtx Pt ℓ} (herase : eraseSt gM = eraseSt gL) {P : Party} {bad : Bool}
    (hs : P.sendsIn (gL.epoch P + 1) = false) (hq : qep < gL.epoch P) : gL.epMgmt 3 qep P bad = none ∧ gM.epMgmt 3 qep P bad = none := by
  simp [GameState.epMgmt, eraseSt_epoch herase, hs, hq]

private theorem epMgmt_same_some_r71tx {gL : LocCtx Pt ℓ} {gM : SideCtx Pt ℓ} (herase : eraseSt gM = eraseSt gL) {P : Party} {bad : Bool}
    (hs : P.sendsIn (gL.epoch P + 1) = false) (hq : ¬ qep < gL.epoch P) : gL.epMgmt 3 qep P bad = some gL ∧ gM.epMgmt 3 qep P bad = some gM := by
  simp [GameState.epMgmt, eraseSt_epoch herase, hs, hq]

private theorem epMgmt_new_none_r71tx {gL : LocCtx Pt ℓ} {gM : SideCtx Pt ℓ} (herase : eraseSt gM = eraseSt gL) {P : Party} {bad : Bool}
    (hs : P.sendsIn (gL.epoch P + 1) = true) (hq : qep < gL.epoch P + 1) : gL.epMgmt 3 qep P bad = none ∧ gM.epMgmt 3 qep P bad = none := by
  simp [GameState.epMgmt, eraseSt_epoch herase, hs, hq]

private theorem epMgmt_new_some_r71tx {gL : LocCtx Pt ℓ} {gM : SideCtx Pt ℓ} (herase : eraseSt gM = eraseSt gL) {P : Party} {bad : Bool}
    (hs : P.sendsIn (gL.epoch P + 1) = true) (hq : ¬ qep < gL.epoch P + 1) :
    ∃ s₁L s₁M, gL.epMgmt 3 qep P bad = some s₁L ∧ gM.epMgmt 3 qep P bad = some s₁M ∧ eraseSt s₁M = eraseSt s₁L ∧
      s₁L.st = gL.st ∧ s₁M.st = gM.st ∧ s₁L.epoch = Function.update gL.epoch P (gL.epoch P + 1) ∧
      s₁L.idx = Function.update gL.idx P 0 ∧ s₁L.trans = gL.trans ∧ s₁L.win = gL.win ∧
      s₁L.tL = (if bad && !(gL.safeCh 3 P) then some (maxOpt gL.tL (gL.epoch P + 1)) else gL.tL) ∧ s₁M.tL = s₁L.tL := by
  have hep := eraseSt_epoch herase; have hsc := eraseSt_safeCh herase 3 P
  let s0L := if bad && !(gL.safeCh 3 P) then gL.leak (gL.epoch P + 1) else gL
  let s0M := if bad && !(gM.safeCh 3 P) then gM.leak (gM.epoch P + 1) else gM
  let s₁L := { s0L with epoch := Function.update s0L.epoch P (s0L.epoch P + 1), idx := Function.update s0L.idx P 0 }
  let s₁M := { s0M with epoch := Function.update s0M.epoch P (s0M.epoch P + 1), idx := Function.update s0M.idx P 0 }
  refine ⟨s₁L, s₁M, by simp [GameState.epMgmt, hs, hq, s₁L, s0L], by simp [GameState.epMgmt, hep, hs, hq, s₁M, s0M], ?_,
    by dsimp only [s₁L, s0L]; cases (bad && !(gL.safeCh 3 P)) <;> rfl,
    by dsimp only [s₁M, s0M]; cases (bad && !(gM.safeCh 3 P)) <;> rfl,
    by dsimp only [s₁L, s0L]; cases (bad && !(gL.safeCh 3 P)) <;> rfl,
    by dsimp only [s₁L, s0L]; cases (bad && !(gL.safeCh 3 P)) <;> rfl,
    by dsimp only [s₁L, s0L]; cases (bad && !(gL.safeCh 3 P)) <;> rfl,
    by dsimp only [s₁L, s0L]; cases (bad && !(gL.safeCh 3 P)) <;> rfl,
    by dsimp only [s₁L, s0L]; cases (bad && !(gL.safeCh 3 P)) <;> rfl,
    by dsimp only [s₁L, s₁M, s0L, s0M]; rw [hsc, hep]; cases (bad && !(gL.safeCh 3 P)) <;> simp [GameState.leak, eraseSt_tL herase]⟩
  dsimp only [s₁L, s₁M, s0L, s0M]; rw [hsc, hep]
  cases (bad && !(gL.safeCh 3 P)) <;> (cases gM; cases gL; dsimp only [eraseSt, GameState.leak] at herase ⊢; injection herase; subst_vars; rfl)

private theorem midInv_core_r71tx {phase1 phase1' : Bool} {rem' : ℕ} {actEp actEp1 : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM esL none tblM tblL) {P : Party} (coins : BitVec 256)
    (hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true) {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ}
    (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hstL : s₁Loc.st = esLoc.g.st) (hstM : s₁M.st = esM.g.st)
    (hep1 : s₁Loc.epoch = Function.update esLoc.g.epoch P (esLoc.g.epoch P + 1))
    (hidx1 : s₁Loc.idx = Function.update esLoc.g.idx P 0) (htr1 : s₁Loc.trans = esLoc.g.trans) (hwin1 : s₁Loc.win = esLoc.g.win)
    {σ' kLoc kM : BitVec 256} {optIdx : Option ℕ} {stLoc' : LocHSt Pt} {stM' : MultiHSt Pt}
    (hcL_eq : stLoc'.loc.cache = esLoc.h.loc.cache) (hcM_eq : stM'.cache = esM.h.cache) (hbM_eq : stM'.book = esM.h.book)
    (hf_other : ∀ t, t ≠ esLoc.g.epoch P + 1 → stLoc'.loc.fTable t = esLoc.h.loc.fTable t ∧ stM'.fTable t = esM.h.fTable t ∧ stM'.sessions t = esM.h.sessions t)
    (hact_ne : ∀ t, t ≠ esLoc.g.epoch P + 1 → actEp1 t = actEp t)
    (hphase1' : phase1' = true →
      postLeak tL { s₁Loc with st := Function.update s₁Loc.st P { esLoc.g.st P with tcur := esLoc.g.epoch P + 1, γ := ((dhScheme Dh).send (esLoc.g.st P).γ coins).1, curCkaMsg := some ((dhScheme Dh).send (esLoc.g.st P).γ coins).2.1, root := σ', vS := some ((fsN).initSender kLoc) } } = false ∧ stM'.lfWin = false ∧
      ∀ t', actEp1 t' ≠ none → ((stM'.book (sIdxMain q tL t')).getD {}).sCorr = false)
    (hphase2' : phase1' = false → ∃ cur, s₁Loc.tL = some cur ∧ ltOpt tL cur = true ∧ ∀ t', actEp1 t' ≠ none → t' ≤ cur)
    (hvS_new : match actEp1 (esLoc.g.epoch P + 1) with
      | none => (match optIdx with | none => Sum.inl ((fsN).initSender kM) | some sIdx => Sum.inr sIdx) = Sum.inl ((fsN).initSender kLoc)
      | some (ssA, _) => (fsN).initSender kLoc = ssA ∧ (match optIdx with | none => Sum.inl ((fsN).initSender kM) | some sIdx => Sum.inr sIdx) = Sum.inr (sIdxMain q tL (esLoc.g.epoch P + 1)))
    (hcache_new : match actEp1 (esLoc.g.epoch P + 1) with
      | none => kM = kLoc ∧ optIdx = none
      | some (_, rsA) => kLoc = ks (sIdxMain q tL (esLoc.g.epoch P + 1)) ∧ optIdx = some (sIdxMain q tL (esLoc.g.epoch P + 1)) ∧ (fsN).initReceiver kLoc = rsA)
    (hact_new : ∀ ss0 rs0, actEp1 (esLoc.g.epoch P + 1) = some (ss0, rs0) →
      healEpoch tL ≤ esLoc.g.epoch P + 1 ∧ esLoc.g.epoch P + 1 ≤ qep + 1 ∧ validGuessBucketParAuth 1 tL par (esLoc.g.epoch P + 1) = true ∧
      ActiveSessInv C ℓ encT idOf phase1' (ks (sIdxMain q tL (esLoc.g.epoch P + 1))) ss0 rs0
        ((stM'.book (sIdxMain q tL (esLoc.g.epoch P + 1))).getD {}) (tblM (sIdxMain q tL (esLoc.g.epoch P + 1))) (tblL (sIdxMain q tL (esLoc.g.epoch P + 1))) ∧
      ((stM'.book (sIdxMain q tL (esLoc.g.epoch P + 1))).getD {}).fsCount = 0 ∧ ((stM'.book (sIdxMain q tL (esLoc.g.epoch P + 1))).getD {}).fsTrans = [])
    (hact_phase : ∀ t0 ss0 rs0, actEp t0 = some (ss0, rs0) →
      ActiveSessInv C ℓ encT idOf phase1' (ks (sIdxMain q tL t0)) ss0 rs0 ((esM.h.book (sIdxMain q tL t0)).getD {}) (tblM (sIdxMain q tL t0)) (tblL (sIdxMain q tL t0)))
    (hunalloc' : ∀ sIdx, sIdx < mSessMain q qep tL → (∀ t', healEpoch tL ≤ t' → sIdxMain q tL t' = sIdx → actEp1 t' = none) →
      stLoc'.usedSlot sIdx = false ∧ esM.h.book sIdx = none ∧ tblM sIdx = hInit (bs sIdx) (.seed (ks sIdx)) ∧ (phase1' = true → tblL sIdx = hInit (bs sIdx) (.seed (ks sIdx)))) :
    let t0 := esLoc.g.epoch P + 1; let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
    let ssv : RatchetSenderState (BitVec 256) ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kM) | some sIdx => .inr sIdx
    let vp1Loc : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ((fsN).initSender kLoc) }
    let vp1M : SideVP Pt := { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }
    let hLoc1 : LocHSt Pt := { stLoc' with loc := { stLoc'.loc with cache := Function.update stLoc'.loc.cache t0 (some (cOut.2.1, σ', kLoc)) } }
    let hM1 : MultiHSt Pt := { stM' with cache := Function.update stM'.cache t0 (some (cOut.2.1, σ', kM, optIdx)) }
    CInv phase1' rem' actEp1 { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false } none tblM tblL := by
  intro t0 cOut ssv vp1Loc vp1M hLoc1 hM1
  have hep_other := epoch_other_eq_of_sendsIn_succ_r71tx C encT idOf ℓ q qep tL par ks bs hinv hs_next
  have hep_all : ∀ Q, esLoc.g.epoch Q = esLoc.g.epoch P := fun Q => by cases P <;> cases Q <;> first | rfl | exact hep_other
  have htcur_all : ∀ Q, (esLoc.g.st Q).tcur = esLoc.g.epoch P := fun Q => by rw [(hinv.hparty_tcur Q).1, hep_all Q]
  have hsender_t0 : Party.senderOf t0 = P := (eq_senderOf_of_sendsIn hs_next).symm
  let esLoc1 : LocESt Pt ℓ := { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
  let esM1 : SideESt Pt ℓ := { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
  have htcur1 : ∀ Q, (esLoc1.g.st Q).tcur = if Q = P then t0 else (esLoc.g.st Q).tcur := fun Q => by by_cases hQ : Q = P <;> simp [esLoc1, vp1Loc, hQ, hstL]
  have htcur_mono : ∀ Q, (esLoc.g.st Q).tcur ≤ (esLoc1.g.st Q).tcur := fun Q => by
    rw [htcur1 Q]; split_ifs with hQ
    · subst Q; rw [(hinv.hparty_tcur P).1]; omega
    · exact le_rfl
  refine {
    habort_loc := rfl, habort_M := rfl, hwin_loc := by rw [hwin1]; exact hinv.hwin_loc, hwe := rfl, herase := herase1
    hep_le := fun Q => by
      by_cases hQ : Q = P
      · subst Q; simp [hep1, Party.other_ne P, hep_other]
      · have hQo : Q.other = P := by cases P <;> cases Q <;> simp_all
        simp [hep1, hQ, hQo, hep_all Q]; omega
    hep_sends := fun Q hlt => by
      by_cases hQ : Q = P
      · subst Q; simpa [hep1, t0] using hs_next
      · have hQo : Q.other = P := by cases P <;> cases Q <;> simp_all
        simp [hep1, hQ, hQo, hep_all Q] at hlt
    hphase1 := fun hp => let ⟨h1, h2, h3⟩ := hphase1' hp; ⟨h1, rfl, h2, h3⟩
    hphase2 := hphase2'
    hparty_id := fun Q => by
      by_cases hQ : Q = P
      · subst Q; simpa [vp1Loc, vp1M] using hinv.hparty_id P
      · simpa [hQ, hstL, hstM] using hinv.hparty_id Q
    hparty_tcur := fun Q => by
      by_cases hQ : Q = P
      · subst Q; simp [vp1Loc, vp1M, hep1, t0]
      · simpa [hQ, hstL, hstM, hep1] using hinv.hparty_tcur Q
    hparty_base := fun Q => by
      by_cases hQ : Q = P
      · subst Q; simp [vp1Loc, vp1M]
      · simp [hQ, hstL, hstM]; exact hinv.hparty_base Q
    htcur_le := fun Q => by
      have h0 := hinv.htcur_le Q; rw [htcur1 Q]; split_ifs with hQ
      · subst Q; rw [(hinv.hparty_tcur P).1] at h0; omega
      · omega
    hvR_gt := fun Q t ht => by
      have ht0' := Nat.lt_of_le_of_lt (htcur_mono Q) ht
      by_cases hQ : Q = P <;> simpa [esLoc1, esM1, vp1Loc, vp1M, hQ, hstL, hstM] using hinv.hvR_gt Q t ht0'
    hvS := fun Q => by
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, vp1Loc, vp1M]; refine ⟨t0, le_rfl, hs_next, fun _ => rfl, ?_⟩
        cases ha1 : actEp1 t0 with
        | none => simp only [ha1, t0] at hvS_new; cases optIdx <;> exact congrArg some hvS_new
        | some pair => simp only [ha1, t0] at hvS_new; cases optIdx <;> exact ⟨hvS_new.1, congrArg some hvS_new.2⟩
      · simp only [Function.update_of_ne hQ, hstL, hstM]; have h0 := hinv.hvS Q
        cases hv : (esLoc.g.st Q).vS with
        | none => simpa [hv] using h0
        | some ss =>
          simp only [hv] at h0; rcases h0 with ⟨ts, hts_le, hts_sends, hts_eq, hts_m⟩
          have hts_ne : ts ≠ t0 := by rw [htcur_all Q] at hts_le; omega
          exact ⟨ts, hts_le, hts_sends, hts_eq, by simpa [hact_ne ts hts_ne] using hts_m⟩
    hvR := fun Q t => by
      by_cases ht : t = t0
      · subst ht; rcases hinv.hvR_gt Q t0 (by rw [htcur_all Q]; omega) with ⟨hvL0, hvM0⟩
        by_cases hQ : Q = P
        · subst Q; simp [vp1Loc, vp1M, hvL0, hvM0]
        · simp [hQ, hstL, hstM, hvL0, hvM0]
      · by_cases hQ : Q = P
        · subst Q; simp only [Function.update_self, vp1Loc, vp1M]; have h0 := hinv.hvR P t
          cases hv : (esLoc.g.st P).vR t with
          | none => simpa [hv] using h0
          | some rs => simp only [hv] at h0; refine ⟨h0.1, by have := h0.2.1; rw [(hinv.hparty_tcur P).1] at this; omega, by simpa [hact_ne t ht] using h0.2.2⟩
        · simp only [Function.update_of_ne hQ, hstL, hstM]; have h0 := hinv.hvR Q t
          cases hv : (esLoc.g.st Q).vR t with
          | none => simpa [hv] using h0
          | some rs => simp only [hv] at h0; exact ⟨h0.1, h0.2.1, by simpa [hact_ne t ht] using h0.2.2⟩
    hcache := fun t => by
      by_cases ht : t = t0
      · subst ht; right; refine ⟨by omega, by rw [hsender_t0, htcur1 P]; simp, cOut.2.1, σ', kLoc, by simp [hLoc1], ?_⟩
        cases ha1 : actEp1 t0 with
        | none => rw [ha1] at hcache_new; rcases hcache_new with ⟨rfl, rfl⟩; simp [hM1]
        | some pair => rw [ha1] at hcache_new; rcases hcache_new with ⟨hk, hopt, hinit⟩; exact ⟨hk, ⟨kM, by simp [hM1, hopt, t0]⟩, fun _ => hinit.symm⟩
      · rcases hinv.hcache t with ⟨hcL, hcM⟩ | ⟨h1, h2, Tc, σc, kVal, hcL, hrest⟩
        · left; simp [hLoc1, hM1, ht, hcL_eq, hcM_eq, hcL, hcM]
        · right; refine ⟨h1, Nat.le_trans h2 (htcur_mono _), Tc, σc, kVal, by simp [hLoc1, ht, hcL_eq, hcL], ?_⟩
          rw [hact_ne t ht]; cases ha : actEp t with
          | none => simp only [ha] at hrest ⊢; simp [hM1, ht, hcM_eq, hrest]
          | some pair =>
            simp only [ha] at hrest ⊢; rcases hrest with ⟨hk, ⟨kD, hcM⟩, hinit⟩
            refine ⟨hk, ⟨kD, by simp [hM1, ht, hcM_eq, hcM]⟩, fun hvr => hinit ?_⟩
            by_cases hR : Party.receiverOf t = P <;> [rw [hR] at hvr ⊢; skip] <;> simpa [esLoc1, vp1Loc, hR, hstL] using hvr
    hfuture := fun t ht => by
      have hne : t ≠ t0 := fun heq => by subst heq; rw [hsender_t0, htcur1 P] at ht; simp at ht
      rcases hinv.hfuture t (Nat.lt_of_le_of_lt (htcur_mono _) ht) with ⟨ha, hcL, hcM, hfL, hfM, hsM⟩
      rcases hf_other t hne with ⟨hf1, hf2, hf3⟩
      exact ⟨by rw [hact_ne t hne]; exact ha, by simp [hLoc1, hne, hcL_eq, hcL], by simp [hM1, hne, hcM_eq, hcM],
        by simp [hLoc1, hf1, hfL], by simp [hM1, hf2, hfM], by simp [hM1, hf3, hsM]⟩
    hact := fun t' ss0 rs0 ha => by
      by_cases ht' : t' = t0
      · subst ht'; rcases hact_new ss0 rs0 ha with ⟨hhe, hqep', hvg, hactI, hcnt0, htr0⟩
        have hfilt : esLoc.g.trans.filter (fun r => r.pos.epoch == t0) = [] := List.filter_eq_nil_iff.mpr fun r hr => by
          rcases hinv.htrans r hr with ⟨_, _, hr_le⟩; rw [htcur_all] at hr_le; simp only [beq_iff_eq]; omega
        exact ⟨hhe, hqep', hvg, by rw [hsender_t0, htcur1 P]; simp, hactI, fun _ => by simp [hM1, t0, hcnt0, hsender_t0, hidx1], by simp [hM1, t0, htr0, htr1, hfilt]⟩
      · rw [hact_ne t' ht'] at ha; rcases hinv.hact t' ss0 rs0 ha with ⟨hhe', hqep', hvg', ht'_le, _, hcnt, htr_eq⟩
        refine ⟨hhe', hqep', hvg', Nat.le_trans ht'_le (htcur_mono _), by simpa [esM1, hM1, hbM_eq] using hact_phase t' ss0 rs0 ha, ?_, by simpa [esLoc1, esM1, hM1, hbM_eq, htr1] using htr_eq⟩
        intro htcur_eq; by_cases hS : Party.senderOf t' = P
        · rw [hS, htcur1 P] at htcur_eq; simp at htcur_eq; exact absurd htcur_eq.symm ht'
        · rw [htcur1 (Party.senderOf t')] at htcur_eq; simp only [hS, ↓reduceIte] at htcur_eq; simp only [hM1, hbM_eq, hidx1, Function.update_of_ne hS]; exact hcnt htcur_eq
    hunalloc := fun sIdx hslt hun => let ⟨u1, u2, u3, u4⟩ := hunalloc' sIdx hslt hun; ⟨u1, by simp [hM1, hbM_eq, u2], u3, u4⟩
    htrans := fun r hr => by simp only [htr1] at hr; let ⟨ht1, ht2, ht3⟩ := hinv.htrans r hr; exact ⟨ht1, ht2, Nat.le_trans ht3 (htcur_mono _)⟩ }

private theorem midInv_postLeak_r71tx {phase1 : Bool} {rem' : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM esL none tblM tblL) {P : Party} {bad : Bool} (coins : BitVec 256)
    (hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true) {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ}
    (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hstL : s₁Loc.st = esLoc.g.st) (hstM : s₁M.st = esM.g.st)
    (hep1 : s₁Loc.epoch = Function.update esLoc.g.epoch P (esLoc.g.epoch P + 1))
    (hidx1 : s₁Loc.idx = Function.update esLoc.g.idx P 0) (htr1 : s₁Loc.trans = esLoc.g.trans) (hwin1 : s₁Loc.win = esLoc.g.win)
    (htL1 : s₁Loc.tL = (if bad && !(esLoc.g.safeCh 3 P) then some (maxOpt esLoc.g.tL (esLoc.g.epoch P + 1)) else esLoc.g.tL))
    (hpl1 : postLeak tL s₁Loc = true) :
    let t0 := esLoc.g.epoch P + 1; let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
    let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
    let vp1Loc : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := pIk.1, vS := some ((fsN).initSender pIk.2) }
    let vp1M : SideVP Pt := { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := pIk.1, vS := some (.inl ((fsN).initSender pIk.2)) }
    let hLoc1 : LocHSt Pt := { esLoc.h with loc := { esLoc.h.loc with cache := Function.update esLoc.h.loc.cache t0 (some (cOut.2.1, pIk.1, pIk.2)) } }
    let hM1 : MultiHSt Pt := { esM.h with cache := Function.update esM.h.cache t0 (some (cOut.2.1, pIk.1, pIk.2, none)) }
    CInv false rem' actEp { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false } none tblM tblL := by
  have hep_other := epoch_other_eq_of_sendsIn_succ_r71tx C encT idOf ℓ q qep tL par ks bs hinv hs_next
  have htcur_all : ∀ Q, (esLoc.g.st Q).tcur = esLoc.g.epoch P := fun Q => by rw [(hinv.hparty_tcur Q).1]; cases P <;> cases Q <;> first | rfl | exact hep_other
  have hact_t0 : actEp (esLoc.g.epoch P + 1) = none := (hinv.hfuture _ (by rw [htcur_all]; omega)).1
  exact midInv_core_r71tx C Dh encT idOf ℓ q qep tL par ks bs (phase1' := false) (actEp1 := actEp)
    (σ' := ((rootPRNG C.F encPt).up (esLoc.g.st P).root ((dhScheme Dh).send (esLoc.g.st P).γ coins).2.2).1)
    (kLoc := ((rootPRNG C.F encPt).up (esLoc.g.st P).root ((dhScheme Dh).send (esLoc.g.st P).γ coins).2.2).2)
    (kM := ((rootPRNG C.F encPt).up (esLoc.g.st P).root ((dhScheme Dh).send (esLoc.g.st P).γ coins).2.2).2)
    (optIdx := none) (stLoc' := esLoc.h) (stM' := esM.h) hinv coins hs_next herase1 hstL hstM hep1 hidx1 htr1 hwin1
    rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun h => Bool.noConfusion h)
    (fun _ => by
      cases phase1 with
      | false =>
        rcases hinv.hphase2 rfl with ⟨cur0, htL0, hlt0, hle0⟩
        cases hbad : (bad && !(esLoc.g.safeCh 3 P))
        · exact ⟨cur0, by rw [htL1]; simp [hbad, htL0], hlt0, hle0⟩
        · exact ⟨maxOpt (some cur0) (esLoc.g.epoch P + 1), by rw [htL1, hbad, htL0]; rfl,
            ltOpt_mono_right_r71tx tL hlt0 (maxOpt_ge_some_left_r71tx cur0 _), fun t' ha' => Nat.le_trans (hle0 t' ha') (maxOpt_ge_some_left_r71tx cur0 _)⟩
      | true =>
        have hpl0 := (hinv.hphase1 rfl).1
        cases hbad : (bad && !(esLoc.g.safeCh 3 P))
        · have : postLeak tL s₁Loc = false := by simp only [postLeak, htL1, hbad, Bool.false_eq_true, ↓reduceIte]; simpa [postLeak] using hpl0
          rw [this] at hpl1; cases hpl1
        · let cur1 := maxOpt esLoc.g.tL (esLoc.g.epoch P + 1)
          have hs1_tL : s₁Loc.tL = some cur1 := by rw [htL1]; simp [hbad, cur1]
          refine ⟨cur1, hs1_tL, by simpa [postLeak, hs1_tL] using hpl1, fun t' ha' => ?_⟩
          cases ha_eq : actEp t' with
          | none => exact absurd ha_eq ha'
          | some pair => have ht'_le := (hinv.hact t' pair.1 pair.2 ha_eq).2.2.2.1; rw [htcur_all] at ht'_le; have := maxOpt_ge_right_r71tx esLoc.g.tL (esLoc.g.epoch P + 1); omega)
    (by simp [hact_t0]) (by simp [hact_t0]) (fun _ _ ha => by rw [hact_t0] at ha; cases ha)
    (fun t0 ss0 rs0 ha => activeSessInv_any_to_phase2 C ℓ encT idOf (hinv.hact t0 ss0 rs0 ha).2.2.2.2.1)
    (fun sIdx hslt hun => let ⟨u1, u2, u3, _⟩ := hinv.hunalloc sIdx hslt hun; ⟨u1, u2, u3, fun h => Bool.noConfusion h⟩)

private theorem midInv_rootPost_phase1_r71tx {rem' : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CInv true (rem' + 1) actEp esLoc esM esL none tblM tblL) {P : Party} (coins : BitVec 256)
    (hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true) {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ}
    (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hstL : s₁Loc.st = esLoc.g.st) (hstM : s₁M.st = esM.g.st)
    (hep1 : s₁Loc.epoch = Function.update esLoc.g.epoch P (esLoc.g.epoch P + 1))
    (hidx1 : s₁Loc.idx = Function.update esLoc.g.idx P 0) (htr1 : s₁Loc.trans = esLoc.g.trans) (hwin1 : s₁Loc.win = esLoc.g.win)
    (hpl1 : postLeak tL s₁Loc = false) {σ' kLoc kM : BitVec 256} {optIdx : Option ℕ} {stLoc' : LocHSt Pt} {stM' : MultiHSt Pt}
    (hroot : RootPost_r71tx q qep tL par ks (esLoc.g.epoch P + 1) esLoc.h stLoc' esM.h stM' kLoc kM optIdx) :
    let t0 := esLoc.g.epoch P + 1; let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
    let ssv : RatchetSenderState (BitVec 256) ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kM) | some sIdx => .inr sIdx
    let vp1Loc : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ((fsN).initSender kLoc) }
    let vp1M : SideVP Pt := { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }
    let hLoc1 : LocHSt Pt := { stLoc' with loc := { stLoc'.loc with cache := Function.update stLoc'.loc.cache t0 (some (cOut.2.1, σ', kLoc)) } }
    let hM1 : MultiHSt Pt := { stM' with cache := Function.update stM'.cache t0 (some (cOut.2.1, σ', kM, optIdx)) }
    ∃ actEp1, CInv true rem' actEp1 { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false } none tblM tblL := by
  rcases hroot with ⟨hcL_eq, hcM_eq, hbM_eq, hlf_eq, hf_other, hcases⟩
  rcases hinv.hphase1 rfl with ⟨_, _, hlf0, hsc0⟩
  have hep_other := epoch_other_eq_of_sendsIn_succ_r71tx C encT idOf ℓ q qep tL par ks bs hinv hs_next
  have htcur_all : ∀ Q, (esLoc.g.st Q).tcur = esLoc.g.epoch P := fun Q => by rw [(hinv.hparty_tcur Q).1]; cases P <;> cases Q <;> first | rfl | exact hep_other
  have hact_t0 : actEp (esLoc.g.epoch P + 1) = none := (hinv.hfuture _ (by rw [htcur_all]; omega)).1
  rcases hcases with ⟨hopt_eq, hkM_eq, hus_eq⟩ | ⟨hopt_eq, hhe, hle, hvg, hkL_eq, hus_eq⟩
  · subst hopt_eq; subst kM
    exact ⟨actEp, midInv_core_r71tx C Dh encT idOf ℓ q qep tL par ks bs (phase1' := true) (actEp1 := actEp) (σ' := σ') (kLoc := kLoc) (kM := kLoc) (optIdx := none) (stLoc' := stLoc') (stM' := stM')
      hinv coins hs_next herase1 hstL hstM hep1 hidx1 htr1 hwin1 hcL_eq hcM_eq hbM_eq hf_other (fun _ _ => rfl)
      (fun _ => ⟨by simpa [postLeak] using hpl1, by simp [hlf_eq, hlf0], fun t' ha' => by simp [hbM_eq, hsc0 t' ha']⟩)
      (fun h => Bool.noConfusion h) (by simp [hact_t0]) (by simp [hact_t0]) (fun _ _ ha => by rw [hact_t0] at ha; cases ha)
      (fun t0 ss0 rs0 ha => (hinv.hact t0 ss0 rs0 ha).2.2.2.2.1)
      (fun sIdx hslt hun => let ⟨u1, u2, u3, u4⟩ := hinv.hunalloc sIdx hslt hun; ⟨by simp [hus_eq, u1], u2, u3, u4⟩)⟩
  · subst hopt_eq; subst kLoc
    let t0 := esLoc.g.epoch P + 1; let sIdx0 := sIdxMain q tL t0
    have hslt0 := sIdxMain_lt_mSessMain q qep tL par t0 (by simp; omega) hvg
    rcases hinv.hunalloc sIdx0 hslt0 (fun t' hhe' heq_s => by rw [sIdxMain_inj q tL hhe' hhe heq_s]; exact hact_t0) with ⟨_, hb0_none, htblM0, htblL0⟩
    let actEp1 : ActMap := Function.update actEp t0 (some ((fsN).initSender (ks sIdx0), (fsN).initReceiver (ks sIdx0)))
    exact ⟨actEp1, midInv_core_r71tx C Dh encT idOf ℓ q qep tL par ks bs (phase1' := true) (actEp1 := actEp1) (σ' := σ') (kLoc := ks sIdx0) (kM := kM) (optIdx := some sIdx0) (stLoc' := stLoc') (stM' := stM')
      hinv coins hs_next herase1 hstL hstM hep1 hidx1 htr1 hwin1 hcL_eq hcM_eq hbM_eq hf_other (fun t ht => by simp [actEp1, ht, t0])
      (fun _ => ⟨by simpa [postLeak] using hpl1, by simp [hlf_eq, hlf0], fun t' ha' => by
        by_cases ht' : t' = t0
        · subst ht'; simp [hbM_eq, sIdx0, hb0_none]
        · simp only [actEp1, Function.update_of_ne ht'] at ha'; simp [hbM_eq, hsc0 t' ha']⟩)
      (fun h => Bool.noConfusion h) (by simp [actEp1, sIdx0, t0]) (by simp [actEp1, sIdx0, t0])
      (fun ss0 rs0 ha => by
        simp only [actEp1, t0, Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha; rcases ha with ⟨rfl, rfl⟩
        refine ⟨hhe, hle, hvg, ?_, by simp [hbM_eq, sIdx0, hb0_none, t0], by simp [hbM_eq, sIdx0, hb0_none, t0]⟩
        simp only [hbM_eq, sIdx0, hb0_none, Option.getD_none, t0]; rw [htblM0, htblL0 rfl]; exact activeSessInv_init C ℓ encT idOf true (ks sIdx0) (bs sIdx0))
      (fun t0' ss0 rs0 ha => (hinv.hact t0' ss0 rs0 ha).2.2.2.2.1)
      (fun sIdx hslt hun => by
        have hne_s : sIdx ≠ sIdx0 := fun heq => by subst heq; have := hun t0 hhe rfl; simp [actEp1] at this
        rcases hinv.hunalloc sIdx hslt (fun t' hhe' hs_eq => by have ht'_ne : t' ≠ t0 := fun heq => (by subst heq; exact hne_s hs_eq.symm); simpa [actEp1, ht'_ne] using hun t' hhe' hs_eq) with ⟨u1, u2, u3, u4⟩
        exact ⟨by simp [hus_eq, sIdx0, t0, hne_s, u1], u2, u3, u4⟩)⟩

private theorem runLocCont_transmit_r71tx (P : Party) (m : Pl ℓ) (r : Option (BitVec 256)) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ)
    (habort : esLoc.abort = false) (hwin : esLoc.g.win = false) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esLoc none =
    match esLoc.g.epMgmt 3 qep P r.isSome with
    | none => rLoc (k none) esLoc none
    | some s₁ => (do
      let (res, h') ← simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁ P (s₁.st P) m none r).run esLoc.h)
      match res with
      | none => rLoc (k none) { esLoc with h := h', abort := true } none
      | some (st', ct) => rLoc (k (some ct)) { g := s₁.record 3 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none) := by
  unfold runLocCont; rw [simulateQ_bind, simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases esLoc.g.epMgmt 3 qep P r.isSome with
  | none => simp [StateT.run_pure, pure_bind, simulateQ_pure]
  | some s₁ =>
    simp only [StateT.run_bind, run_stateT_lift_r71tx, bind_assoc, pure_bind, simulateQ_bind]
    refine bind_congr fun ⟨res, h'⟩ => ?_; cases res with
    | none => simp [StateT.run_set, pure_bind, simulateQ_pure]
    | some pair => rcases esLoc with ⟨g, h, ab⟩; simp at habort; subst habort; simp [StateT.run_set, pure_bind, simulateQ_pure]

private theorem runSideCont_transmit_r71tx (la : Bool) (P : Party) (m : Pl ℓ) (r : Option (BitVec 256)) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (tbl : ℕ → SessHSt Pt ℓ)
    (habort : esS.abort = false) (hwin : esS.g.win = false) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esS none tbl =
    match esS.g.epMgmt 3 qep P r.isSome with
    | none => rSide la (k none) esS none tbl
    | some s₁ => (do
      let ((res, h'), stP') ← (simulateQ (pubIN la) ((vSend (hkMN la) s₁ P (s₁.st P) m none r).run esS.h)).run (fun _ => false, tbl)
      match res with
      | none => rSideSt la (k none) { esS with h := h', abort := true } none stP'
      | some (st', ct) => rSideSt la (k (some ct)) { g := s₁.record 3 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none stP') := by
  unfold runSideCont runSideContSt_r71tx; rw [simulateQ_bind, simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases esS.g.epMgmt 3 qep P r.isSome with
  | none => simp [StateT.run_pure, pure_bind, simulateQ_pure, simulateQ_bind]
  | some s₁ =>
    simp only [StateT.run_bind, run_stateT_lift_r71tx, bind_assoc, pure_bind, simulateQ_bind, map_bind]
    refine bind_congr fun ⟨⟨res, h'⟩, stP'⟩ => ?_; cases res with
    | none => simp [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]
    | some pair => rcases esS with ⟨g, h, ab⟩; simp at habort; subst habort; simp [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]

attribute [local irreducible] vSendTailM_r71tx in
private theorem vSend_loc_new_none_r71tx (s₁Loc : LocCtx Pt ℓ) (P : Party) (m : Pl ℓ) (h : LocHSt Pt) (hs : (s₁Loc.st P).id.sendsIn ((s₁Loc.st P).tcur + 1) = true) :
    simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁Loc P (s₁Loc.st P) m none none).run h) =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun coins => simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins)).run h)) := by
  have h1 : vSend hkLocN s₁Loc P (s₁Loc.st P) m none none = (StateT.lift (sampleT (BitVec 256)) >>= fun coins => vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins)) := by
    rw [vSend_eq_bind_tailM_r71tx]; conv_rhs => enter [2]; ext coins; rw [vSend_eq_bind_tailM_r71tx]
    dsimp only [vSendStep1, hooksLocalMainSlot]; simp only [hs, ↓reduceIte, bind_assoc, pure_bind]
  rw [h1, StateT.run_bind, run_stateT_lift_r71tx, simulateQ_bind, simulateQ_bind, sim_sampleT_fixed]; simp only [simulateQ_pure, bind_assoc, pure_bind]

attribute [local irreducible] vSendTailM_r71tx in
private theorem vSend_multi_new_none_r71tx (la : Bool) (s₁M : SideCtx Pt ℓ) (P : Party) (m : Pl ℓ) (h : MultiHSt Pt) (stP : PubSt Pt ℓ)
    (hs : (s₁M.st P).id.sendsIn ((s₁M.st P).tcur + 1) = true) :
    (simulateQ (pubIN la) ((vSend (hkMN la) s₁M P (s₁M.st P) m none none).run h)).run stP =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun coins => (simulateQ (pubIN la) ((vSend (hkMN la) s₁M P (s₁M.st P) m none (some coins)).run h)).run stP) := by
  have h1 : vSend (hkMN la) s₁M P (s₁M.st P) m none none = (StateT.lift (sampleT (BitVec 256)) >>= fun coins => vSend (hkMN la) s₁M P (s₁M.st P) m none (some coins)) := by
    rw [vSend_eq_bind_tailM_r71tx]; conv_rhs => enter [2]; ext coins; rw [vSend_eq_bind_tailM_r71tx]
    dsimp only [vSendStep1, hooksFSMultiBucketAuth]; simp only [hs, ↓reduceIte, bind_assoc, pure_bind]
  rw [h1, StateT.run_bind, run_stateT_lift_r71tx, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run]
  simp only [simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]

attribute [local irreducible] rootLocalMainSlot vSendTailM_r71tx in
private theorem vSend_loc_new_coins_r71tx (s₁Loc : LocCtx Pt ℓ) (P : Party) (m : Pl ℓ) (coins : BitVec 256) (h : LocHSt Pt)
    (t0 : ℕ) (ht0 : (s₁Loc.st P).tcur + 1 = t0) (hs : (s₁Loc.st P).id.sendsIn t0 = true) :
    let cOut := (dhScheme Dh).send (s₁Loc.st P).γ coins
    simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins)).run h) =
      (do let ((σ', kVal), stLoc') ← simulateQ (keySlotFixedImpl ks) ((rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep (mSessMain q qep tL) tL par t0 (postLeak tL s₁Loc) cOut.2.2 (s₁Loc.st P).root).run h)
          let vp1Loc : LocVP Pt := { s₁Loc.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ((fsN).initSender kVal) }
          simulateQ (keySlotFixedImpl ks) ((vSendTailM_r71tx hkLocN s₁Loc P vp1Loc m).run { stLoc' with loc := { stLoc'.loc with cache := Function.update stLoc'.loc.cache t0 (some (cOut.2.1, σ', kVal)) } })) := by
  intro cOut
  have h1 : vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins) = (do
      let (σ', kVal) ← rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep (mSessMain q qep tL) tL par t0 (postLeak tL s₁Loc) cOut.2.2 (s₁Loc.st P).root
      modify fun (st : LocHSt Pt) => { st with loc := { st.loc with cache := Function.update st.loc.cache t0 (some (cOut.2.1, σ', kVal)) } }
      vSendTailM_r71tx hkLocN s₁Loc P { s₁Loc.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ((fsN).initSender kVal) } m) := by
    rw [vSend_eq_bind_tailM_r71tx]; dsimp only [vSendStep1, hooksLocalMainSlot, cOut]; simp only [ht0, hs, ↓reduceIte, bind_assoc, pure_bind]
  rw [h1, StateT.run_bind, simulateQ_bind]; exact bind_congr fun ⟨⟨_, _⟩, _⟩ => by simp only [StateT.run_bind, StateT.run_modify, pure_bind]

attribute [local irreducible] rootFSMultiBucketAuth regSessOptMultiBucket vSendTailM_r71tx in
private theorem vSend_multi_new_coins_r71tx (la : Bool) (s₁M : SideCtx Pt ℓ) (P : Party) (m : Pl ℓ) (coins : BitVec 256) (h : MultiHSt Pt) (stP : PubSt Pt ℓ)
    (t0 : ℕ) (ht0 : (s₁M.st P).tcur + 1 = t0) (hs : (s₁M.st P).id.sendsIn t0 = true) :
    let cOut := (dhScheme Dh).send (s₁M.st P).γ coins
    (simulateQ (pubIN la) ((vSend (hkMN la) s₁M P (s₁M.st P) m none (some coins)).run h)).run stP =
      (do let (((σ', kVal, sid), s1), stP1) ← (simulateQ (pubIN la) ((rootFSMultiBucketAuth (T := Pt) (SS := RatchetSenderState (BitVec 256))
            (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (M := Pl ℓ) (E := Ct) (rootPRNG C.F encPt) 1 qep tL par t0 (postLeak tL s₁M) cOut.2.2 (s₁M.st P).root).run h)).run stP
          let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 sid s1
          let ssv : RatchetSenderState (BitVec 256) ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kVal) | some sIdx => .inr sIdx
          let vp1M : SideVP Pt := { s₁M.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }
          (simulateQ (pubIN la) ((vSendTailM_r71tx (hkMN la) s₁M P vp1M m).run { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kVal, optIdx)) })).run stP1) := by
  intro cOut
  have h1 : vSend (hkMN la) s₁M P (s₁M.st P) m none (some coins) = (do
      let (σ', kVal, sid) ← rootFSMultiBucketAuth (T := Pt) (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (M := Pl ℓ) (E := Ct) (rootPRNG C.F encPt) 1 qep tL par t0 (postLeak tL s₁M) cOut.2.2 (s₁M.st P).root
      let (s1 : MultiHSt Pt) ← get; let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 sid s1
      set { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kVal, optIdx)) }
      let ssv : RatchetSenderState (BitVec 256) ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kVal) | some sIdx => .inr sIdx
      vSendTailM_r71tx (hkMN la) s₁M P { s₁M.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv } m) := by
    rw [vSend_eq_bind_tailM_r71tx]; dsimp only [vSendStep1, hooksFSMultiBucketAuth, cOut]; simp only [ht0, hs, ↓reduceIte, bind_assoc, pure_bind]
    exact bind_congr fun ⟨_, _, sid⟩ => bind_congr fun s1 => by cases regSessOptMultiBucket (q + 1) true tL t0 sid s1; rfl
  rw [h1, StateT.run_bind, simulateQ_bind, StateT.run_bind]; exact bind_congr fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => by simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]

attribute [local irreducible] runLocCont runSideCont runSideContSt_r71tx vSendTailM_r71tx in
private theorem vSend_postLeak_coins_leOne_r71tx (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {phase1 : Bool} {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (m : Pl ℓ) (bad : Bool) (coins : BitVec 256) (hshort : m.1.shortB = true) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ)
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM esL none tblM tblL) (hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true)
    {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ} (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hstL : s₁Loc.st = esLoc.g.st) (hstM : s₁M.st = esM.g.st)
    (hep1 : s₁Loc.epoch = Function.update esLoc.g.epoch P (esLoc.g.epoch P + 1)) (hidx1 : s₁Loc.idx = Function.update esLoc.g.idx P 0)
    (htr1 : s₁Loc.trans = esLoc.g.trans) (hwin1 : s₁Loc.win = esLoc.g.win)
    (htL1 : s₁Loc.tL = (if bad && !(esLoc.g.safeCh 3 P) then some (maxOpt esLoc.g.tL (esLoc.g.epoch P + 1)) else esLoc.g.tL))
    (htLM1 : s₁M.tL = s₁Loc.tL) (hpl1 : postLeak tL s₁Loc = true)
    (ih : ∀ u actEp' esLoc' esM' tblM' tblL', CInv false rem' actEp' esLoc' esM' esL none tblM' tblL' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM')) :
    LeOne
      (do let (res, h') ← simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins)).run esLoc.h)
          match res with
          | none => rLoc (k none) { esLoc with h := h', abort := true } none
          | some (st', ct) => rLoc (k (some ct)) { g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none)
      (do let ((res, h'), stP') ← (simulateQ (pubIN false) ((vSend (hkMN false) s₁M P (s₁M.st P) m none (some coins)).run esM.h)).run (fun _ => false, tblM)
          match res with
          | none => rSideSt false (k none) { esM with h := h', abort := true } none stP'
          | some (st', ct) => rSideSt false (k (some ct)) { g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none stP') := by
  have ht0L : (s₁Loc.st P).tcur + 1 = esLoc.g.epoch P + 1 := by rw [hstL, (hinv.hparty_tcur P).1]
  have hsL : (s₁Loc.st P).id.sendsIn (esLoc.g.epoch P + 1) = true := by rw [hstL, (hinv.hparty_id P).1]; exact hs_next
  have ht0M : (s₁M.st P).tcur + 1 = esLoc.g.epoch P + 1 := by rw [hstM, (hinv.hparty_tcur P).2, (hinv.hparty_tcur P).1]
  have hsM : (s₁M.st P).id.sendsIn (esLoc.g.epoch P + 1) = true := by rw [hstM, (hinv.hparty_id P).2]; exact hs_next
  rw [vSend_loc_new_coins_r71tx C Dh encPt encT idOf ℓ q qep tL par ks s₁Loc P m coins esLoc.h _ ht0L hsL,
      vSend_multi_new_coins_r71tx C Dh encPt encT idOf ℓ q qep tL par false s₁M P m coins esM.h (fun _ => false, tblM) _ ht0M hsM]; dsimp only
  have hpl1M : postLeak tL s₁M = true := by simp only [postLeak, htLM1]; simpa [postLeak] using hpl1
  have hinv1 := midInv_postLeak_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hinv coins hs_next herase1 hstL hstM hep1 hidx1 htr1 hwin1 htL1 hpl1
  rcases fsSend_record_coupled_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m hshort s₁Loc s₁M _ _ _ _ tblM tblL herase1 (by simpa [hep1] using hs_next) hinv1 with
    ⟨vp2Loc, vp2M, ct, hLoc2, hM2, actEp', tblM', tblL', htailL, htailM, _, hinv2⟩
  simp only [hpl1, hpl1M, rootLocalMainSlot, rootFSMultiBucketAuth, Bool.true_or, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind, regSessOptMultiBucket, hstL, hstM, (hinv.hparty_base P).1, (hinv.hparty_base P).2.2]
  rw [htailL, htailM]; simp only [pure_bind, runSideContSt_eq_r71tx, eraseSt_epoch herase1, eraseSt_idx herase1]
  exact ih (some ct) actEp' _ _ tblM' tblL' hinv2.swap_false

attribute [local irreducible] runLocCont runSideCont runSideContSt_r71tx vSendTailM_r71tx in
private theorem step_transmit_leOne_r71tx (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (m : Pl ℓ) (r : Option (BitVec 256)) (hshort : m.1.shortB = true) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ)
    (hinv : CInv false (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (ih : ∀ u actEp' esLoc' esM' tblM' tblL', CInv false rem' actEp' esLoc' esM' esL none tblM' tblL' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM')) :
    LeOne (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esM winEp tblM) := by
  obtain rfl := hinv.hwe; have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  rw [runLocCont_transmit_r71tx C Dh encPt encT idOf ℓ q qep tL par ks P m r k esLoc hinv.habort_loc hinv.hwin_loc,
      runSideCont_transmit_r71tx C Dh encPt encT idOf ℓ q qep tL par false P m r k esM tblM hinv.habort_M hwinM]; dsimp only
  by_cases hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true
  · by_cases hqep : qep < esLoc.g.epoch P + 1
    · rcases epMgmt_new_none_r71tx ℓ qep hinv.herase hs_next hqep with ⟨heL, heM⟩; rw [heL, heM]; exact ih none actEp esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))
    · rcases epMgmt_new_some_r71tx ℓ qep hinv.herase hs_next hqep with ⟨s₁Loc, s₁M, heL, heM, her1, hstL, hstM, hep1, hidx1, htr1, hwin1, htL1, htLM1⟩
      rw [heL, heM]; dsimp only
      have hsL1 : (s₁Loc.st P).id.sendsIn ((s₁Loc.st P).tcur + 1) = true := by rw [hstL, (hinv.hparty_id P).1, (hinv.hparty_tcur P).1]; exact hs_next
      have hsM1 : (s₁M.st P).id.sendsIn ((s₁M.st P).tcur + 1) = true := by rw [hstM, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2, (hinv.hparty_tcur P).1]; exact hs_next
      have hpl1 : postLeak tL s₁Loc = true := by
        rcases hinv.hphase2 rfl with ⟨cur0, htL0, hlt0, _⟩
        cases hbad : (r.isSome && !(esLoc.g.safeCh 3 P))
        · simp [postLeak, htL1, hbad, htL0, hlt0]
        · simp only [postLeak, htL1, hbad, ↓reduceIte, htL0]; exact ltOpt_mono_right_r71tx tL hlt0 (maxOpt_ge_some_left_r71tx cur0 _)
      cases r with
      | some coins => simp only [Option.isSome_some] at htL1; exact vSend_postLeak_coins_leOne_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m true coins hshort k hinv hs_next her1 hstL hstM hep1 hidx1 htr1 hwin1 htL1 htLM1 hpl1 ih
      | none =>
        simp only [Option.isSome_none] at htL1
        rw [vSend_loc_new_none_r71tx C Dh encPt encT idOf ℓ q qep tL par ks s₁Loc P m esLoc.h hsL1,
            vSend_multi_new_none_r71tx C Dh encPt encT idOf ℓ q qep tL par false s₁M P m esM.h (fun _ => false, tblM) hsM1]; simp only [bind_assoc]
        exact leOne_bind ($ᵗ (BitVec 256)) fun coins _ => vSend_postLeak_coins_leOne_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m false coins hshort k hinv hs_next her1 hstL hstM hep1 hidx1 htr1 hwin1 htL1 htLM1 hpl1 ih
  · simp only [Bool.not_eq_true] at hs_next
    by_cases hqep : qep < esLoc.g.epoch P
    · rcases epMgmt_same_none_r71tx ℓ qep hinv.herase hs_next hqep with ⟨heL, heM⟩; rw [heL, heM]; exact ih none actEp esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))
    · rcases epMgmt_same_some_r71tx ℓ qep hinv.herase hs_next hqep with ⟨heL, heM⟩; rw [heL, heM]; dsimp only; rw [vSend_run_eq_tail_r71tx, vSend_run_eq_tail_r71tx]
      dsimp only [vSendStep1]; simp only [(hinv.hparty_id P).1, (hinv.hparty_tcur P).1, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2, hs_next, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      have hesL_id : ({ g := { esLoc.g with st := Function.update esLoc.g.st P (esLoc.g.st P) }, h := esLoc.h, abort := false } : LocESt Pt ℓ) = esLoc := by
        have hab := hinv.habort_loc; rcases esLoc with ⟨g, _, ab⟩; simp at hab; subst hab; cases g; simp
      have hesM_id : ({ g := { esM.g with st := Function.update esM.g.st P (esM.g.st P) }, h := esM.h, abort := false } : SideESt Pt ℓ) = esM := by
        have hab := hinv.habort_M; rcases esM with ⟨g, _, ab⟩; simp at hab; subst hab; cases g; simp
      rcases fsSend_record_coupled_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m hshort esLoc.g esM.g (esLoc.g.st P) (esM.g.st P) esLoc.h esM.h tblM tblL hinv.herase (sendsIn_of_succ_false_r71tx P _ hs_next)
        (by rw [hesL_id, hesM_id]; exact (hinv.mono_rem (Nat.le_succ rem')).swap_false) with ⟨vp2Loc, vp2M, ct, hLoc2, hM2, actEp', tblM', tblL', htailL, htailM, _, hinv2⟩
      rw [htailL, htailM]; simp only [pure_bind, runSideContSt_eq_r71tx, eraseSt_epoch hinv.herase, eraseSt_idx hinv.herase]
      exact ih (some ct) actEp' _ _ tblM' tblL' hinv2.swap_false

attribute [local irreducible] rootLocalMainSlot rootFSMultiBucketAuth regSessOptMultiBucket runLocCont runSideCont runSideContSt_r71tx vSendTailM_r71tx in
private theorem vSend_noLeak_coins_leAdd_r71tx (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM : SideESt Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (m : Pl ℓ) (coins : BitVec 256) (hshort : m.1.shortB = true) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ)
    (hinv : CInv true (rem' + 1) actEp esLoc esM esM none tblM tblL) (hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true)
    {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ} (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hstL : s₁Loc.st = esLoc.g.st) (hstM : s₁M.st = esM.g.st)
    (hep1 : s₁Loc.epoch = Function.update esLoc.g.epoch P (esLoc.g.epoch P + 1)) (hidx1 : s₁Loc.idx = Function.update esLoc.g.idx P 0)
    (htr1 : s₁Loc.trans = esLoc.g.trans) (hwin1 : s₁Loc.win = esLoc.g.win) (htLM1 : s₁M.tL = s₁Loc.tL) (hpl1 : postLeak tL s₁Loc = false)
    (ih : ∀ u actEp' esLoc' esM' esL' tblM' tblL', CInv true rem' actEp' esLoc' esM' esL' none tblM' tblL' → LeAdd (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') (rSide true (k u) esL' none tblL')) :
    LeAdd
      (do let (res, h') ← simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins)).run esLoc.h)
          match res with
          | none => rLoc (k none) { esLoc with h := h', abort := true } none
          | some (st', ct) => rLoc (k (some ct)) { g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none)
      (do let ((res, h'), stP') ← (simulateQ (pubIN false) ((vSend (hkMN false) s₁M P (s₁M.st P) m none (some coins)).run esM.h)).run (fun _ => false, tblM)
          match res with
          | none => rSideSt false (k none) { esM with h := h', abort := true } none stP'
          | some (st', ct) => rSideSt false (k (some ct)) { g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none stP')
      (do let ((res, h'), stP') ← (simulateQ (pubIN true) ((vSend (hkMN true) s₁M P (s₁M.st P) m none (some coins)).run esM.h)).run (fun _ => false, tblL)
          match res with
          | none => rSideSt true (k none) { esM with h := h', abort := true } none stP'
          | some (st', ct) => rSideSt true (k (some ct)) { g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none stP') := by
  let t0 := esLoc.g.epoch P + 1
  have ht0L : (s₁Loc.st P).tcur + 1 = t0 := by rw [hstL, (hinv.hparty_tcur P).1]
  have hsL : (s₁Loc.st P).id.sendsIn t0 = true := by rw [hstL, (hinv.hparty_id P).1]; exact hs_next
  have ht0M : (s₁M.st P).tcur + 1 = t0 := by rw [hstM, (hinv.hparty_tcur P).2, (hinv.hparty_tcur P).1]
  have hsM : (s₁M.st P).id.sendsIn t0 = true := by rw [hstM, (hinv.hparty_id P).2]; exact hs_next
  rw [vSend_loc_new_coins_r71tx C Dh encPt encT idOf ℓ q qep tL par ks s₁Loc P m coins esLoc.h t0 ht0L hsL,
      vSend_multi_new_coins_r71tx C Dh encPt encT idOf ℓ q qep tL par false s₁M P m coins esM.h (fun _ => false, tblM) t0 ht0M hsM,
      vSend_multi_new_coins_r71tx C Dh encPt encT idOf ℓ q qep tL par true s₁M P m coins esM.h (fun _ => false, tblL) t0 ht0M hsM]; dsimp only
  have hpl1M : postLeak tL s₁M = false := by simp only [postLeak, htLM1]; simpa [postLeak] using hpl1
  have hsender_t0 : Party.senderOf t0 = P := (eq_senderOf_of_sendsIn hs_next).symm
  rcases hinv.hfuture t0 (by rw [hsender_t0, (hinv.hparty_tcur P).1]; omega) with ⟨hact_t0, _, _, hfL_t0, hfM_t0, hsesM_t0⟩
  have hun_t0 : validGuessBucketParAuth 1 tL par t0 = true → t0 ≤ qep + 1 → esLoc.h.usedSlot (sIdxMain q tL t0) = false := fun hvg hle => by
    have hhe := healedBy_imp_healEpoch_le tL t0 (by simp [validGuessBucketParAuth, lastLeakGuessAdmissible] at hvg; exact hvg.1)
    exact (hinv.hunalloc _ (sIdxMain_lt_mSessMain q qep tL par t0 (by simp; omega) hvg) fun t' hhe' hs_eq => by rw [sIdxMain_inj q tL hhe' hhe hs_eq]; exact hact_t0).1
  let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
  let mkSide := fun (la : Bool) (σ' kM : BitVec 256) (optIdx : Option ℕ) (s2 : MultiHSt Pt) (stP0 : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) => (do
    let ssv : RatchetSenderState (BitVec 256) ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kM) | some sIdx => .inr sIdx
    let vp1M : SideVP Pt := { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }
    let ((res, h'), stP') ← (simulateQ (pubIN la) ((vSendTailM_r71tx (hkMN la) s₁M P vp1M m).run { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kM, optIdx)) })).run stP0
    match res with
    | none => rSideSt la (k none) { esM with h := h', abort := true } none stP'
    | some (st', ct) => rSideSt la (k (some ct)) { g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none stP')
  simp only [hpl1, hpl1M, hstL, hstM, (hinv.hparty_base P).1, (hinv.hparty_base P).2.2, bind_assoc]
  refine root_coupled_leAdd_r71tx C encPt encT idOf ℓ q qep tL par ks t0 cOut.2.2 (esLoc.g.st P).root esLoc.h esM.h tblM tblL
    (fun σ' kLoc stLoc' => do
      let vp1Loc : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ((fsN).initSender kLoc) }
      let (res, h') ← simulateQ (keySlotFixedImpl ks) ((vSendTailM_r71tx hkLocN s₁Loc P vp1Loc m).run { stLoc' with loc := { stLoc'.loc with cache := Function.update stLoc'.loc.cache t0 (some (cOut.2.1, σ', kLoc)) } })
      match res with
      | none => rLoc (k none) { esLoc with h := h', abort := true } none
      | some (st', ct) => rLoc (k (some ct)) { g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none)
    (mkSide false) (mkSide true) hfL_t0 hfM_t0 hsesM_t0 hun_t0 ?_
  intro σ' kLoc kM optIdx stLoc' stM' stPM' stPL' hstPM hstPL hroot; subst hstPM hstPL
  rcases midInv_rootPost_phase1_r71tx C Dh encT idOf ℓ q qep tL par ks bs hinv coins hs_next herase1 hstL hstM hep1 hidx1 htr1 hwin1 hpl1 hroot with ⟨actEp1, hinv1⟩
  have hsends1 : P.sendsIn (s₁Loc.epoch P) = true := by simpa [hep1] using hs_next
  cases optIdx <;>
    (dsimp only [mkSide, t0, cOut] at hinv1 ⊢
     rcases fsSend_record_coupled_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m hshort s₁Loc s₁M _ _ _ _ tblM tblL herase1 hsends1 hinv1 with
       ⟨vp2Loc, vp2M, ct, hLoc2, hM2, actEp', tblM', tblL', htailL, htailM, htailLa, hinv2⟩
     rw [htailL, htailM, htailLa rfl]; simp only [pure_bind, runSideContSt_eq_r71tx, eraseSt_epoch herase1, eraseSt_idx herase1]
     exact ih (some ct) actEp' _ _ _ tblM' tblL' hinv2)

attribute [local irreducible] runLocCont runSideCont runSideContSt_r71tx vSendTailM_r71tx in
private theorem step_transmit_phase1_leAdd_r71tx (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (m : Pl ℓ) (r : Option (BitVec 256)) (hshort : m.1.shortB = true) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ)
    (hinv : CInv true (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (ih_phase2 : ∀ u actEp' esLoc' esM' tblM' tblL', CInv false rem' actEp' esLoc' esM' esM none tblM' tblL' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM'))
    (ih : ∀ u actEp' esLoc' esM' esL' tblM' tblL', CInv true rem' actEp' esLoc' esM' esL' none tblM' tblL' → LeAdd (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') (rSide true (k u) esL' none tblL')) :
    LeAdd (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esM winEp tblM)
      (rSide true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esL winEp tblL) := by
  obtain rfl := hinv.hwe; rcases hinv.hphase1 rfl with ⟨_, hesL, _, _⟩; subst esL
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  rw [runLocCont_transmit_r71tx C Dh encPt encT idOf ℓ q qep tL par ks P m r k esLoc hinv.habort_loc hinv.hwin_loc,
      runSideCont_transmit_r71tx C Dh encPt encT idOf ℓ q qep tL par false P m r k esM tblM hinv.habort_M hwinM,
      runSideCont_transmit_r71tx C Dh encPt encT idOf ℓ q qep tL par true P m r k esM tblL hinv.habort_M hwinM]; dsimp only
  by_cases hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true
  · by_cases hqep : qep < esLoc.g.epoch P + 1
    · rcases epMgmt_new_none_r71tx ℓ qep hinv.herase hs_next hqep with ⟨heL, heM⟩; rw [heL, heM]; exact ih none actEp esLoc esM esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))
    · rcases epMgmt_new_some_r71tx ℓ qep hinv.herase hs_next hqep with ⟨s₁Loc, s₁M, heL, heM, her1, hstL, hstM, hep1, hidx1, htr1, hwin1, htL1, htLM1⟩
      rw [heL, heM]; dsimp only
      have hsL1 : (s₁Loc.st P).id.sendsIn ((s₁Loc.st P).tcur + 1) = true := by rw [hstL, (hinv.hparty_id P).1, (hinv.hparty_tcur P).1]; exact hs_next
      have hsM1 : (s₁M.st P).id.sendsIn ((s₁M.st P).tcur + 1) = true := by rw [hstM, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2, (hinv.hparty_tcur P).1]; exact hs_next
      by_cases hpl1 : postLeak tL s₁Loc = true
      · refine leAdd_of_le_main ?_; cases r with
        | some coins => simp only [Option.isSome_some] at htL1; exact vSend_postLeak_coins_leOne_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m true coins hshort k hinv hs_next her1 hstL hstM hep1 hidx1 htr1 hwin1 htL1 htLM1 hpl1 ih_phase2
        | none =>
          simp only [Option.isSome_none] at htL1
          rw [vSend_loc_new_none_r71tx C Dh encPt encT idOf ℓ q qep tL par ks s₁Loc P m esLoc.h hsL1,
              vSend_multi_new_none_r71tx C Dh encPt encT idOf ℓ q qep tL par false s₁M P m esM.h (fun _ => false, tblM) hsM1]; simp only [bind_assoc]
          exact leOne_bind ($ᵗ (BitVec 256)) fun coins _ => vSend_postLeak_coins_leOne_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m false coins hshort k hinv hs_next her1 hstL hstM hep1 hidx1 htr1 hwin1 htL1 htLM1 hpl1 ih_phase2
      · simp only [Bool.not_eq_true] at hpl1; cases r with
        | some coins => exact vSend_noLeak_coins_leAdd_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m coins hshort k hinv hs_next her1 hstL hstM hep1 hidx1 htr1 hwin1 htLM1 hpl1 ih
        | none =>
          rw [vSend_loc_new_none_r71tx C Dh encPt encT idOf ℓ q qep tL par ks s₁Loc P m esLoc.h hsL1,
              vSend_multi_new_none_r71tx C Dh encPt encT idOf ℓ q qep tL par false s₁M P m esM.h (fun _ => false, tblM) hsM1,
              vSend_multi_new_none_r71tx C Dh encPt encT idOf ℓ q qep tL par true s₁M P m esM.h (fun _ => false, tblL) hsM1]; simp only [bind_assoc]
          exact leAdd_bind ($ᵗ (BitVec 256)) fun coins _ => vSend_noLeak_coins_leAdd_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m coins hshort k hinv hs_next her1 hstL hstM hep1 hidx1 htr1 hwin1 htLM1 hpl1 ih
  · simp only [Bool.not_eq_true] at hs_next
    by_cases hqep : qep < esLoc.g.epoch P
    · rcases epMgmt_same_none_r71tx ℓ qep hinv.herase hs_next hqep with ⟨heL, heM⟩; rw [heL, heM]; exact ih none actEp esLoc esM esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))
    · rcases epMgmt_same_some_r71tx ℓ qep hinv.herase hs_next hqep with ⟨heL, heM⟩; rw [heL, heM]; dsimp only; rw [vSend_run_eq_tail_r71tx, vSend_run_eq_tail_r71tx, vSend_run_eq_tail_r71tx]
      dsimp only [vSendStep1]; simp only [(hinv.hparty_id P).1, (hinv.hparty_tcur P).1, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2, hs_next, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      have hesL_id : ({ g := { esLoc.g with st := Function.update esLoc.g.st P (esLoc.g.st P) }, h := esLoc.h, abort := false } : LocESt Pt ℓ) = esLoc := by
        have hab := hinv.habort_loc; rcases esLoc with ⟨g, _, ab⟩; simp at hab; subst hab; cases g; simp
      have hesM_id : ({ g := { esM.g with st := Function.update esM.g.st P (esM.g.st P) }, h := esM.h, abort := false } : SideESt Pt ℓ) = esM := by
        have hab := hinv.habort_M; rcases esM with ⟨g, _, ab⟩; simp at hab; subst hab; cases g; simp
      rcases fsSend_record_coupled_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓ P m hshort esLoc.g esM.g (esLoc.g.st P) (esM.g.st P) esLoc.h esM.h tblM tblL hinv.herase (sendsIn_of_succ_false_r71tx P _ hs_next)
        (by rw [hesL_id, hesM_id]; exact hinv.mono_rem (Nat.le_succ rem')) with ⟨vp2Loc, vp2M, ct, hLoc2, hM2, actEp', tblM', tblL', htailL, htailM, htailLa, hinv2⟩
      rw [htailL, htailM, htailLa rfl]; simp only [pure_bind, runSideContSt_eq_r71tx, eraseSt_epoch hinv.herase, eraseSt_idx hinv.herase]
      exact ih (some ct) actEp' _ _ _ tblM' tblL' hinv2

/-! ### Deliver and Corrupt Helpers -/

private theorem halted_exit_leOne_r71dc (oa : Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ) (winEp : Option ℕ) (tblM : ℕ → SessHSt Pt ℓ)
    (hhalt : (esLoc.abort || esLoc.g.win) = true) (habort : esM.abort = esLoc.abort) (herase : eraseSt esM.g = eraseSt esLoc.g) :
    LeOne (rLoc oa esLoc winEp) (rSide false oa esM winEp tblM) := by
  unfold runLocCont runSideCont
  have heq := slot_eq_loc_of_postLeak_or_halted_r71dc (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 q qep (mSessMain q qep tL) tL par ks oa esLoc.g esLoc.h esLoc.abort winEp (Or.inl hhalt)
  change LeOne _ _; rw [show ({ g := esLoc.g, h := esLoc.h, abort := esLoc.abort } : LocESt Pt ℓ) = esLoc from rfl] at heq
  rw [heq]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt.halted_leOne
    (hooksLocalBucketAuthMain (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 qep tL) (hkMN false) 1 qep (fsN).maxSkip tL par (pubIN false) (fun n s => pubFsMultiImpl_inl_run _ n s)
    oa { g := esLoc.g, h := esLoc.h.loc, abort := esLoc.abort } esM winEp (fun _ => false, tblM) hhalt habort (eraseSt_win herase) (eraseSt_leaks herase) (eraseSt_corrs herase)

private theorem runLocCont_corr_true_r71dc (P : Party) (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ)
    (hab : esLoc.abort = false) (hwin : esLoc.g.win = false) (hcorr : esLoc.g.corrAllowed P = true) :
    let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esLoc none = rLoc (k (some stOut)) { esLoc with g := esLoc.g.afterCorr P } none := by
  intro stOut; unfold runLocCont; rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implLocalMainSlot, QueryImpl.add_apply_inr, hooksLocalMainSlot]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, StateT.run_get, pure_bind]; simp [hab, hwin, hcorr, stOut]

private theorem runSideCont_corr_true_r71dc (la : Bool) (P : Party) (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ)
    (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ) (tbl tbl1 : ℕ → SessHSt Pt ℓ) (h1 : MultiHSt Pt)
    (hab : esM.abort = false) (hwin : esM.g.win = false) (hcorr : esM.g.corrAllowed P = true)
    (hid : (esLoc.g.st P).id = P ∧ (esM.g.st P).id = P) (htcur : (esM.g.st P).tcur = (esLoc.g.st P).tcur)
    (hbase : (esM.g.st P).γ = (esLoc.g.st P).γ ∧ (esM.g.st P).curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ (esM.g.st P).root = (esLoc.g.st P).root)
    (hany : ((List.range (q + 1)).any (fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false)) = false)
    (hvR_eq : (fun t => if t < q + 1 then match (esM.g.st P).vR t with | some (.inl rs) => some rs | _ => none else none) = (esLoc.g.st P).vR)
    (hvS_run : ((esM.g.st P).vS = (esLoc.g.st P).vS.map Sum.inl ∧ h1 = esM.h ∧ tbl1 = tbl) ∨
      (la = false ∧ ∃ ss sIdx0 sM', (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inr sIdx0) ∧
        ((_root_.CryptoGames.FSAEAD.Thm5.corruptSenderH (lChainPRG C.F) (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _)).run (tbl sIdx0) = pure (some ss, sM') ∧
        h1 = { esM.h with book := Function.update esM.h.book sIdx0 (some { sCorr := true, fsCount := ((esM.h.book sIdx0).getD {}).fsCount, fsTrans := ((esM.h.book sIdx0).getD {}).fsTrans }) } ∧
        tbl1 = Function.update tbl sIdx0 sM')) :
    let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM none tbl =
      rSide la (k (some stOut)) { esM with g := esM.g.afterCorr P, h := h1 } none tbl1 := by
  intro stOut
  have hany_gen : ∀ f : ℕ → Bool, (∀ t, f t = match (esM.g.st P).vR t with | some (.inr _) => true | _ => false) → (List.range (q + 1)).any f = false := fun f hf => by rw [funext hf]; exact hany
  have hstOut_gen : ∀ vS0 vR', vS0 = (esLoc.g.st P).vS → (∀ t, vR' t = if t < q + 1 then match (esM.g.st P).vR t with | some (.inl rs) => some rs | _ => none else none) →
      realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS0 vR' = stOut := fun vS0 vR' hvS0 hvR' => by
    subst hvS0; rw [funext hvR', hvR_eq]; simp [realParty, stOut, hid.1, hid.2, hbase.1, hbase.2.1, hbase.2.2, htcur]
  rw [runSideCont_step]
  have hhead : (simulateQ (pubIN la) ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL (.inr (.inr P))).run (esM, none))).run (fun _ => false, tbl) =
      pure ((some stOut, ({ esM with g := esM.g.afterCorr P, h := h1 }, none)), (fun _ => false, tbl1)) := by
    dsimp only [implFSMultiBucketAuth, hooksFSMultiBucketAuth]
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, hcorr, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.false_and, stateT_lift_run, simulateQ_bind, bind_assoc]
    rcases hvS_run with ⟨hvM_eq, rfl, rfl⟩ | ⟨rfl, ss, sIdx0, sM', hvL_eq, hvM_eq, hcs, rfl, rfl⟩
    · rw [hvM_eq]; rcases hvL : (esLoc.g.st P).vS with _ | ss <;>
        (simp only [Option.map, StateT.run_pure, simulateQ_pure, pure_bind]; split_ifs with hif
         · exfalso; rw [hany_gen _ (fun t => by cases (esM.g.st P).vR t with | none => rfl | some s => cases s <;> rfl)] at hif; cases hif
         · simp only [StateT.run_pure, simulateQ_pure, pure_bind, StateT.run_set, StateT.run_bind]
           rw [hstOut_gen _ _ hvL.symm (fun t => by by_cases ht : t < q + 1 <;> simp only [ht, ↓reduceIte]; cases (esM.g.st P).vR t with | none => rfl | some s => cases s <;> rfl)])
    · rw [hvM_eq]; simp only [StateT.run_bind, simulateQ_bind, bind_assoc]; rw [liftFS_corruptSender_run C encT idOf ℓ sIdx0 esM.h tbl hcs]
      simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]; split_ifs with hif
      · exfalso; rw [hany_gen _ (fun t => by cases (esM.g.st P).vR t with | none => rfl | some s => cases s <;> rfl)] at hif; cases hif
      · simp only [StateT.run_pure, simulateQ_pure, pure_bind, StateT.run_set, StateT.run_bind]
        rw [hstOut_gen _ _ hvL_eq.symm (fun t => by by_cases ht : t < q + 1 <;> simp only [ht, ↓reduceIte]; cases (esM.g.st P).vR t with | none => rfl | some s => cases s <;> rfl)]
  erw [hhead]; rw [pure_bind]; rfl

private theorem step_corrupt_postLeak_leOne_r71dc {phase1 : Bool} {rem' : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ) (hinv : CInv phase1 (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (hcorr : esLoc.g.corrAllowed P = true) (hpl_after : postLeak tL (esLoc.g.afterCorr P) = true)
    (ih : ∀ u esLoc' esM' tblM', CInv false rem' actEp esLoc' esM' esM' none tblM' tblM' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM')) :
    LeOne (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM winEp tblM) := by
  obtain rfl := hinv.hwe
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  have hcorrM : esM.g.corrAllowed P = true := (eraseSt_corrAllowed hinv.herase P).trans hcorr
  let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
  rw [runLocCont_corr_true_r71dc C Dh encPt encT idOf ℓ q qep tL par ks P k esLoc hinv.habort_loc hinv.hwin_loc hcorr]
  have hact_false : ∀ t0 ss0 rs0, actEp t0 = some (ss0, rs0) →
      ActiveSessInv C ℓ encT idOf false (ks (sIdxMain q tL t0)) ss0 rs0 ((esM.h.book (sIdxMain q tL t0)).getD {}) (tblM (sIdxMain q tL t0)) (tblL (sIdxMain q tL t0)) :=
    fun t0 ss0 rs0 ha => activeSessInv_any_to_phase2 C ℓ encT idOf (hinv.hact t0 ss0 rs0 ha).2.2.2.2.1
  have hvS_step : ∃ (h1 : MultiHSt Pt) (tblM1 : ℕ → SessHSt Pt ℓ),
      (((esM.g.st P).vS = (esLoc.g.st P).vS.map Sum.inl ∧ h1 = esM.h ∧ tblM1 = tblM) ∨
        (false = false ∧ ∃ ss sIdx0 sM', (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inr sIdx0) ∧
          ((_root_.CryptoGames.FSAEAD.Thm5.corruptSenderH (lChainPRG C.F) (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _)).run (tblM sIdx0) = pure (some ss, sM') ∧
          h1 = { esM.h with book := Function.update esM.h.book sIdx0 (some { sCorr := true, fsCount := ((esM.h.book sIdx0).getD {}).fsCount, fsTrans := ((esM.h.book sIdx0).getD {}).fsTrans }) } ∧
          tblM1 = Function.update tblM sIdx0 sM')) ∧
      h1.cache = esM.h.cache ∧ h1.fTable = esM.h.fTable ∧ h1.sessions = esM.h.sessions ∧
      (∀ t0 ss0 rs0, actEp t0 = some (ss0, rs0) → let sIdx := sIdxMain q tL t0
        ActiveSessInv C ℓ encT idOf false (ks sIdx) ss0 rs0 ((h1.book sIdx).getD {}) (tblM1 sIdx) (tblL sIdx) ∧
        ((h1.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧ ((h1.book sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans) ∧
      (∀ sIdx, sIdx < mSessMain q qep tL → (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx → actEp t0 = none) → h1.book sIdx = esM.h.book sIdx ∧ tblM1 sIdx = tblM sIdx) := by
    have hvSP := hinv.hvS P; cases hvL : (esLoc.g.st P).vS with
    | none => rw [hvL] at hvSP; exact ⟨esM.h, tblM, Or.inl ⟨hvSP.1, rfl, rfl⟩, rfl, rfl, rfl, fun t0 ss0 rs0 ha => ⟨hact_false t0 ss0 rs0 ha, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | some ss =>
      rw [hvL] at hvSP; rcases hvSP with ⟨ts, _, _, _, hvSP⟩; cases ha0 : actEp ts with
      | none => rw [ha0] at hvSP; exact ⟨esM.h, tblM, Or.inl ⟨hvSP, rfl, rfl⟩, rfl, rfl, rfl, fun t0 ss0 rs0 ha => ⟨hact_false t0 ss0 rs0 ha, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
      | some pair =>
        rcases pair with ⟨ssA, rsA⟩; rw [ha0] at hvSP; rcases hvSP with ⟨rfl, hvM_eq⟩
        let sIdx0 := sIdxMain q tL ts; rcases activeSessInv_corruptSender C ℓ encT idOf (hact_false ts ss rsA ha0) with ⟨sM', hcs, hinv0'⟩
        let bk0 := (esM.h.book sIdx0).getD {}; let h1 : MultiHSt Pt := { esM.h with book := Function.update esM.h.book sIdx0 (some { bk0 with sCorr := true }) }
        let tblM1 := Function.update tblM sIdx0 sM'
        refine ⟨h1, tblM1, Or.inr ⟨rfl, ss, sIdx0, sM', rfl, hvM_eq, hcs, rfl, rfl⟩, rfl, rfl, rfl, fun t0 ss0 rs0 ha => ?_, fun sIdx hlt hun => ?_⟩
        · by_cases ht : t0 = ts
          · subst ht; rw [ha0] at ha; cases ha; exact ⟨by simpa [h1, tblM1, sIdx0, bk0] using hinv0', by simp [h1, sIdx0, bk0], by simp [h1, sIdx0, bk0]⟩
          · have hne : sIdxMain q tL t0 ≠ sIdx0 := fun heq => ht (sIdxMain_inj q tL (hinv.hact t0 ss0 rs0 ha).1 (hinv.hact ts ss rsA ha0).1 heq)
            simp [h1, tblM1, hne, hact_false t0 ss0 rs0 ha]
        · have hne : sIdx ≠ sIdx0 := fun heq => by subst heq; have := hun ts (hinv.hact ts ss rsA ha0).1 rfl; rw [ha0] at this; cases this
          simp [h1, tblM1, hne]
  rcases hvS_step with ⟨h1, tblM1, hvS_run, h1_cache, h1_fTable, h1_sess, h1_act, h1_un⟩
  let pInr : ℕ → Bool := fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false
  by_cases hany : ((List.range (q + 1)).any pInr) = true
  · refine leOne_of_lhs_zero ?_; unfold runLocCont
    rw [slot_eq_loc_of_postLeak_or_halted_r71dc (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 q qep (mSessMain q qep tL) tL par ks (k (some stOut)) (esLoc.g.afterCorr P) esLoc.h esLoc.abort none (Or.inr hpl_after)]
    obtain ⟨t, _, ht_inr⟩ := List.any_eq_true.mp hany; have hvRt := hinv.hvR P t
    cases hvL_t : (esLoc.g.st P).vR t with
    | none => rw [hvL_t] at hvRt; dsimp only [pInr] at ht_inr; rw [hvRt] at ht_inr; cases ht_inr
    | some rs =>
      rw [hvL_t] at hvRt; rcases hvRt with ⟨hsends_t, htle, hvRt⟩; cases ha_t : actEp t with
      | none => rw [ha_t] at hvRt; dsimp only [pInr] at ht_inr; rw [hvRt] at ht_inr; cases ht_inr
      | some pair =>
        have hvg := (hinv.hact t pair.1 pair.2 ha_t).2.2.1; simp only [validGuessBucketParAuth, Bool.and_eq_true] at hvg
        have hlt_ep := ltOpt_of_healedBy_le tL hvg.1 (show t ≤ esLoc.g.epoch P by rw [← (hinv.hparty_tcur P).1]; exact htle)
        have hP_recv : P = Party.receiverOf t := by
          cases hP : P.other.sendsIn t
          · rw [sendsIn_other, hsends_t] at hP; cases hP
          · simpa using congrArg Party.other (eq_senderOf_of_sendsIn hP)
        exact Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt.cLoc_zero_of_receiver_corr (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 qep tL par P (esLoc.g.epoch P)
          (k (some stOut)) { g := esLoc.g.afterCorr P, h := esLoc.h.loc, abort := esLoc.abort } (by simp [GameState.afterCorr, GameState.leak]) hlt_ep
          (fun tWin hpar => hP_recv.trans (receiverOf_eq_of_sender_par par hvg.2 hpar)) none rfl
  · simp only [Bool.not_eq_true] at hany
    have hvR_eq : (fun t => if t < q + 1 then match (esM.g.st P).vR t with | some (.inl rs) => some rs | _ => none else none) = (esLoc.g.st P).vR := funext fun t => by
      by_cases ht : t < q + 1
      · simp only [ht, ↓reduceIte]
        have hnot : pInr t = false := by cases hp : pInr t with | false => rfl | true => have := List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, hp⟩; rw [hany] at this; cases this
        have hvRt := hinv.hvR P t; cases hvL_t : (esLoc.g.st P).vR t with
        | none => rw [hvL_t] at hvRt; rw [hvRt]
        | some rs => rw [hvL_t] at hvRt; cases ha_t : actEp t with
          | none => rw [ha_t] at hvRt; rw [hvRt.2.2]
          | some pair => rw [ha_t] at hvRt; dsimp only [pInr] at hnot; rw [hvRt.2.2.2] at hnot; cases hnot
      · simp only [ht, ↓reduceIte]; exact ((hinv.hvR_gt P t (by have := hinv.htcur_le P; omega)).1).symm
    rw [runSideCont_corr_true_r71dc C Dh encPt encT idOf ℓ q qep tL par false P k esLoc esM tblM tblM1 h1 hinv.habort_M hwinM hcorrM (hinv.hparty_id P) (hinv.hparty_tcur P).2 (hinv.hparty_base P) hany hvR_eq hvS_run]
    refine ih (some stOut) { esLoc with g := esLoc.g.afterCorr P } { esM with g := esM.g.afterCorr P, h := h1 } tblM1 (CoupledInv.swap_false (esL := esL) (tblL := tblL) ?_)
    let cur := maxOpt esLoc.g.tL (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))
    have htL_after : (esLoc.g.afterCorr P).tL = some cur := rfl
    refine {
      habort_loc := hinv.habort_loc, habort_M := hinv.habort_M, hwin_loc := hinv.hwin_loc, hwe := rfl
      herase := eraseSt_afterCorr hinv.herase P, hep_le := hinv.hep_le, hep_sends := hinv.hep_sends
      hphase1 := fun h => Bool.noConfusion h
      hphase2 := fun _ => ⟨cur, htL_after, by simpa [postLeak, htL_after] using hpl_after, fun t0 ha => by
        cases ha' : actEp t0 with
        | none => exact absurd ha' ha
        | some pair =>
          have hle := (hinv.hact t0 pair.1 pair.2 ha').2.2.2.1; rw [(hinv.hparty_tcur (Party.senderOf t0)).1] at hle
          have hm : esLoc.g.epoch (Party.senderOf t0) ≤ max (esLoc.g.epoch .A) (esLoc.g.epoch .B) := by cases Party.senderOf t0 <;> simp
          exact hle.trans (hm.trans (maxOpt_ge_right_r71tx _ _))⟩
      hparty_id := hinv.hparty_id, hparty_tcur := hinv.hparty_tcur, hparty_base := hinv.hparty_base
      htcur_le := fun Q => by have := hinv.htcur_le Q; change (esLoc.g.st Q).tcur + rem' ≤ q; omega
      hvR_gt := hinv.hvR_gt, hvS := hinv.hvS, hvR := hinv.hvR
      hcache := by change ∀ t, _; rw [h1_cache]; exact hinv.hcache
      hfuture := fun t ht => let ⟨h1', h2', h3', h4', h5', h6'⟩ := hinv.hfuture t ht; ⟨h1', h2', by simpa [h1_cache] using h3', h4', by simpa [h1_fTable] using h5', by simpa [h1_sess] using h6'⟩
      hact := fun t0 ss0 rs0 ha => let ⟨hh1, hh2, hh3, hh4, _, hh6, hh7⟩ := hinv.hact t0 ss0 rs0 ha; let ⟨ha_inv, hcnt, htr⟩ := h1_act t0 ss0 rs0 ha
        ⟨hh1, hh2, hh3, hh4, ha_inv, fun ht => (hh6 ht).trans hcnt.symm, htr.trans hh7⟩
      hunalloc := fun sIdx hlt hun => let ⟨hu1, hu2, hu3, _⟩ := hinv.hunalloc sIdx hlt hun; let ⟨hb_eq, htbl_eq⟩ := h1_un sIdx hlt hun
        ⟨hu1, hb_eq.trans hu2, htbl_eq.trans hu3, fun h => Bool.noConfusion h⟩
      htrans := hinv.htrans }

private theorem step_corrupt_phase1_noLeak_r71dc {rem' : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ) (hinv : CInv true (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (hcorr : esLoc.g.corrAllowed P = true) (hpl_after : postLeak tL (esLoc.g.afterCorr P) = false)
    (ih : ∀ u esLoc' esM' esL', CInv true rem' actEp esLoc' esM' esL' none tblM tblL → LeAdd (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM) (rSide true (k u) esL' none tblL)) :
    LeAdd (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM winEp tblM)
      (rSide true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esL winEp tblL) := by
  obtain rfl := hinv.hwe; rcases hinv.hphase1 rfl with ⟨_, hesL, hlf0, hsc0⟩; subst esL
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  have hcorrM : esM.g.corrAllowed P = true := (eraseSt_corrAllowed hinv.herase P).trans hcorr
  let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
  have hno_act_le : ∀ t0, t0 ≤ esLoc.g.epoch P → actEp t0 = none := fun t0 hle => by
    cases ha : actEp t0 with
    | none => rfl
    | some pair =>
      have hvg := (hinv.hact t0 pair.1 pair.2 ha).2.2.1; simp only [validGuessBucketParAuth, Bool.and_eq_true] at hvg
      have hm : esLoc.g.epoch P ≤ max (esLoc.g.epoch .A) (esLoc.g.epoch .B) := by cases P <;> simp
      have hpl : postLeak tL (esLoc.g.afterCorr P) = true := ltOpt_of_healedBy_le tL hvg.1 (hle.trans (hm.trans (maxOpt_ge_right_r71tx _ _)))
      rw [hpl_after] at hpl; cases hpl
  have hvS_eq : (esM.g.st P).vS = ((esLoc.g.st P).vS).map Sum.inl := by
    have hvSP := hinv.hvS P; cases hvL : (esLoc.g.st P).vS with
    | none => rw [hvL] at hvSP; simp [hvSP.1]
    | some ss => rw [hvL] at hvSP; rcases hvSP with ⟨ts, hts, _, _, hvSP⟩; rw [hno_act_le ts (by rw [← (hinv.hparty_tcur P).1]; exact hts)] at hvSP; simp [hvSP]
  have hvR_M_eq : ∀ t, (esM.g.st P).vR t = ((esLoc.g.st P).vR t).map Sum.inl := fun t => by
    have hvRt := hinv.hvR P t; cases hvL_t : (esLoc.g.st P).vR t with
    | none => rw [hvL_t] at hvRt; simp [hvRt]
    | some rs => rw [hvL_t] at hvRt; rcases hvRt with ⟨_, htle, hvRt⟩; rw [hno_act_le t (by rw [← (hinv.hparty_tcur P).1]; exact htle)] at hvRt; simp [hvRt]
  have hany : ((List.range (q + 1)).any (fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false)) = false :=
    List.any_eq_false.mpr fun t _ => by rw [hvR_M_eq t]; cases (esLoc.g.st P).vR t <;> simp
  have hvR_eq : (fun t => if t < q + 1 then match (esM.g.st P).vR t with | some (.inl rs) => some rs | _ => none else none) = (esLoc.g.st P).vR := funext fun t => by
    by_cases ht : t < q + 1
    · rw [hvR_M_eq t]; cases (esLoc.g.st P).vR t <;> simp [ht]
    · simp [ht, (hinv.hvR_gt P t (by have := hinv.htcur_le P; omega)).1]
  rw [runLocCont_corr_true_r71dc C Dh encPt encT idOf ℓ q qep tL par ks P k esLoc hinv.habort_loc hinv.hwin_loc hcorr,
      runSideCont_corr_true_r71dc C Dh encPt encT idOf ℓ q qep tL par false P k esLoc esM tblM tblM esM.h hinv.habort_M hwinM hcorrM (hinv.hparty_id P) (hinv.hparty_tcur P).2 (hinv.hparty_base P) hany hvR_eq (Or.inl ⟨hvS_eq, rfl, rfl⟩),
      runSideCont_corr_true_r71dc C Dh encPt encT idOf ℓ q qep tL par true P k esLoc esM tblL tblL esM.h hinv.habort_M hwinM hcorrM (hinv.hparty_id P) (hinv.hparty_tcur P).2 (hinv.hparty_base P) hany hvR_eq (Or.inl ⟨hvS_eq, rfl, rfl⟩)]
  exact ih (some stOut) { esLoc with g := esLoc.g.afterCorr P } { esM with g := esM.g.afterCorr P } { esM with g := esM.g.afterCorr P } {
    habort_loc := hinv.habort_loc, habort_M := hinv.habort_M, hwin_loc := hinv.hwin_loc, hwe := rfl
    herase := eraseSt_afterCorr hinv.herase P, hep_le := hinv.hep_le, hep_sends := hinv.hep_sends
    hphase1 := fun _ => ⟨hpl_after, rfl, hlf0, hsc0⟩, hphase2 := fun h => Bool.noConfusion h
    hparty_id := hinv.hparty_id, hparty_tcur := hinv.hparty_tcur, hparty_base := hinv.hparty_base
    htcur_le := fun Q => by have := hinv.htcur_le Q; change (esLoc.g.st Q).tcur + rem' ≤ q; omega
    hvR_gt := hinv.hvR_gt, hvS := hinv.hvS, hvR := hinv.hvR, hcache := hinv.hcache, hfuture := hinv.hfuture, hact := hinv.hact, hunalloc := hinv.hunalloc, htrans := hinv.htrans }

private theorem vRecvStep1_coupled_r71dc {phase1 : Bool} {rem : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CInv phase1 rem actEp esLoc esM esL winEp tblM tblL) (P : Party) (c : Fig8C Pt)
    (hbad : ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) = false) :
    ((vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (none, esLoc.h) ∧ ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (none, esM.h)) ∨
    ((vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (some none, esLoc.h) ∧ ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (some none, esM.h)) ∨
    ∃ s1Loc s1M,
      (vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (some (some s1Loc), esLoc.h) ∧
      (∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some s1M), esM.h)) ∧
      (s1Loc.id = P ∧ s1M.id = P) ∧ (s1Loc.tcur = max (esLoc.g.st P).tcur c.1.1 ∧ s1M.tcur = s1Loc.tcur) ∧
      (c.1.1 = (esLoc.g.st P).tcur + 1 → c.1.1 ≤ (esLoc.g.st P.other).tcur) ∧
      (s1M.γ = s1Loc.γ ∧ s1M.curCkaMsg = s1Loc.curCkaMsg ∧ s1M.root = s1Loc.root) ∧
      (s1Loc.vS = (esLoc.g.st P).vS ∧ s1M.vS = (esM.g.st P).vS) ∧
      (∀ t, s1Loc.tcur < t → s1Loc.vR t = none ∧ s1M.vR t = none) ∧
      (∀ t, t ≠ c.1.1 → s1Loc.vR t = (esLoc.g.st P).vR t ∧ s1M.vR t = (esM.g.st P).vR t) ∧
      (match s1Loc.vR c.1.1 with | none => s1M.vR c.1.1 = none | some rs => match actEp c.1.1 with | none => s1M.vR c.1.1 = some (.inl rs) | some (_, rsA) => rs = rsA ∧ s1M.vR c.1.1 = some (.inr (sIdxMain q tL c.1.1))) := by
  rcases hinv.hparty_id P with ⟨hidL, hidM⟩; have htcurM := (hinv.hparty_tcur P).2; rcases hinv.hparty_base P with ⟨hγM, hcurM, hrootM⟩
  rw [hidL, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbad; rcases hbad with ⟨hsends_c, hle_succ⟩
  have hP_other : Party.senderOf c.1.1 = P.other := by
    cases hPo : P.other.sendsIn c.1.1
    · rw [sendsIn_other, hsends_c] at hPo; cases hPo
    · exact (eq_senderOf_of_sendsIn hPo).symm
  have hP_recv : Party.receiverOf c.1.1 = P := by simp [Party.receiverOf, hP_other]
  unfold vRecvStep1; rw [htcurM]
  by_cases hnew : c.1.1 = (esLoc.g.st P).tcur + 1
  · simp only [hnew, ↓reduceIte]; cases hc2 : c.1.2 with
    | none => right; left; exact ⟨rfl, fun _ => rfl⟩
    | some Tn =>
      dsimp only [hooksLocalMainSlot, hooksFSMultiBucketAuth]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      have hbeq : (((esLoc.g.st P).tcur + 1 == healEpoch tL)) = decide ((esLoc.g.st P).tcur + 1 = healEpoch tL) := Bool.eq_iff_iff.mpr (by simp)
      rcases hinv.hcache ((esLoc.g.st P).tcur + 1) with ⟨hcL, hcM⟩ | ⟨_, hle_send, Tc, σc, kVal, hcL, hcM_match⟩
      · rw [hcL, hcM]; dsimp only
        by_cases hcond : (!(decide (qep + 1 < (esLoc.g.st P).tcur + 1)) && lastLeakGuessAdmissible (2 + 1) tL ((esLoc.g.st P).tcur + 1) && (tL.isSome && decide ((esLoc.g.st P).tcur + 1 = healEpoch tL))) = true
        · left; exact ⟨by simp only [hcond, ↓reduceIte, StateT.run_pure, pure_bind], fun _ => by simp only [hbeq, hcond, ↓reduceIte, StateT.run_pure, pure_bind]⟩
        · simp only [Bool.not_eq_true] at hcond; right; left; exact ⟨by simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind], fun _ => by simp only [hbeq, hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]⟩
      · rw [hcL]; by_cases htc : Tc = Tn
        · subst Tn; right; right
          have hmax : max (esLoc.g.st P).tcur ((esLoc.g.st P).tcur + 1) = (esLoc.g.st P).tcur + 1 := by omega
          have hle_other : (esLoc.g.st P).tcur + 1 ≤ (esLoc.g.st P.other).tcur := by rw [← hnew, hP_other] at hle_send; rw [← hnew]; exact hle_send
          have hvR_none := (hinv.hvR_gt P ((esLoc.g.st P).tcur + 1) (by omega)).1
          let t1 := (esLoc.g.st P).tcur + 1
          let s1Loc : LocVP Pt := { esLoc.g.st P with tcur := t1, γ := ((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1, root := σc, vR := Function.update (esLoc.g.st P).vR t1 (some ((fsN).initReceiver kVal)) }
          cases ha : actEp t1 with
          | none =>
            rw [ha] at hcM_match
            let s1M : SideVP Pt := { esM.g.st P with tcur := t1, γ := ((dhScheme Dh).receive (esM.g.st P).γ Tc).1, root := σc, vR := Function.update (esM.g.st P).vR t1 (some (.inl ((fsN).initReceiver kVal))) }
            refine ⟨s1Loc, s1M, by simp only [↓reduceIte, StateT.run_pure, pure_bind]; rfl, fun _ => by simp only [hcM_match, ↓reduceIte, StateT.run_pure, pure_bind]; rfl,
              ⟨hidL, hidM⟩, ⟨hmax.symm, rfl⟩, fun _ => hle_other, ⟨by simp [s1Loc, s1M, hγM], hcurM, rfl⟩, ⟨rfl, rfl⟩,
              fun t ht => by simp [s1Loc, s1M, show t ≠ t1 by dsimp [s1Loc, t1] at ht; omega, hinv.hvR_gt P t (by dsimp [s1Loc, t1] at ht; omega)],
              fun t hne => by simp [s1Loc, s1M, show t ≠ t1 by dsimp only [t1]; omega], by simp [s1Loc, s1M, t1, show actEp ((esLoc.g.st P).tcur + 1) = none from ha]⟩
          | some pair =>
            rw [ha] at hcM_match; rcases hcM_match with ⟨_, ⟨kDummy, hcM⟩, hrs_init⟩
            let s1M : SideVP Pt := { esM.g.st P with tcur := t1, γ := ((dhScheme Dh).receive (esM.g.st P).γ Tc).1, root := σc, vR := Function.update (esM.g.st P).vR t1 (some (.inr (sIdxMain q tL t1))) }
            refine ⟨s1Loc, s1M, by simp only [↓reduceIte, StateT.run_pure, pure_bind]; rfl, fun _ => by simp only [hcM, ↓reduceIte, StateT.run_pure, pure_bind]; rfl,
              ⟨hidL, hidM⟩, ⟨hmax.symm, rfl⟩, fun _ => hle_other, ⟨by simp [s1Loc, s1M, hγM], hcurM, rfl⟩, ⟨rfl, rfl⟩,
              fun t ht => by simp [s1Loc, s1M, show t ≠ t1 by dsimp [s1Loc, t1] at ht; omega, hinv.hvR_gt P t (by dsimp [s1Loc, t1] at ht; omega)],
              fun t hne => by simp [s1Loc, s1M, show t ≠ t1 by dsimp only [t1]; omega],
              by simp [s1Loc, s1M, show actEp ((esLoc.g.st P).tcur + 1) = some pair from ha, (hrs_init (by rw [← hnew, hP_recv, hnew]; exact hvR_none)).symm, t1]⟩
        · have hcM_ex : ∃ kM optIdx, esM.h.cache ((esLoc.g.st P).tcur + 1) = some (Tc, σc, kM, optIdx) := by
            cases ha : actEp ((esLoc.g.st P).tcur + 1) with
            | none => rw [ha] at hcM_match; exact ⟨kVal, none, hcM_match⟩
            | some p => rw [ha] at hcM_match; rcases hcM_match.2.1 with ⟨kD, hcM⟩; exact ⟨kD, some _, hcM⟩
          rcases hcM_ex with ⟨kM, optIdx, hcM⟩
          by_cases hcond : (!(decide (qep + 1 < (esLoc.g.st P).tcur + 1)) && lastLeakGuessAdmissible (2 + 1) tL ((esLoc.g.st P).tcur + 1) && (tL.isSome && decide ((esLoc.g.st P).tcur + 1 = healEpoch tL))) = true
          · left; exact ⟨by simp only [htc, ↓reduceIte, hcond, StateT.run_pure, pure_bind], fun _ => by simp only [hcM, htc, ↓reduceIte, hbeq, hcond, StateT.run_pure, pure_bind]⟩
          · simp only [Bool.not_eq_true] at hcond; right; left; exact ⟨by simp only [htc, ↓reduceIte, hcond, Bool.false_eq_true, StateT.run_pure, pure_bind], fun _ => by simp only [hcM, htc, ↓reduceIte, hbeq, hcond, Bool.false_eq_true, StateT.run_pure, pure_bind]⟩
  · simp only [hnew, ↓reduceIte]; right; right
    refine ⟨esLoc.g.st P, esM.g.st P, rfl, fun _ => rfl, ⟨hidL, hidM⟩, ⟨(Nat.max_eq_left (by omega)).symm, htcurM⟩, False.elim, ⟨hγM, hcurM, hrootM⟩, ⟨rfl, rfl⟩,
      fun t ht => hinv.hvR_gt P t ht, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    have hvRc := hinv.hvR P c.1.1; cases hvL_c : (esLoc.g.st P).vR c.1.1 with
    | none => rw [hvL_c] at hvRc; exact hvRc
    | some rs => rw [hvL_c] at hvRc; exact hvRc.2.2

private theorem commit_accept_coupled_r71dc {phase1 : Bool} {rem' : ℕ} {actEp actEp' : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL tblM' tblL' : ℕ → SessHSt Pt ℓ} {hM' : MultiHSt Pt}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM esL winEp tblM tblL) (P : Party) (c : Fig8C Pt) (idxOut : ℕ)
    (hsends_c : P.sendsIn c.1.1 = false) (hle_succ : c.1.1 ≤ (esLoc.g.st P).tcur + 1)
    (s1Loc : LocVP Pt) (s1M : SideVP Pt) (rsLoc' : RatchetReceiverState (BitVec 256) (BitVec 256)) (rsv' : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    (hs1_id : s1Loc.id = P ∧ s1M.id = P) (hs1_tcur : s1Loc.tcur = max (esLoc.g.st P).tcur c.1.1 ∧ s1M.tcur = s1Loc.tcur)
    (hs1_new : c.1.1 = (esLoc.g.st P).tcur + 1 → c.1.1 ≤ (esLoc.g.st P.other).tcur)
    (hs1_base : s1M.γ = s1Loc.γ ∧ s1M.curCkaMsg = s1Loc.curCkaMsg ∧ s1M.root = s1Loc.root)
    (hs1_vS : s1Loc.vS = (esLoc.g.st P).vS ∧ s1M.vS = (esM.g.st P).vS)
    (hs1_vR_gt : ∀ t, s1Loc.tcur < t → s1Loc.vR t = none ∧ s1M.vR t = none)
    (hs1_vR_ne : ∀ t, t ≠ c.1.1 → s1Loc.vR t = (esLoc.g.st P).vR t ∧ s1M.vR t = (esM.g.st P).vR t)
    (hrsv' : match actEp' c.1.1 with
      | none => actEp c.1.1 = none ∧ rsv' = .inl rsLoc'
      | some (ssA, rsA) => rsLoc' = rsA ∧ rsv' = .inr (sIdxMain q tL c.1.1) ∧ ∃ rs0, actEp c.1.1 = some (ssA, rs0))
    (hact_ne : ∀ t, t ≠ c.1.1 → actEp' t = actEp t)
    (hhM_base : hM'.cache = esM.h.cache ∧ hM'.fTable = esM.h.fTable ∧ hM'.sessions = esM.h.sessions ∧ hM'.lfWin = esM.h.lfWin)
    (hact' : ∀ t0 ss0 rs0, actEp' t0 = some (ss0, rs0) →
      let sIdx := sIdxMain q tL t0; let bk' := (hM'.book sIdx).getD {}
      ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ss0 rs0 bk' (tblM' sIdx) (tblL' sIdx) ∧ (phase1 = true → bk'.sCorr = false) ∧
      bk'.fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      bk'.fsTrans = (((esLoc.g.accept P { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') } ⟨P.other, c.1.1, idxOut⟩).trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))))
    (hun' : ∀ sIdx, sIdx < mSessMain q qep tL → (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx → actEp' t0 = none) →
      hM'.book sIdx = esM.h.book sIdx ∧ tblM' sIdx = tblM sIdx ∧ (phase1 = true → tblL' sIdx = tblL sIdx)) :
    let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
    let stLoc' := { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }
    let stM' := { s1M with vR := Function.update s1M.vR c.1.1 (some rsv') }
    CInv phase1 rem' actEp' { esLoc with g := esLoc.g.accept P stLoc' pos } { esM with g := esM.g.accept P stM' pos, h := hM' }
      (if phase1 then { esM with g := esM.g.accept P stM' pos, h := hM' } else esL) none tblM' tblL' := by
  intro pos stLoc' stM'
  have hep_P : esLoc.g.epoch P = (esLoc.g.st P).tcur := ((hinv.hparty_tcur P).1).symm
  have hep_Po : esLoc.g.epoch P.other = (esLoc.g.st P.other).tcur := ((hinv.hparty_tcur P.other).1).symm
  have htcur_mono : ∀ Q, (esLoc.g.st Q).tcur ≤ ((esLoc.g.accept P stLoc' pos).st Q).tcur := fun Q => by
    dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
    · subst Q; simp [stLoc', hs1_tcur.1]
    · simp [hQ]
  have ha_iff : ∀ t0, (actEp' t0 = none) ↔ (actEp t0 = none) := fun t0 => by
    by_cases ht : t0 = c.1.1
    · subst t0; cases ha' : actEp' c.1.1 with
      | none => rw [ha'] at hrsv'; simp [hrsv'.1]
      | some p => rw [ha'] at hrsv'; rcases hrsv'.2.2 with ⟨_, ha0⟩; simp [ha0]
    · rw [hact_ne t0 ht]
  refine {
    habort_loc := hinv.habort_loc, habort_M := hinv.habort_M, hwin_loc := hinv.hwin_loc, hwe := rfl
    herase := by have h := hinv.herase; rcases esM with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _, _⟩; rcases esLoc with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _, _⟩; dsimp only [eraseSt] at h; injection h; subst_vars; rfl
    hep_le := fun Q => by
      dsimp only [GameState.accept, GameState.delete, pos]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, Function.update_of_ne (Party.other_ne P)]
        by_cases hnew : c.1.1 = (esLoc.g.st P).tcur + 1
        · have := hs1_new hnew; have := hinv.hep_le P; omega
        · rw [Nat.max_eq_left (by omega)]; exact hinv.hep_le P
      · have hQo : Q.other = P := by cases Q <;> cases P <;> simp_all
        simp only [Function.update_of_ne hQ, hQo, Function.update_self]; have hleQ := hinv.hep_le Q; rw [hQo] at hleQ; omega
    hep_sends := fun Q hlt => by
      dsimp only [GameState.accept, GameState.delete, pos] at hlt ⊢; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, Function.update_of_ne (Party.other_ne P)] at hlt ⊢
        by_cases hnew : c.1.1 = (esLoc.g.st P).tcur + 1
        · have := hs1_new hnew; omega
        · rw [Nat.max_eq_left (by omega)] at hlt ⊢; exact hinv.hep_sends P hlt
      · have hQo : Q.other = P := by cases Q <;> cases P <;> simp_all
        simp only [Function.update_of_ne hQ, hQo, Function.update_self] at hlt ⊢; exact hinv.hep_sends Q (by rw [hQo]; omega)
    hphase1 := fun hp1 => by
      rcases hinv.hphase1 hp1 with ⟨hpl0, _, hlf0, _⟩
      refine ⟨hpl0, by simp [hp1], by rw [hhM_base.2.2.2, hlf0], fun t0 ha => ?_⟩
      cases ha' : actEp' t0 with | none => exact absurd ha' ha | some p => exact (hact' t0 p.1 p.2 ha').2.1 hp1
    hphase2 := fun hp2 => let ⟨cur, htL_cur, hlt_cur, hle_cur⟩ := hinv.hphase2 hp2; ⟨cur, htL_cur, hlt_cur, fun t0 ha => hle_cur t0 (fun hn => ha ((ha_iff t0).mpr hn))⟩
    hparty_id := fun Q => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp [stLoc', stM', hs1_id.1, hs1_id.2]
      · simp [hQ, hinv.hparty_id Q]
    hparty_tcur := fun Q => by
      dsimp only [GameState.accept, GameState.delete, pos]; by_cases hQ : Q = P
      · subst Q; simp [stLoc', stM', hs1_tcur.1, hs1_tcur.2, hep_P]
      · simp [hQ, hinv.hparty_tcur Q]
    hparty_base := fun Q => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp [stLoc', stM', hs1_base.1, hs1_base.2.1, hs1_base.2.2]
      · simp [hQ, hinv.hparty_base Q]
    htcur_le := fun Q => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', hs1_tcur.1]; have := hinv.htcur_le P; omega
      · simp only [Function.update_of_ne hQ]; have := hinv.htcur_le Q; omega
    hvR_gt := fun Q t ht => by
      dsimp only [GameState.accept, GameState.delete] at ht ⊢; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', stM'] at ht ⊢; simp [show t ≠ c.1.1 by rw [hs1_tcur.1] at ht; omega, hs1_vR_gt t ht]
      · simp only [Function.update_of_ne hQ] at ht ⊢; exact hinv.hvR_gt Q t ht
    hvS := fun Q => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', stM', hs1_vS.1, hs1_vS.2, hs1_tcur.1]
        have hvSP := hinv.hvS P; cases hvL : (esLoc.g.st P).vS with
        | none =>
          rw [hvL] at hvSP; refine ⟨hvSP.1, ?_⟩
          by_cases hnew : c.1.1 ≤ (esLoc.g.st P).tcur
          · rw [Nat.max_eq_left hnew]; exact hvSP.2
          · rw [show max (esLoc.g.st P).tcur c.1.1 = c.1.1 by omega]; exact hsends_c
        | some ss =>
          rw [hvL] at hvSP; rcases hvSP with ⟨ts, hts, hsends_ts, hts_eq, hvSP⟩
          have hts_ne : ts ≠ c.1.1 := fun heq => by rw [heq, hsends_c] at hsends_ts; cases hsends_ts
          refine ⟨ts, by omega, hsends_ts, fun hs_max => ?_, by rw [hact_ne ts hts_ne]; exact hvSP⟩
          by_cases hnew : c.1.1 ≤ (esLoc.g.st P).tcur
          · rw [Nat.max_eq_left hnew] at hs_max ⊢; exact hts_eq hs_max
          · rw [show max (esLoc.g.st P).tcur c.1.1 = c.1.1 by omega, hsends_c] at hs_max; cases hs_max
      · simp only [Function.update_of_ne hQ]; have hvSQ := hinv.hvS Q; cases hvL : (esLoc.g.st Q).vS with
        | none => rw [hvL] at hvSQ; exact hvSQ
        | some ss =>
          rw [hvL] at hvSQ; rcases hvSQ with ⟨ts, hts, hsends_ts, hts_eq, hvSQ⟩
          by_cases hts_c : ts = c.1.1
          · subst ts; refine ⟨c.1.1, hts, hsends_ts, hts_eq, ?_⟩
            cases ha' : actEp' c.1.1 with
            | none => rw [ha'] at hrsv'; rw [hrsv'.1] at hvSQ; exact hvSQ
            | some p => rw [ha'] at hrsv'; rcases hrsv'.2.2 with ⟨_, ha0⟩; rw [ha0] at hvSQ; exact hvSQ
          · exact ⟨ts, hts, hsends_ts, hts_eq, by rw [hact_ne ts hts_c]; exact hvSQ⟩
    hvR := fun Q t => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', stM']; by_cases ht : t = c.1.1
        · subst t; simp only [Function.update_self, hs1_tcur.1]; refine ⟨hsends_c, Nat.le_max_right _ _, ?_⟩
          cases ha' : actEp' c.1.1 with | none => rw [ha'] at hrsv'; exact congrArg some hrsv'.2 | some p => rw [ha'] at hrsv'; exact ⟨hrsv'.1, congrArg some hrsv'.2.1⟩
        · simp only [Function.update_of_ne ht, hs1_vR_ne t ht, hs1_tcur.1, hact_ne t ht]
          have hvRt := hinv.hvR P t; cases hvL_t : (esLoc.g.st P).vR t with | none => rw [hvL_t] at hvRt; exact hvRt | some rs => rw [hvL_t] at hvRt; exact ⟨hvRt.1, hvRt.2.1.trans (Nat.le_max_left _ _), hvRt.2.2⟩
      · simp only [Function.update_of_ne hQ]; have hvRt := hinv.hvR Q t; cases hvL_t : (esLoc.g.st Q).vR t with
        | none => rw [hvL_t] at hvRt; exact hvRt
        | some rs =>
          rw [hvL_t] at hvRt; have hQ_other : Q = P.other := by cases Q <;> cases P <;> simp_all
          rw [hact_ne t (fun heq => by rw [heq, hQ_other, sendsIn_other, hsends_c] at hvRt; exact Bool.noConfusion hvRt.1)]; exact hvRt
    hcache := fun t => by
      rw [hhM_base.1]; rcases hinv.hcache t with ⟨hcL, hcM⟩ | ⟨ht1, ht_le, Tc, σc, kVal, hcL, hcM_m⟩
      · exact Or.inl ⟨hcL, hcM⟩
      · right; refine ⟨ht1, ht_le.trans (htcur_mono _), Tc, σc, kVal, hcL, ?_⟩
        by_cases ht : t = c.1.1
        · subst t
          have hrecv : Party.receiverOf c.1.1 = P := by
            cases hPo : P.other.sendsIn c.1.1
            · rw [sendsIn_other, hsends_c] at hPo; cases hPo
            · simp [Party.receiverOf, ← eq_senderOf_of_sendsIn hPo]
          cases ha' : actEp' c.1.1 with
          | none => rw [ha'] at hrsv'; rw [hrsv'.1] at hcM_m; exact hcM_m
          | some p => rw [ha'] at hrsv'; rcases hrsv'.2.2 with ⟨_, ha0⟩; rw [ha0] at hcM_m; exact ⟨hcM_m.1, hcM_m.2.1, fun hnone => by dsimp only [GameState.accept, GameState.delete] at hnone; rw [hrecv] at hnone; simp [stLoc'] at hnone⟩
        · rw [hact_ne t ht]; cases ha : actEp t with
          | none => rw [ha] at hcM_m; exact hcM_m
          | some p =>
            rw [ha] at hcM_m; refine ⟨hcM_m.1, hcM_m.2.1, fun hnone => hcM_m.2.2 ?_⟩
            dsimp only [GameState.accept, GameState.delete] at hnone
            by_cases hR : Party.receiverOf t = P
            · rw [hR] at hnone ⊢; simpa [stLoc', ht, (hs1_vR_ne t ht).1] using hnone
            · simpa [hR] using hnone
    hfuture := fun t ht => let ⟨ha0, hcL, hcM, hfL, hfM, hsM⟩ := hinv.hfuture t (lt_of_le_of_lt (htcur_mono _) ht)
      ⟨(ha_iff t).mpr ha0, hcL, by rw [hhM_base.1, hcM], hfL, by rw [hhM_base.2.1, hfM], by rw [hhM_base.2.2.1, hsM]⟩
    hact := fun t0 ss0 rs0 ha' => by
      have ha_ex : ∃ rs_old, actEp t0 = some (ss0, rs_old) := by
        by_cases ht : t0 = c.1.1
        · subst t0; rw [ha'] at hrsv'; exact hrsv'.2.2
        · rw [hact_ne t0 ht] at ha'; exact ⟨rs0, ha'⟩
      rcases ha_ex with ⟨rs_old, ha0⟩; rcases hinv.hact t0 ss0 rs_old ha0 with ⟨hh1, hh2, hh3, hh4, _, hh6, _⟩; rcases hact' t0 ss0 rs0 ha' with ⟨ha_inv, _, hcnt, htr⟩
      exact ⟨hh1, hh2, hh3, hh4.trans (htcur_mono _), ha_inv, fun ht_eq => (hh6 (by have := htcur_mono (Party.senderOf t0); dsimp only at ht_eq; omega)).trans hcnt.symm, htr⟩
    hunalloc := fun sIdx hlt hun => let ⟨hu1, hu2, hu3, hu4⟩ := hinv.hunalloc sIdx hlt (fun t0 h1 h2 => (ha_iff t0).mp (hun t0 h1 h2)); let ⟨hb_eq, htm_eq, htl_eq⟩ := hun' sIdx hlt hun
      ⟨hu1, hb_eq.trans hu2, htm_eq.trans hu3, fun hp1 => (htl_eq hp1).trans (hu4 hp1)⟩
    htrans := fun r hr => by dsimp only [GameState.accept, GameState.delete] at hr; rw [List.mem_filter] at hr; let ⟨h1, h2, h3⟩ := hinv.htrans r hr.1; exact ⟨h1, h2, h3.trans (htcur_mono _)⟩ }

private theorem deliverE_coupled_r71dc (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    {phase1 : Bool} {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM esL winEp tblM tblL) (P : Party) (c : Fig8C Pt) :
    ∃ out actEp' esLoc' esM' tblM' tblL',
      (deliverE hkLocN (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc') ∧
      (simulateQ (pubIN false) ((deliverE (hkMN false) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run (fun _ => false, tblM) = pure ((out, esM'), (fun _ => false, tblM')) ∧
      (phase1 = true → (simulateQ (pubIN true) ((deliverE (hkMN true) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esL)).run (fun _ => false, tblL) = pure ((out, esM'), (fun _ => false, tblL'))) ∧
      (((esLoc'.abort || esLoc'.g.win) = true ∧ esM'.abort = esLoc'.abort ∧ eraseSt esM'.g = eraseSt esLoc'.g) ∨
        CInv phase1 rem' actEp' esLoc' esM' (if phase1 then esM' else esL) none tblM' tblL') := by
  have hℓ' : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  have hinT_eq : esM.g.inTransit P.other c = esLoc.g.inTransit P.other c := by simp [GameState.inTransit, eraseSt_trans hinv.herase]
  have hchall_eq : esM.g.chall = esLoc.g.chall := eraseSt_chall hinv.herase
  have hinv_rem' : CInv phase1 rem' actEp esLoc esM (if phase1 then esM else esL) none tblM tblL :=
    { hinv with hwe := rfl, htcur_le := fun Q => by have := hinv.htcur_le Q; omega
                hphase1 := fun hp1 => let ⟨h1, _, h3, h4⟩ := hinv.hphase1 hp1; ⟨h1, by simp [hp1], h3, h4⟩ }
  have hesL_eq : phase1 = true → esL = esM := fun hp1 => (hinv.hphase1 hp1).2.1
  have hesLoc_eta : ({ g := esLoc.g, h := esLoc.h } : LocESt Pt ℓ) = esLoc := by cases esLoc; simpa using hinv.habort_loc.symm
  have hesM_eta : ({ g := esM.g, h := esM.h } : SideESt Pt ℓ) = esM := by cases esM; simpa using hinv.habort_M.symm
  let simM {α : Type} (la : Bool) (x : OracleComp _ α) (tbl : ℕ → SessHSt Pt ℓ) := (simulateQ (pubIN la) x).run (fun _ => false, tbl)
  have hKeep : ∀ out, (deliverE hkLocN (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc) →
      (∀ la tbl, simM la ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((out, esM), (fun _ => false, tbl))) →
      ∃ out actEp' esLoc' esM' tblM' tblL',
        (deliverE hkLocN (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc') ∧
        (simulateQ (pubIN false) ((deliverE (hkMN false) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run (fun _ => false, tblM) = pure ((out, esM'), (fun _ => false, tblM')) ∧
        (phase1 = true → (simulateQ (pubIN true) ((deliverE (hkMN true) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esL)).run (fun _ => false, tblL) = pure ((out, esM'), (fun _ => false, tblL'))) ∧
        (((esLoc'.abort || esLoc'.g.win) = true ∧ esM'.abort = esLoc'.abort ∧ eraseSt esM'.g = eraseSt esLoc'.g) ∨
          CInv phase1 rem' actEp' esLoc' esM' (if phase1 then esM' else esL) none tblM' tblL') :=
    fun out hL hM => ⟨out, actEp, esLoc, esM, tblM, tblL, hL, hM false tblM, fun hp1 => by rw [hesL_eq hp1]; exact hM true tblL, Or.inr hinv_rem'⟩
  cases hinT : esLoc.g.inTransit P.other c with
  | none =>
    exact hKeep none (by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, StateT.run_pure])
      (fun la tbl => by dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, StateT.run_pure, simulateQ_pure])
  | some r =>
    have hr_pred := List.find?_some hinT; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
    rcases hr_pred with ⟨hr_sender, hr_ct⟩; rcases hinv.htrans r (List.mem_of_find?_eq_some hinT) with ⟨hr_ep, _, _⟩
    have hr_pos : r.pos = ⟨P.other, c.1.1, r.pos.idx⟩ := by
      have hep' : r.pos.epoch = c.1.1 := hr_ep.trans (by rw [hr_ct])
      rcases r with ⟨⟨_, _, _⟩, _, _⟩; dsimp only at hr_sender hep' ⊢; subst hr_sender hep'; rfl
    by_cases hbad : ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) = true
    · have hbadM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = true := by simp only [(hinv.hparty_id P).1, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2] at hbad ⊢; exact hbad
      exact hKeep (some .rejected)
        (by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, StateT.run_pure, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, hesLoc_eta])
        (fun la tbl => by dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, StateT.run_pure, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, simulateQ_pure, hesM_eta])
    · simp only [Bool.not_eq_true] at hbad
      have hbadM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false := by simp only [(hinv.hparty_id P).1, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2] at hbad ⊢; exact hbad
      have hbad0 := hbad; rw [(hinv.hparty_id P).1, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbad0; rcases hbad0 with ⟨hsends_c, hle_succ⟩
      rcases vRecvStep1_coupled_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs hinv P c hbad with
        ⟨hs1L, hs1M⟩ | ⟨hs1L, hs1M⟩ | ⟨s1Loc, s1M, hs1L, hs1M, hid, htcur, hnew, hbase, hvS, hvR_gt, hvR_ne, hvRc⟩
      · have hM : ∀ la tbl, simM la ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((none, { esM with abort := true }), (fun _ => false, tbl)) := fun la tbl => by
          dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, StateT.run_pure, abortE, StateT.run_modify, simulateQ_pure]
        exact ⟨none, actEp, { esLoc with abort := true }, { esM with abort := true }, tblM, tblL,
          by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, StateT.run_pure, abortE, StateT.run_modify],
          hM false tblM, fun hp1 => by rw [hesL_eq hp1]; exact hM true tblL, Or.inl ⟨rfl, rfl, hinv.herase⟩⟩
      · exact hKeep (some .rejected)
          (by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, StateT.run_pure, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, hesLoc_eta])
          (fun la tbl => by dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, StateT.run_pure, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, simulateQ_pure, hesM_eta])
      · cases hvL_c : s1Loc.vR c.1.1 with
        | none =>
          rw [hvL_c] at hvRc
          exact hKeep (some .rejected)
            (by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c, StateT.run_pure, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, hesLoc_eta])
            (fun la tbl => by dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc, StateT.run_pure, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, simulateQ_pure, hesM_eta])
        | some rsLoc =>
          rw [hvL_c] at hvRc; cases ha : actEp c.1.1 with
          | none =>
            rw [ha] at hvRc; cases hrec : (fsN).receive rsLoc c.1 c.2 with
            | none =>
              exact hKeep (some .rejected)
                (by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec, StateT.run_pure, pure_bind, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hesLoc_eta])
                (fun la tbl => by dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]; dsimp only [hooksFSMultiBucketAuth]; simp only [hrec, Option.map_none, StateT.run_pure, pure_bind, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, hesM_eta])
            | some rim =>
              rcases rim with ⟨rsLoc', idxOut, pmOut⟩
              let stLoc' := { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }; let stM' := { s1M with vR := Function.update s1M.vR c.1.1 (some (.inl rsLoc')) }
              let out := some (RecvResult.accepted c.1.1 idxOut (if esLoc.g.chall.contains r.pos then none else some pmOut))
              have hM : ∀ la tbl, simM la ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((out, { esM with g := esM.g.accept P stM' r.pos }), (fun _ => false, tbl)) := fun la tbl => by
                dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]
                dsimp only [hooksFSMultiBucketAuth, commitE]; simp only [hrec, Option.map_some, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, run_liftH_r71dc, bind_assoc, accept_update_idem_r71dc, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hchall_eq, stM', out, simulateQ_pure]
              refine ⟨out, actEp, { esLoc with g := esLoc.g.accept P stLoc' r.pos }, { esM with g := esM.g.accept P stM' r.pos }, tblM, tblL, ?_, hM false tblM, fun hp1 => by rw [hesL_eq hp1]; exact hM true tblL, Or.inr ?_⟩
              · dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]
                dsimp only [hooksLocalMainSlot, commitE]; simp only [hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, run_liftH_r71dc, bind_assoc, accept_update_idem_r71dc, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, stLoc', out]
              · rw [hr_pos]; exact commit_accept_coupled_r71dc C encT idOf ℓ q qep tL par ks bs hinv P c r.pos.idx hsends_c hle_succ s1Loc s1M rsLoc' (.inl rsLoc') hid htcur hnew hbase hvS hvR_gt hvR_ne
                  (by rw [ha]; exact ⟨rfl, rfl⟩) (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩
                  (fun t0 ss0 rs0 ha0 => by
                    rcases hinv.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, ha_inv, _, htr⟩
                    have hne_ep : c.1.1 ≠ t0 := fun heq => by subst heq; rw [ha] at ha0; cases ha0
                    exact ⟨ha_inv, fun hp1 => (hinv.hphase1 hp1).2.2.2 t0 (by simp [ha0]), rfl, by dsimp only [GameState.accept, GameState.delete]; rw [hfilt_ne_r71inj esLoc.g.trans P c.1.1 r.pos.idx t0 hne_ep]; exact htr⟩)
                  (fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)
          | some pair =>
            rcases pair with ⟨ssA, rsA⟩; rw [ha] at hvRc; rcases hvRc with ⟨rfl, hvRc⟩
            let sIdx := sIdxMain q tL c.1.1; let bk := (esM.h.book sIdx).getD {}
            rcases hinv.hact c.1.1 ssA rsLoc ha with ⟨hh1, _, _, _, ha_inv, _, htr_bk⟩
            have hP_other : P.other = Party.senderOf c.1.1 := by
              cases hPo : P.other.sendsIn c.1.1
              · rw [sendsIn_other, hsends_c] at hPo; cases hPo
              · exact eq_senderOf_of_sendsIn hPo
            have hmatch : bk.fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some (r.pos.idx, r.ct.1, r.ct.2) := by
              dsimp only [bk]; rw [htr_bk, find_filter_map_trans_r71dc esLoc.g.trans P (c.1, c.2) hP_other (fun r' hr' => ⟨(hinv.htrans r' hr').1, (hinv.htrans r' hr').2.1⟩)]
              change (esLoc.g.inTransit P.other c).map _ = _; rw [hinT]; rfl
            rcases activeSessInv_deliver C hD _root_.CryptoVerification.LibsignalSession.signalRoundTripShort_proto ℓ hℓ' encT idOf ha_inv c.1 c.2 hmatch with ⟨p, hpub, hdeliv⟩
            have hmatch_unf : ((esM.h.book (sIdxMain q tL c.1.1)).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some (r.pos.idx, r.ct.1, r.ct.2) := hmatch
            cases hrec : (fsN).receive rsLoc c.1 c.2 with
            | none =>
              rw [hrec] at hdeliv; rcases hdeliv with ⟨sM', sL', hdM, hdL, ha_inv'⟩
              let tblM' := Function.update tblM sIdx sM'; let tblL' := Function.update tblL sIdx sL'
              have hM : ∀ la tbl s', (_root_.CryptoGames.FSAEAD.Thm5.deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la) (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) none ((c.1, p), (c.2.1, c.2.2))).run (tbl sIdx) = pure (some .rejected, s') →
                  simM la ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((some .rejected, esM), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hdS => by
                dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]
                dsimp only [hooksFSMultiBucketAuth]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, pure_bind, sIdx, bk, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.not_true, simulateQ_bind, bind_assoc]
                rw [liftFS_deliver_some_run C encT idOf ℓ la (sIdxMain q tL c.1.1) c.1 c.2 p hpub esM.h tbl hdS]
                simp only [pure_bind, Option.map_some, withPub, StateT.run_pure, simulateQ_pure, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sIdx, hesM_eta]
              refine ⟨some .rejected, actEp, esLoc, esM, tblM', tblL',
                by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec, StateT.run_pure, pure_bind, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hesLoc_eta],
                hM false tblM sM' hdM, fun hp1 => by rw [hesL_eq hp1]; exact hM true tblL sL' (hdL hp1), Or.inr { hinv_rem' with
                  hact := fun t0 ss0 rs0 ha0 => by
                    by_cases ht : t0 = c.1.1
                    · subst t0; rw [ha] at ha0; cases ha0; rcases hinv.hact c.1.1 ssA rsLoc ha with ⟨h1, h2, h3, h4, _, h6, h7⟩; exact ⟨h1, h2, h3, h4, by simpa [tblM', tblL', sIdx, bk] using ha_inv', h6, h7⟩
                    · have hne : sIdxMain q tL t0 ≠ sIdx := fun heq => ht (sIdxMain_inj q tL (hinv.hact t0 ss0 rs0 ha0).1 hh1 heq); simpa [tblM', tblL', hne] using hinv.hact t0 ss0 rs0 ha0
                  hunalloc := fun sIdx' hlt hun => by
                    have hne : sIdx' ≠ sIdx := fun heq => by subst heq; have := hun c.1.1 hh1 rfl; rw [ha] at this; cases this
                    rcases hinv.hunalloc sIdx' hlt hun with ⟨hu1, hu2, hu3, hu4⟩; exact ⟨hu1, hu2, by simp [tblM', hne, hu3], fun hp1 => by simp [tblL', hne, hu4 hp1]⟩ }⟩
            | some rim =>
              rcases rim with ⟨rsLoc', idxOut, pmOut⟩; rw [hrec] at hdeliv; rcases hdeliv with ⟨hidx_eq, sM', sL', hdM, hdL, hpm1, ha_inv'⟩
              change r.pos.idx = idxOut at hidx_eq; have hpm_eq : (p, pmOut.2) = pmOut := by cases pmOut; dsimp only at hpm1; subst hpm1; rfl
              let bk' : FSMultiBook Pt Ct := { bk with fsTrans := bk.fsTrans.filter (·.1 != r.pos.idx) }
              let hM' : MultiHSt Pt := { esM.h with book := Function.update esM.h.book sIdx (some bk') }
              let stLoc' := { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }; let stM' := { s1M with vR := Function.update s1M.vR c.1.1 (some (.inr sIdx)) }
              let actEp' := Function.update actEp c.1.1 (some (ssA, rsLoc')); let tblM' := Function.update tblM sIdx sM'; let tblL' := Function.update tblL sIdx sL'
              let out := some (RecvResult.accepted c.1.1 idxOut (if esLoc.g.chall.contains r.pos then none else some pmOut))
              have hM : ∀ la tbl s', (_root_.CryptoGames.FSAEAD.Thm5.deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la) (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) none ((c.1, p), (c.2.1, c.2.2))).run (tbl sIdx) = pure (some (.accepted idxOut pmOut.2), s') →
                  simM la ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((out, { esM with g := esM.g.accept P stM' r.pos, h := hM' }), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hdS => by
                dsimp only [simM, deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT_eq, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]
                dsimp only [hooksFSMultiBucketAuth, commitE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, pure_bind, sIdx, bk, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.not_true, simulateQ_bind, bind_assoc]
                rw [liftFS_deliver_some_run C encT idOf ℓ la (sIdxMain q tL c.1.1) c.1 c.2 p hpub esM.h tbl hdS]
                cases la <;> simp only [pure_bind, Option.map_some, withPub, hpm_eq, hidx_eq, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, run_liftH_r71dc, bind_assoc, Option.isNone_some, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.getD_some, accept_update_idem_r71dc, bucketAuthCfg_deliverWin_r71dc, hchall_eq, hM', bk', stM', out, sIdx, bk]
              refine ⟨out, actEp', { esLoc with g := esLoc.g.accept P stLoc' r.pos }, { esM with g := esM.g.accept P stM' r.pos, h := hM' }, tblM', tblL',
                by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot, commitE]; simp only [hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, run_liftH_r71dc, bind_assoc, accept_update_idem_r71dc, bucketAuthCfg_deliverWin_r71dc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, stLoc', out],
                hM false tblM sM' hdM, fun hp1 => by rw [hesL_eq hp1]; exact hM true tblL sL' (hdL hp1), Or.inr ?_⟩
              rw [hr_pos]; exact commit_accept_coupled_r71dc C encT idOf ℓ q qep tL par ks bs hinv P c r.pos.idx hsends_c hle_succ s1Loc s1M rsLoc' (.inr sIdx) hid htcur hnew hbase hvS hvR_gt hvR_ne
                (by simp [actEp', sIdx, ha]) (fun t ht => by simp [actEp', ht]) ⟨rfl, rfl, rfl, rfl⟩
                (fun t0 ss0 rs0 ha0 => by
                  by_cases ht : t0 = c.1.1
                  · subst t0; simp only [actEp', Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha0; rcases ha0 with ⟨rfl, rfl⟩
                    have hfilt_eq := hfilt_accept_r71inj esLoc.g.trans P c.1.1 r.pos.idx hP_other (fun r' hr' => (hinv.htrans r' hr').2.1) htr_bk
                    exact ⟨by simpa [hM', bk', tblM', tblL', sIdx, bk] using ha_inv', fun hp1 => by simp [hM', bk', sIdx, bk, (hinv.hphase1 hp1).2.2.2 c.1.1 (by simp [ha])], by simp [hM', bk', sIdx, bk], by simpa [hM', bk', sIdx, GameState.accept, GameState.delete] using hfilt_eq.symm⟩
                  · simp only [actEp', Function.update_of_ne ht] at ha0; have hne : sIdxMain q tL t0 ≠ sIdx := fun heq => ht (sIdxMain_inj q tL (hinv.hact t0 ss0 rs0 ha0).1 hh1 heq)
                    rcases hinv.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, ha0_inv, _, htr0⟩
                    exact ⟨by simpa [hM', tblM', tblL', hne] using ha0_inv, fun hp1 => by simp [hM', hne, (hinv.hphase1 hp1).2.2.2 t0 (by simp [ha0])], by simp [hM', hne], by simp only [hM', Function.update_of_ne hne, GameState.accept, GameState.delete, hfilt_ne_r71inj esLoc.g.trans P c.1.1 r.pos.idx t0 (Ne.symm ht), htr0]⟩)
                (fun sIdx' hlt hun => by
                  have hne : sIdx' ≠ sIdx := fun heq => by subst heq; have := hun c.1.1 hh1 rfl; simp [actEp'] at this
                  exact ⟨by simp [hM', hne], by simp [tblM', hne], fun _ => by simp [tblL', hne]⟩)

private theorem runLocCont_deliver_step_r71dc (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) {esLoc esLoc' : LocESt Pt ℓ} {out}
    (hdel : (deliverE hkLocN (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc')) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esLoc none = rLoc (k out) esLoc' none := by
  unfold runLocCont; rw [simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, hdel, StateT.run_set, StateT.run_pure, simulateQ_pure]

private theorem runSideCont_deliver_step_r71dc (la : Bool) (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) {esS esS' : SideESt Pt ℓ} {tbl tbl' : ℕ → SessHSt Pt ℓ} {out}
    (hdel : (simulateQ (pubIN la) ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esS)).run (fun _ => false, tbl) = pure ((out, esS'), (fun _ => false, tbl'))) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esS none tbl = rSide la (k out) esS' none tbl' := by
  unfold runSideCont runSideContSt_r71tx; rw [simulateQ_bind, simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, bind_assoc]; rw [hdel]; simp only [pure_bind, StateT.run_set, StateT.run_pure, simulateQ_pure]

private theorem step_deliver_leOne_r71dc (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ)
    (hinv : CInv false (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (ih : ∀ u actEp' esLoc' esM' tblM', CInv false rem' actEp' esLoc' esM' esM' none tblM' tblM' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM')) :
    LeOne (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esM winEp tblM) := by
  obtain rfl := hinv.hwe
  rcases deliverE_coupled_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs hD hℓ hinv P c with ⟨out, actEp', esLoc', esM', tblM', _, hdelLoc, hdelM, _, hpost⟩
  rw [runLocCont_deliver_step_r71dc C Dh encPt encT idOf ℓ q qep tL par ks P c k hdelLoc, runSideCont_deliver_step_r71dc C Dh encPt encT idOf ℓ q qep tL par false P c k hdelM]
  rcases hpost with ⟨hhalt, hab, her⟩ | hinv'
  · exact halted_exit_leOne_r71dc C Dh encPt encT idOf ℓ q qep tL par ks (k out) esLoc' esM' none tblM' hhalt hab her
  · exact ih out actEp' esLoc' esM' tblM' hinv'.swap_false

private theorem step_deliver_leAdd_r71dc (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ)
    (hinv : CInv true (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (ih : ∀ u actEp' esLoc' esM' esL' tblM' tblL', CInv true rem' actEp' esLoc' esM' esL' none tblM' tblL' → LeAdd (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') (rSide true (k u) esL' none tblL')) :
    LeAdd (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esM winEp tblM)
      (rSide true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esL winEp tblL) := by
  obtain rfl := hinv.hwe
  rcases deliverE_coupled_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs hD hℓ hinv P c with ⟨out, actEp', esLoc', esM', tblM', tblL', hdelLoc, hdelM, hdelL, hpost⟩
  rw [runLocCont_deliver_step_r71dc C Dh encPt encT idOf ℓ q qep tL par ks P c k hdelLoc,
      runSideCont_deliver_step_r71dc C Dh encPt encT idOf ℓ q qep tL par false P c k hdelM,
      runSideCont_deliver_step_r71dc C Dh encPt encT idOf ℓ q qep tL par true P c k (hdelL rfl)]
  rcases hpost with ⟨hhalt, hab, her⟩ | hinv'
  · exact leAdd_of_le_main (halted_exit_leOne_r71dc C Dh encPt encT idOf ℓ q qep tL par ks (k out) esLoc' esM' none tblM' hhalt hab her)
  · exact ih out actEp' esLoc' esM' esM' tblM' tblL' hinv'

/-! ### Inject Helpers -/

private theorem injectE_coupled_r71inj {phase1 : Bool} {rem' : ℕ} {actEp : ActMap}
    {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM esL winEp tblM tblL) (P : Party) (c : Fig8C Pt) :
    (phase1 = true ∧ ∃ hL' tblL',
      (simulateQ (pubIN true) ((injectE (hkMN true) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esL)).run (fun _ => false, tblL) =
        pure ((none, { esM with h := hL', abort := true }), (fun _ => false, tblL')) ∧ hL'.lfWin = true) ∨
    (∃ out actEp' esLoc' esM' tblM' tblL',
      (injectE hkLocN 3 qep (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc') ∧
      (simulateQ (pubIN false) ((injectE (hkMN false) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run (fun _ => false, tblM) = pure ((out, esM'), (fun _ => false, tblM')) ∧
      esM'.g.win = esLoc'.g.win ∧
      (((esLoc'.abort || esLoc'.g.win) = true ∧ esM'.abort = esLoc'.abort ∧ eraseSt esM'.g = eraseSt esLoc'.g) ∨
        (esLoc'.g.win = false ∧
          (phase1 = true → (simulateQ (pubIN true) ((injectE (hkMN true) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esL)).run (fun _ => false, tblL) = pure ((out, esM'), (fun _ => false, tblL'))) ∧
          CInv phase1 rem' actEp' esLoc' esM' (if phase1 then esM' else esL) none tblM' tblL'))) := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  have hinT_eq : esM.g.inTransit P.other c = esLoc.g.inTransit P.other c := by simp [GameState.inTransit, eraseSt_trans hinv.herase]
  have hsafe_eq : esM.g.safeInj 3 = esLoc.g.safeInj 3 := eraseSt_safeInj hinv.herase 3
  have htL_eq : esM.g.tL = esLoc.g.tL := eraseSt_tL hinv.herase
  have hesL_eq : phase1 = true → esL = esM := fun hp1 => (hinv.hphase1 hp1).2.1
  have hesLoc_eta : ({ g := esLoc.g, h := esLoc.h } : LocESt Pt ℓ) = esLoc := by cases esLoc; simpa using hinv.habort_loc.symm
  have hesM_eta : ({ g := esM.g, h := esM.h } : SideESt Pt ℓ) = esM := by cases esM; simpa using hinv.habort_M.symm
  have hinv_rem' : CInv phase1 rem' actEp esLoc esM (if phase1 then esM else esL) none tblM tblL :=
    { hinv with hwe := rfl, htcur_le := fun Q => by have := hinv.htcur_le Q; omega
                hphase1 := fun hp1 => let ⟨h1, _, h3, h4⟩ := hinv.hphase1 hp1; ⟨h1, by simp [hp1], h3, h4⟩ }
  let simM {α : Type} (la : Bool) (x : OracleComp _ α) (tbl : ℕ → SessHSt Pt ℓ) := (simulateQ (pubIN la) x).run (fun _ => false, tbl)
  have hKeep : ∀ {Left : Prop} out, (injectE hkLocN 3 qep (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc) →
      (∀ la tbl, simM la ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((out, esM), (fun _ => false, tbl))) →
      Left ∨ (∃ out actEp' esLoc' esM' tblM' tblL',
        (injectE hkLocN 3 qep (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc') ∧
        (simulateQ (pubIN false) ((injectE (hkMN false) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run (fun _ => false, tblM) = pure ((out, esM'), (fun _ => false, tblM')) ∧
        esM'.g.win = esLoc'.g.win ∧
        (((esLoc'.abort || esLoc'.g.win) = true ∧ esM'.abort = esLoc'.abort ∧ eraseSt esM'.g = eraseSt esLoc'.g) ∨
          (esLoc'.g.win = false ∧
            (phase1 = true → (simulateQ (pubIN true) ((injectE (hkMN true) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esL)).run (fun _ => false, tblL) = pure ((out, esM'), (fun _ => false, tblL'))) ∧
            CInv phase1 rem' actEp' esLoc' esM' (if phase1 then esM' else esL) none tblM' tblL'))) :=
    fun out hL hM => Or.inr ⟨out, actEp, esLoc, esM, tblM, tblL, hL, hM false tblM, hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun hp1 => by rw [hesL_eq hp1]; exact hM true tblL, hinv_rem'⟩⟩
  by_cases hguard : ((esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) = true
  · have hguardM : ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = true := by rw [hinT_eq, hsafe_eq]; exact hguard
    exact hKeep none (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, ↓reduceIte, StateT.run_pure])
      (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, ↓reduceIte, StateT.run_pure, simulateQ_pure])
  · simp only [Bool.not_eq_true] at hguard
    have hguardM : ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = false := by rw [hinT_eq, hsafe_eq]; exact hguard
    have hinT : esLoc.g.inTransit P.other c = none := by cases h : esLoc.g.inTransit P.other c with | none => rfl | some _ => simp [h] at hguard
    by_cases hbad : ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) = true
    · have hbadM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = true := by simp only [(hinv.hparty_id P).1, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2] at hbad ⊢; exact hbad
      exact hKeep (some .rejected)
        (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbad, StateT.run_pure, hesLoc_eta])
        (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbadM, StateT.run_pure, simulateQ_pure, hesM_eta])
    · simp only [Bool.not_eq_true] at hbad
      have hbadM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false := by simp only [(hinv.hparty_id P).1, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2] at hbad ⊢; exact hbad
      have hbad0 := hbad; rw [(hinv.hparty_id P).1, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbad0; rcases hbad0 with ⟨hsends_c, hle_succ⟩
      rcases vRecvStep1_coupled_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs hinv P c hbad with
        ⟨hs1L, hs1M⟩ | ⟨hs1L, hs1M⟩ | ⟨s1Loc, s1M, hs1L, hs1M, hid, htcur, hnew, hbase, hvS, hvR_gt, hvR_ne, hvRc⟩
      · exact Or.inr ⟨none, actEp, { esLoc with abort := true }, { esM with abort := true }, tblM, tblL,
          by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbad, hs1L, StateT.run_pure, abortE, StateT.run_modify],
          by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbadM, hs1M false, StateT.run_pure, abortE, StateT.run_modify, simulateQ_pure],
          hwinM.trans hinv.hwin_loc.symm, Or.inl ⟨rfl, rfl, hinv.herase⟩⟩
      · exact hKeep (some .rejected)
          (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbad, hs1L, StateT.run_pure, hesLoc_eta])
          (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbadM, hs1M la, StateT.run_pure, simulateQ_pure, hesM_eta])
      · cases hvL_c : s1Loc.vR c.1.1 with
        | none =>
          rw [hvL_c] at hvRc
          exact hKeep (some .rejected)
            (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbad, hs1L, hvL_c, StateT.run_pure, hesLoc_eta])
            (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, vRecv_eq_bind, hbadM, hs1M la, hvRc, StateT.run_pure, simulateQ_pure, hesM_eta])
        | some rsLoc =>
          rw [hvL_c] at hvRc; cases ha : actEp c.1.1 with
          | none =>
            rw [ha] at hvRc; cases hrec : (fsN).receive rsLoc c.1 c.2 with
            | none =>
              exact hKeep (some .rejected)
                (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec, StateT.run_pure, pure_bind, hesLoc_eta])
                (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]; dsimp only [hooksFSMultiBucketAuth]; simp only [hrec, Option.map_none, StateT.run_pure, pure_bind, simulateQ_pure, hesM_eta])
            | some rim =>
              rcases rim with ⟨rsLoc', idxOut, pmOut⟩; by_cases hqep_gt : qep + 1 < c.1.1
              · exact hKeep (some .rejected)
                  (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec, StateT.run_pure, pure_bind, hqep_gt, ↓reduceIte, hesLoc_eta])
                  (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]; dsimp only [hooksFSMultiBucketAuth]; simp only [hrec, Option.map_some, StateT.run_pure, pure_bind, hqep_gt, ↓reduceIte, simulateQ_pure, hesM_eta])
              · let pos : Pos := ⟨P.other, c.1.1, idxOut⟩; have htriv_eq := eraseSt_trivial hinv.herase 3 pos
                by_cases htriv : esLoc.g.trivial 3 pos = true
                · have htrivM : esM.g.trivial 3 pos = true := htriv_eq.trans htriv
                  let stLoc' := { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }; let stM' := { s1M with vR := Function.update s1M.vR c.1.1 (some (.inl rsLoc')) }
                  have hM_run : ∀ la tbl, simM la ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((some (.accepted c.1.1 idxOut (some pmOut)), { esM with g := esM.g.accept P stM' pos }), (fun _ => false, tbl)) := fun la tbl => by
                    dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]
                    dsimp only [hooksFSMultiBucketAuth, commitE]; simp only [hrec, Option.map_some, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, ↓reduceIte, pos, htrivM, run_liftH_r71dc, bind_assoc, accept_update_idem_r71dc, simulateQ_pure, stM']
                  refine Or.inr ⟨some (.accepted c.1.1 idxOut (some pmOut)), actEp, { esLoc with g := esLoc.g.accept P stLoc' pos }, { esM with g := esM.g.accept P stM' pos }, tblM, tblL,
                    by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot, commitE]; simp only [hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, ↓reduceIte, pos, htriv, run_liftH_r71dc, bind_assoc, accept_update_idem_r71dc, stLoc'],
                    hM_run false tblM, hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun hp1 => by rw [hesL_eq hp1]; exact hM_run true tblL, ?_⟩⟩
                  exact commit_accept_coupled_r71dc (actEp' := actEp) (tblM' := tblM) (tblL' := tblL) (hM' := esM.h) C encT idOf ℓ q qep tL par ks bs hinv P c idxOut hsends_c hle_succ s1Loc s1M rsLoc' (.inl rsLoc') hid htcur hnew hbase hvS hvR_gt hvR_ne
                    (by rw [ha]; exact ⟨rfl, rfl⟩) (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩
                    (fun t0 ss0 rs0 ha0 => by
                      rcases hinv.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, ha_inv, _, htr⟩
                      have hne_ep : c.1.1 ≠ t0 := fun heq => (by subst heq; rw [ha] at ha0; cases ha0)
                      exact ⟨ha_inv, fun hp1 => (hinv.hphase1 hp1).2.2.2 t0 (by simp [ha0]), rfl, by dsimp only [GameState.accept, GameState.delete]; rw [hfilt_ne_r71inj esLoc.g.trans P c.1.1 idxOut t0 hne_ep]; exact htr⟩)
                    (fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)
                · simp only [Bool.not_eq_true] at htriv; have htrivM : esM.g.trivial 3 pos = false := htriv_eq.trans htriv
                  by_cases hinjF : (bucketAuthCfg (M := Pl ℓ) 1 tL).injectFull c.1.1 = true
                  · exact Or.inr ⟨some .rejected, actEp, { esLoc with g := { esLoc.g with win := true } }, { esM with g := { esM.g with win := true } }, tblM, tblL,
                      by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htriv, hinjF],
                      by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M false, hvRc]; dsimp only [hooksFSMultiBucketAuth]; simp only [hrec, Option.map_some, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htrivM, hinjF, simulateQ_pure],
                      rfl, Or.inl ⟨by simp, hinv.habort_M.trans hinv.habort_loc.symm, eraseSt_win_true_r71inj hinv.herase⟩⟩
                  · simp only [Bool.not_eq_true] at hinjF
                    exact hKeep (some .rejected)
                      (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec, StateT.run_pure, pure_bind, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htriv, hinjF, hesLoc_eta])
                      (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]; dsimp only [hooksFSMultiBucketAuth]; simp only [hrec, Option.map_some, StateT.run_pure, pure_bind, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htrivM, hinjF, simulateQ_pure, hesM_eta])
          | some pair =>
            rcases pair with ⟨ssA, rsA⟩; rw [ha] at hvRc; rcases hvRc with ⟨rfl, hvRc⟩
            let sIdx := sIdxMain q tL c.1.1; let bk := (esM.h.book sIdx).getD {}
            rcases hinv.hact c.1.1 ssA rsLoc ha with ⟨hh1, hqep_le, hvg, _, ha_inv, _, htr_bk⟩
            have hqep_gt : ¬ (qep + 1 < c.1.1) := by omega
            have hvg_adm : lastLeakGuessAdmissible 3 tL c.1.1 = true := by simp only [validGuessBucketParAuth, Bool.and_eq_true] at hvg; exact hvg.1
            have hinjF : (bucketAuthCfg (M := Pl ℓ) 1 tL).injectFull c.1.1 = true := hvg_adm
            have hP_other : P.other = Party.senderOf c.1.1 := by
              cases hPo : P.other.sendsIn c.1.1
              · rw [sendsIn_other, hsends_c] at hPo; cases hPo
              · exact eq_senderOf_of_sendsIn hPo
            have hmatch : bk.fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none := by
              dsimp only [bk]; rw [htr_bk, find_filter_map_trans_r71dc esLoc.g.trans P (c.1, c.2) hP_other (fun r' hr' => ⟨(hinv.htrans r' hr').1, (hinv.htrans r' hr').2.1⟩)]
              change (esLoc.g.inTransit P.other c).map _ = _; rw [hinT]; rfl
            have hmatch_unf : ((esM.h.book (sIdxMain q tL c.1.1)).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none := hmatch
            cases phase1 with
            | false =>
              rcases hinv.hphase2 rfl with ⟨cur, htL_cur, _, hle_cur⟩
              have hheal_M : healedBy esM.g.tL (2 + 1) c.1.1 = false := by have := hle_cur c.1.1 (by simp [ha]); rw [htL_eq, htL_cur]; simp [healedBy]; omega
              have hcs_step : ∃ (h1 : MultiHSt Pt) (tblM1 : ℕ → SessHSt Pt ℓ),
                  ((((esM.h.book (sIdxMain q tL c.1.1)).getD {}).sCorr = true ∧ h1 = esM.h ∧ tblM1 = tblM) ∨
                   (((esM.h.book (sIdxMain q tL c.1.1)).getD {}).sCorr = false ∧
                    ∃ sM_cs, ((_root_.CryptoGames.FSAEAD.Thm5.corruptSenderH (lChainPRG C.F) (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _)).run (tblM (sIdxMain q tL c.1.1)) = pure (some ssA, sM_cs) ∧
                      h1 = { esM.h with book := Function.update esM.h.book sIdx (some { bk with sCorr := true }) } ∧ tblM1 = Function.update tblM sIdx sM_cs)) ∧
                  h1.cache = esM.h.cache ∧ h1.fTable = esM.h.fTable ∧ h1.sessions = esM.h.sessions ∧ h1.lfWin = esM.h.lfWin ∧
                  ((h1.book sIdx).getD {}).sCorr = true ∧ ((h1.book sIdx).getD {}).fsCount = bk.fsCount ∧ ((h1.book sIdx).getD {}).fsTrans = bk.fsTrans ∧
                  ActiveSessInv C ℓ encT idOf false (ks sIdx) ssA rsLoc ((h1.book sIdx).getD {}) (tblM1 sIdx) (tblL sIdx) ∧
                  (∀ sIdx', sIdx' ≠ sIdx → h1.book sIdx' = esM.h.book sIdx' ∧ tblM1 sIdx' = tblM sIdx') := by
                cases hsc : bk.sCorr with
                | true => exact ⟨esM.h, tblM, Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hsc, rfl, rfl, ha_inv, fun _ _ => ⟨rfl, rfl⟩⟩
                | false =>
                  rcases activeSessInv_corruptSender C ℓ encT idOf ha_inv with ⟨sM_cs, hcs, ha_cs⟩
                  let h1 : MultiHSt Pt := { esM.h with book := Function.update esM.h.book sIdx (some { bk with sCorr := true }) }; let tblM1 := Function.update tblM sIdx sM_cs
                  exact ⟨h1, tblM1, Or.inr ⟨rfl, sM_cs, hcs, rfl, rfl⟩, rfl, rfl, rfl, rfl, by simp [h1, sIdx, bk], by simp [h1, sIdx, bk], by simp [h1, sIdx, bk],
                    by simpa [h1, tblM1, sIdx, bk] using ha_cs, fun sIdx' hne => ⟨by simp [h1, hne], by simp [tblM1, hne]⟩⟩
              rcases hcs_step with ⟨h1, tblM1, hcs_cases, h1_cache, h1_fTable, h1_sess, h1_lf, h1_sc, h1_cnt, h1_tr, ha_inv1, h1_ne⟩
              have h1_match : ((h1.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none := by rw [h1_tr]; exact hmatch
              have hesM1_eta : ({ g := esM.g, h := h1 } : SideESt Pt ℓ) = { esM with h := h1 } := by cases esM; simpa using hinv.habort_M.symm
              have hPhase2RejInv : ∀ tblM', ActiveSessInv C ℓ encT idOf false (ks sIdx) ssA rsLoc ((h1.book sIdx).getD {}) (tblM' sIdx) (tblL sIdx) →
                  (∀ sIdx', sIdx' ≠ sIdx → tblM' sIdx' = tblM1 sIdx') → CInv false rem' actEp esLoc { esM with h := h1 } esL none tblM' tblL :=
                fun tblM' ha_i htm_ne => { hinv_rem' with
                  hphase1 := fun hp1 => Bool.noConfusion hp1, hcache := fun t => by rw [h1_cache]; exact hinv.hcache t
                  hfuture := fun t ht => by rw [h1_cache, h1_fTable, h1_sess]; exact hinv.hfuture t ht
                  hact := fun t0 ss0 rs0 ha0 => by
                    by_cases ht : t0 = c.1.1
                    · subst t0; rw [ha] at ha0; cases ha0; rcases hinv.hact c.1.1 ssA rsLoc ha with ⟨a1, a2, a3, a4, _, a6, a7⟩
                      exact ⟨a1, a2, a3, a4, ha_i, fun heq => (a6 heq).trans h1_cnt.symm, h1_tr.trans a7⟩
                    · have hne : sIdxMain q tL t0 ≠ sIdx := fun heq => ht (sIdxMain_inj q tL (hinv.hact t0 ss0 rs0 ha0).1 hh1 heq)
                      rcases h1_ne _ hne with ⟨hb_ne, ht_ne⟩; simpa [htm_ne _ hne, hb_ne, ht_ne] using hinv.hact t0 ss0 rs0 ha0
                  hunalloc := fun sIdx' hlt hun => by
                    have hne : sIdx' ≠ sIdx := fun heq => by subst heq; have := hun c.1.1 hh1 rfl; rw [ha] at this; cases this
                    rcases h1_ne _ hne with ⟨hb_ne, ht_ne⟩; rcases hinv.hunalloc sIdx' hlt hun with ⟨u1, u2, u3, u4⟩
                    exact ⟨u1, hb_ne.trans u2, by rw [htm_ne _ hne, ht_ne]; exact u3, u4⟩ }
              have hfsRec_run : ∀ {res' h' tbl'},
                  simM false ((liftFSMultiBucket (sIdxMain q tL c.1.1) (_root_.CryptoGames.FSAEAD.injectQuery (SenderState := RatchetSenderState (BitVec 256)) (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) (Message := Pl ℓ) c.1 c.2)).run h1) tblM1 =
                    pure ((res', h'), (fun _ => false, tbl')) →
                  (simulateQ (pubIN false) (((hkMN false).fsRecv esM.g P c.1.1 (.inr (sIdxMain q tL c.1.1)) c.1 c.2 none).run esM.h)).run (fun _ => false, tblM) =
                  match res' with
                  | some .rejected => pure ((some none, h'), (fun _ => false, tbl'))
                  | some (.accepted i (some m)) =>
                    let bk' := (h'.book (sIdxMain q tL c.1.1)).getD {}
                    pure ((some (some (.inr (sIdxMain q tL c.1.1), i, m)), { h' with book := Function.update h'.book (sIdxMain q tL c.1.1) (some { bk' with fsTrans := bk'.fsTrans.filter (·.1 != i) }) }), (fun _ => false, tbl'))
                  | some (.accepted i none) =>
                    let bk' := (h'.book (sIdxMain q tL c.1.1)).getD {}
                    pure ((none, { h' with book := Function.update h'.book (sIdxMain q tL c.1.1) (some { bk' with fsTrans := bk'.fsTrans.filter (·.1 != i) }) }), (fun _ => false, tbl'))
                  | none => pure ((none, h'), (fun _ => false, tbl')) := fun {res' h' tbl'} hinjQ => by
                dsimp only [simM, hooksFSMultiBucketAuth] at hinjQ ⊢
                rcases hcs_cases with ⟨hsc_unf, hh1_def, htbl1_def⟩ | ⟨hsc_unf, sM_cs, hcs, hh1_def, htbl1_def⟩
                · simp only [← hh1_def, ← htbl1_def] at *
                  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_bind, bind_assoc, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_none, hheal_M, Bool.not_false, hsc_unf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
                  rw [hinjQ]; rcases res' with _ | (_ | ⟨i, _ | m⟩) <;> simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
                · simp only [StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind, bind_assoc, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_none, hheal_M, Bool.not_false, hsc_unf, Bool.true_and, ↓reduceIte]
                  rw [liftFS_corruptSender_run C encT idOf ℓ (sIdxMain q tL c.1.1) esM.h tblM hcs]
                  simp only [bind_assoc, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, simulateQ_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, ← hh1_def, ← htbl1_def, bk, sIdx]
                  rw [hinjQ]; rcases res' with _ | (_ | ⟨i, _ | m⟩) <;> simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
              cases hpub : lPubOf protoSignalCodec c.2.2 with
              | none =>
                have hrec_none : (fsN).receive rsLoc c.1 c.2 = none := by dsimp only [locFS]; rw [lFS_receive_eq, hpub]
                exact Or.inr ⟨some .rejected, actEp, esLoc, { esM with h := h1 }, tblM1, tblL,
                  by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec_none, StateT.run_pure, pure_bind, hesLoc_eta],
                  by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M false, hvRc, simulateQ_bind]; rw [hfsRec_run (liftFS_inject_none_run C encT idOf ℓ false (sIdxMain q tL c.1.1) c.1 c.2 hpub h1 tblM1)]; simp only [pure_bind, StateT.run_pure, simulateQ_pure, hesM1_eta],
                  hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun hp => Bool.noConfusion hp, hPhase2RejInv tblM1 ha_inv1 (fun _ _ => rfl)⟩⟩
              | some p =>
                have hinj2 := activeSessInv_inject_phase2 C ℓ encT idOf ha_inv1 h1_sc c.1 c.2 h1_match p hpub
                cases hrec : (fsN).receive rsLoc c.1 c.2 with
                | none =>
                  dsimp only [locFS] at hrec; rw [hrec] at hinj2; rcases hinj2 with ⟨sM', hiM, ha_inv2⟩
                  let tblM' := Function.update tblM1 sIdx sM'
                  exact Or.inr ⟨some .rejected, actEp, esLoc, { esM with h := h1 }, tblM', tblL,
                    by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [locFS, hrec, StateT.run_pure, pure_bind, hesLoc_eta],
                    by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M false, hvRc, simulateQ_bind]; rw [hfsRec_run (liftFS_inject_some_run C encT idOf ℓ false (sIdxMain q tL c.1.1) c.1 c.2 p hpub h1 tblM1 hiM)]; simp only [pure_bind, Option.map_some, withPub, StateT.run_pure, simulateQ_pure, tblM', sIdx, hesM1_eta],
                    hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun hp => Bool.noConfusion hp, hPhase2RejInv tblM' (by simpa [tblM', sIdx] using ha_inv2) (fun _ hne => by simp [tblM', hne])⟩⟩
                | some rim =>
                  rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [locFS] at hrec; rw [hrec] at hinj2; rcases hinj2 with ⟨sM', hiM, hpm1, ha_inv2⟩
                  have hpm_eq : (p, pmOut.2) = pmOut := by cases pmOut; dsimp only at hpm1; subst hpm1; rfl
                  let bk1 := (h1.book sIdx).getD {}; let bk2 : FSMultiBook Pt Ct := { bk1 with fsTrans := bk1.fsTrans.filter (·.1 != idxOut) }
                  let h2 : MultiHSt Pt := { h1 with book := Function.update h1.book sIdx (some bk2) }; let tblM' := Function.update tblM1 sIdx sM'; let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
                  have htriv_eq := eraseSt_trivial hinv.herase 3 pos
                  have hfsRec_M : (simulateQ (pubIN false) (((hkMN false).fsRecv esM.g P c.1.1 (.inr (sIdxMain q tL c.1.1)) c.1 c.2 none).run esM.h)).run (fun _ => false, tblM) =
                      pure ((some (some (.inr (sIdxMain q tL c.1.1), idxOut, pmOut)), h2), (fun _ => false, tblM')) := by
                    have hq := liftFS_inject_some_run C encT idOf ℓ false (sIdxMain q tL c.1.1) c.1 c.2 p hpub h1 tblM1 hiM; simp only [Option.map_some, withPub, hpm_eq] at hq; exact hfsRec_run hq
                  by_cases htriv : esLoc.g.trivial 3 pos = true
                  · have htrivM : esM.g.trivial 3 pos = true := htriv_eq.trans htriv
                    let stLoc' := { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }; let stM' := { s1M with vR := Function.update s1M.vR c.1.1 (some (.inr sIdx)) }; let actEp' := Function.update actEp c.1.1 (some (ssA, rsLoc'))
                    refine Or.inr ⟨some (.accepted c.1.1 idxOut (some pmOut)), actEp', { esLoc with g := esLoc.g.accept P stLoc' pos }, { esM with g := esM.g.accept P stM' pos, h := h2 }, tblM', tblL,
                      by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot, commitE]; simp only [locFS, hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, ↓reduceIte, pos, htriv, run_liftH_r71dc, bind_assoc, accept_update_idem_r71dc, stLoc'],
                      by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M false, hvRc, simulateQ_bind]; rw [hfsRec_M]; dsimp only [commitE, hooksFSMultiBucketAuth]; simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, run_liftH_r71dc, hqep_gt, ↓reduceIte, pos, htrivM, accept_update_idem_r71dc, stM', sIdx],
                      hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun hp => Bool.noConfusion hp, ?_⟩⟩
                    exact commit_accept_coupled_r71dc (actEp' := actEp') (tblM' := tblM') (tblL' := tblL) (hM' := h2) C encT idOf ℓ q qep tL par ks bs hinv P c idxOut hsends_c hle_succ s1Loc s1M rsLoc' (.inr sIdx) hid htcur hnew hbase hvS hvR_gt hvR_ne
                      (by simp [actEp', sIdx, ha]) (fun t ht => by simp [actEp', ht]) ⟨h1_cache, h1_fTable, h1_sess, h1_lf⟩
                      (fun t0 ss0 rs0 ha0 => by
                        by_cases ht : t0 = c.1.1
                        · subst t0; simp only [actEp', Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha0; rcases ha0 with ⟨rfl, rfl⟩
                          have hfilt_eq := hfilt_accept_r71inj esLoc.g.trans P c.1.1 idxOut hP_other (fun r' hr' => (hinv.htrans r' hr').2.1) htr_bk
                          exact ⟨by simpa [h2, bk2, bk1, tblM', sIdx] using ha_inv2, fun hp1 => Bool.noConfusion hp1, by simp [h2, bk2, bk1, sIdx, h1_cnt, bk], by simpa [h2, bk2, bk1, sIdx, h1_tr, GameState.accept, GameState.delete] using hfilt_eq.symm⟩
                        · simp only [actEp', Function.update_of_ne ht] at ha0; have hne : sIdxMain q tL t0 ≠ sIdx := fun heq => ht (sIdxMain_inj q tL (hinv.hact t0 ss0 rs0 ha0).1 hh1 heq)
                          rcases h1_ne _ hne with ⟨hb_ne, ht_ne⟩; rcases hinv.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, ha0_inv, _, htr0⟩
                          exact ⟨by simpa [h2, tblM', hne, hb_ne, ht_ne] using ha0_inv, fun hp1 => Bool.noConfusion hp1, by simp [h2, hne, hb_ne], by simp only [h2, Function.update_of_ne hne, hb_ne, GameState.accept, GameState.delete, hfilt_ne_r71inj esLoc.g.trans P c.1.1 idxOut t0 (Ne.symm ht), htr0]⟩)
                      (fun sIdx' hlt hun => by
                        have hne : sIdx' ≠ sIdx := fun heq => (by subst heq; have := hun c.1.1 hh1 rfl; simp [actEp'] at this)
                        rcases h1_ne _ hne with ⟨hb_ne, ht_ne⟩; exact ⟨by simp [h2, hne, hb_ne], by simp [tblM', hne, ht_ne], fun hp1 => Bool.noConfusion hp1⟩)
                  · simp only [Bool.not_eq_true] at htriv; have htrivM : esM.g.trivial 3 pos = false := htriv_eq.trans htriv
                    exact Or.inr ⟨some .rejected, actEp, { esLoc with g := { esLoc.g with win := true } }, { esM with g := { esM.g with win := true }, h := h2 }, tblM', tblL,
                      by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [locFS, hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htriv, hinjF],
                      by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M false, hvRc, simulateQ_bind]; rw [hfsRec_M]; simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htrivM, hinjF],
                      rfl, Or.inl ⟨by simp, hinv.habort_M.trans hinv.habort_loc.symm, eraseSt_win_true_r71inj hinv.herase⟩⟩
            | true =>
              rcases hinv.hphase1 rfl with ⟨hpl_false, hesL_eq', _, hsc0⟩
              have hheal_M : healedBy esM.g.tL (2 + 1) c.1.1 = true := by rw [htL_eq]; exact healedBy_of_not_postLeak tL esLoc.g c.1.1 hpl_false hvg_adm
              have hsc_false : ((esM.h.book (sIdxMain q tL c.1.1)).getD {}).sCorr = false := hsc0 c.1.1 (by simp [ha])
              cases hpub : lPubOf protoSignalCodec c.2.2 with
              | none =>
                have hrec_none : (fsN).receive rsLoc c.1 c.2 = none := by dsimp only [locFS]; rw [lFS_receive_eq, hpub]
                exact hKeep (some .rejected)
                  (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [hrec_none, StateT.run_pure, pure_bind, hesLoc_eta])
                  (fun la tbl => by dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]; dsimp only [hooksFSMultiBucketAuth]; simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_none, hheal_M, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, simulateQ_bind, bind_assoc]; rw [liftFS_inject_none_run C encT idOf ℓ la (sIdxMain q tL c.1.1) c.1 c.2 hpub esM.h tbl]; simp only [pure_bind, StateT.run_pure, simulateQ_pure, hesM_eta])
              | some p =>
                rcases activeSessInv_inject_phase1 C ℓ encT idOf ha_inv c.1 c.2 hmatch p hpub with ⟨msg, sL', _, hlt_cnt, hiL⟩ | hinj1
                · have hlt_unf : ((esM.h.book (sIdxMain q tL c.1.1)).getD {}).fsCount < c.2.1 := hlt_cnt
                  refine Or.inl ⟨rfl, { esM.h with lfWin := true }, Function.update tblL sIdx sL', ?_, rfl⟩
                  rw [hesL_eq']; dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M true, hvRc]
                  dsimp only [hooksFSMultiBucketAuth]; simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_none, hheal_M, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, simulateQ_bind, bind_assoc]
                  rw [liftFS_inject_some_run C encT idOf ℓ true (sIdxMain q tL c.1.1) c.1 c.2 p hpub esM.h tblL hiL]
                  simp only [pure_bind, Option.map_some, withPub, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, sIdx, hsc_false, Bool.not_false, decide_eq_true_eq, hlt_unf, Bool.true_and, Bool.and_self, ↓reduceIte, abortE]
                · cases hrec : (fsN).receive rsLoc c.1 c.2 with
                  | none =>
                    dsimp only [locFS] at hrec; rw [hrec] at hinj1; rcases hinj1 with ⟨sM', sL', hiM, hiL, ha_inv'⟩
                    let tblM' := Function.update tblM sIdx sM'; let tblL' := Function.update tblL sIdx sL'
                    have hM_run : ∀ la tbl s', (_root_.CryptoGames.FSAEAD.Thm5.injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la) (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) none ((c.1, p), (c.2.1, c.2.2))).run (tbl sIdx) = pure (some .rejected, s') →
                        simM la ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((some .rejected, esM), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hiS => by
                      dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc]
                      dsimp only [hooksFSMultiBucketAuth]; simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_none, hheal_M, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, simulateQ_bind, bind_assoc]
                      rw [liftFS_inject_some_run C encT idOf ℓ la (sIdxMain q tL c.1.1) c.1 c.2 p hpub esM.h tbl hiS]; simp only [pure_bind, Option.map_some, withPub, StateT.run_pure, simulateQ_pure, sIdx, hesM_eta]
                    exact Or.inr ⟨some .rejected, actEp, esLoc, esM, tblM', tblL',
                      by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [locFS, hrec, StateT.run_pure, pure_bind, hesLoc_eta],
                      hM_run false tblM sM' hiM, hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun _ => by rw [hesL_eq']; exact hM_run true tblL sL' hiL, { hinv_rem' with
                        hact := fun t0 ss0 rs0 ha0 => by
                          by_cases ht : t0 = c.1.1
                          · subst t0; rw [ha] at ha0; cases ha0; rcases hinv.hact c.1.1 ssA rsLoc ha with ⟨a1, a2, a3, a4, _, a6, a7⟩; exact ⟨a1, a2, a3, a4, by simpa [tblM', tblL', sIdx, bk] using ha_inv', a6, a7⟩
                          · have hne : sIdxMain q tL t0 ≠ sIdx := fun heq => ht (sIdxMain_inj q tL (hinv.hact t0 ss0 rs0 ha0).1 hh1 heq); simpa [tblM', tblL', hne] using hinv.hact t0 ss0 rs0 ha0
                        hunalloc := fun sIdx' hlt hun => by
                          have hne : sIdx' ≠ sIdx := fun heq => by subst heq; have := hun c.1.1 hh1 rfl; rw [ha] at this; cases this
                          rcases hinv.hunalloc sIdx' hlt hun with ⟨u1, u2, u3, u4⟩; exact ⟨u1, u2, by simp [tblM', hne, u3], fun hp1 => by simp [tblL', hne, u4 hp1]⟩ }⟩⟩
                  | some rim =>
                    rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [locFS] at hrec; rw [hrec] at hinj1; rcases hinj1 with ⟨sM', sL', hiM, hiL, hinj_cnt, hpm1, ha_inv'⟩
                    have hpm_eq : (p, pmOut.2) = pmOut := by cases pmOut; dsimp only at hpm1; subst hpm1; rfl
                    have hlt_false : ¬ (((esM.h.book (sIdxMain q tL c.1.1)).getD {}).fsCount < idxOut) := by have := hinj_cnt hsc_false; omega
                    let bk' : FSMultiBook Pt Ct := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
                    let hM' : MultiHSt Pt := { esM.h with book := Function.update esM.h.book sIdx (some bk') }
                    let tblM' := Function.update tblM sIdx sM'; let tblL' := Function.update tblL sIdx sL'; let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
                    have htriv_eq := eraseSt_trivial hinv.herase 3 pos
                    have hfsRec_M : ∀ la tbl s', (_root_.CryptoGames.FSAEAD.Thm5.injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la) (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) none ((c.1, p), (c.2.1, c.2.2))).run (tbl sIdx) = pure (some (.accepted idxOut pmOut.2), s') →
                        (simulateQ (pubIN la) (((hkMN la).fsRecv esM.g P c.1.1 (.inr (sIdxMain q tL c.1.1)) c.1 c.2 none).run esM.h)).run (fun _ => false, tbl) =
                          pure ((some (some (.inr (sIdxMain q tL c.1.1), idxOut, pmOut)), hM'), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hiS => by
                      dsimp only [simM, hooksFSMultiBucketAuth]; simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_hdr_ct_inst_eq_r71dc, hmatch_unf, Option.isNone_none, hheal_M, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, simulateQ_bind, bind_assoc]
                      rw [liftFS_inject_some_run C encT idOf ℓ la (sIdxMain q tL c.1.1) c.1 c.2 p hpub esM.h tbl hiS]
                      cases la <;> simp only [pure_bind, Option.map_some, withPub, hpm_eq, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, hsc_false, Bool.not_false, hlt_false, decide_false, Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none, hM', bk', sIdx, bk]
                    by_cases htriv : esLoc.g.trivial 3 pos = true
                    · have htrivM : esM.g.trivial 3 pos = true := htriv_eq.trans htriv
                      let stLoc' := { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }; let stM' := { s1M with vR := Function.update s1M.vR c.1.1 (some (.inr sIdx)) }; let actEp' := Function.update actEp c.1.1 (some (ssA, rsLoc'))
                      have hM_run : ∀ la tbl s', (_root_.CryptoGames.FSAEAD.Thm5.injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la) (_root_.CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) none ((c.1, p), (c.2.1, c.2.2))).run (tbl sIdx) = pure (some (.accepted idxOut pmOut.2), s') →
                          simM la ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM) tbl = pure ((some (.accepted c.1.1 idxOut (some pmOut)), { esM with g := esM.g.accept P stM' pos, h := hM' }), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hiS => by
                        dsimp only [simM, injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M la, hvRc, simulateQ_bind]
                        rw [hfsRec_M la tbl s' hiS]; dsimp only [commitE, hooksFSMultiBucketAuth]; simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, run_liftH_r71dc, hqep_gt, ↓reduceIte, pos, htrivM, accept_update_idem_r71dc, stM', sIdx]
                      refine Or.inr ⟨some (.accepted c.1.1 idxOut (some pmOut)), actEp', { esLoc with g := esLoc.g.accept P stLoc' pos }, { esM with g := esM.g.accept P stM' pos, h := hM' }, tblM', tblL',
                        by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot, commitE]; simp only [locFS, hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, ↓reduceIte, pos, htriv, run_liftH_r71dc, bind_assoc, accept_update_idem_r71dc, stLoc'],
                        hM_run false tblM sM' hiM, hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun _ => by rw [hesL_eq']; exact hM_run true tblL sL' hiL, ?_⟩⟩
                      exact commit_accept_coupled_r71dc (actEp' := actEp') (tblM' := tblM') (tblL' := tblL') (hM' := hM') C encT idOf ℓ q qep tL par ks bs hinv P c idxOut hsends_c hle_succ s1Loc s1M rsLoc' (.inr sIdx) hid htcur hnew hbase hvS hvR_gt hvR_ne
                        (by simp [actEp', sIdx, ha]) (fun t ht => by simp [actEp', ht]) ⟨rfl, rfl, rfl, rfl⟩
                        (fun t0 ss0 rs0 ha0 => by
                          by_cases ht : t0 = c.1.1
                          · subst t0; simp only [actEp', Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha0; rcases ha0 with ⟨rfl, rfl⟩
                            have hfilt_eq := hfilt_accept_r71inj esLoc.g.trans P c.1.1 idxOut hP_other (fun r' hr' => (hinv.htrans r' hr').2.1) htr_bk
                            exact ⟨by simpa [hM', bk', tblM', tblL', sIdx, bk] using ha_inv', fun _ => by simp [hM', bk', sIdx, bk, hsc_false], by simp [hM', bk', sIdx, bk], by simpa [hM', bk', sIdx, GameState.accept, GameState.delete] using hfilt_eq.symm⟩
                          · simp only [actEp', Function.update_of_ne ht] at ha0; have hne : sIdxMain q tL t0 ≠ sIdx := fun heq => ht (sIdxMain_inj q tL (hinv.hact t0 ss0 rs0 ha0).1 hh1 heq)
                            rcases hinv.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, ha0_inv, _, htr0⟩
                            exact ⟨by simpa [hM', tblM', tblL', hne] using ha0_inv, fun _ => by simp [hM', hne, hsc0 t0 (by simp [ha0])], by simp [hM', hne], by simp only [hM', Function.update_of_ne hne, GameState.accept, GameState.delete, hfilt_ne_r71inj esLoc.g.trans P c.1.1 idxOut t0 (Ne.symm ht), htr0]⟩)
                        (fun sIdx' hlt hun => by
                  have hne : sIdx' ≠ sIdx := fun heq => by subst heq; have := hun c.1.1 hh1 rfl; simp [actEp'] at this
                  exact ⟨by simp [hM', hne], by simp [tblM', hne], fun _ => by simp [tblL', hne]⟩)
                    · simp only [Bool.not_eq_true] at htriv; have htrivM : esM.g.trivial 3 pos = false := htriv_eq.trans htriv
                      exact Or.inr ⟨some .rejected, actEp, { esLoc with g := { esLoc.g with win := true } }, { esM with g := { esM.g with win := true }, h := hM' }, tblM', tblL',
                        by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbad, hs1L, hvL_c]; dsimp only [hooksLocalMainSlot]; simp only [locFS, hrec, StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htriv, hinjF],
                        by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_r71dc, bind_assoc, vRecv_eq_bind, hbadM, hs1M false, hvRc, simulateQ_bind]; rw [hfsRec_M false tblM sM' hiM]; simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, hqep_gt, Bool.false_eq_true, ↓reduceIte, pos, htrivM, hinjF, tblM', sIdx],
                        rfl, Or.inl ⟨by simp, hinv.habort_M.trans hinv.habort_loc.symm, eraseSt_win_true_r71inj hinv.herase⟩⟩

private theorem runLocCont_inject_step_r71inj (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) {esLoc esLoc' : LocESt Pt ℓ} {out} (hwin0 : esLoc.g.win = false)
    (hinjLoc : (injectE hkLocN 3 qep (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc')) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esLoc none = rLoc (k out) esLoc' (if esLoc'.g.win then some c.1.1 else none) := by
  unfold runLocCont; rw [simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, hinjLoc, hwin0, Bool.not_false, Bool.true_and, StateT.run_set, StateT.run_pure]

private theorem runSideCont_inject_step_r71inj (la : Bool) (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) {esS esS' : SideESt Pt ℓ} {tbl tbl' : ℕ → SessHSt Pt ℓ} {out} (hwin0 : esS.g.win = false)
    (hinjS : (simulateQ (pubIN la) ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esS)).run (fun _ => false, tbl) = pure ((out, esS'), (fun _ => false, tbl'))) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esS none tbl = rSide la (k out) esS' (if esS'.g.win then some c.1.1 else none) tbl' := by
  unfold runSideCont runSideContSt_r71tx; rw [simulateQ_bind, simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, bind_assoc]; rw [hinjS]
  simp only [pure_bind, hwin0, Bool.not_false, Bool.true_and, Bool.true_or, Bool.and_true, StateT.run_set, StateT.run_pure, simulateQ_pure]

private theorem step_inject_phase2_leOne_r71inj {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) (hinv : CInv false (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (ih : ∀ u actEp' esLoc' esM' tblM' tblL', CInv false rem' actEp' esLoc' esM' esL none tblM' tblL' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM')) :
    LeOne (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esM winEp tblM) := by
  obtain rfl := hinv.hwe; have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  rcases injectE_coupled_r71inj C Dh encPt encT idOf ℓ q qep tL par ks bs hinv P c with ⟨hfls, _⟩ | ⟨out, actEp', esLoc', esM', tblM', tblL', hinjLoc, hinjM, hwin_eq, hpost⟩
  · cases hfls
  · rw [runLocCont_inject_step_r71inj C Dh encPt encT idOf ℓ q qep tL par ks P c k hinv.hwin_loc hinjLoc,
        runSideCont_inject_step_r71inj C Dh encPt encT idOf ℓ q qep tL par false P c k hwinM hinjM, hwin_eq]
    rcases hpost with ⟨hhalt, hab, her⟩ | ⟨hwin_false, _, hinv'⟩
    · exact halted_exit_leOne_r71dc C Dh encPt encT idOf ℓ q qep tL par ks (k out) esLoc' esM' _ tblM' hhalt hab her
    · simp only [hwin_false, Bool.false_eq_true, ↓reduceIte] at hinv' ⊢; exact ih out actEp' esLoc' esM' tblM' tblL' hinv'

private theorem step_inject_phase1_leAdd_r71inj {rem' : ℕ} {actEp : ActMap} {esLoc : LocESt Pt ℓ} {esM esL : SideESt Pt ℓ} {winEp : Option ℕ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) (hinv : CInv true (rem' + 1) actEp esLoc esM esL winEp tblM tblL)
    (ih : ∀ u actEp' esLoc' esM' esL' tblM' tblL', CInv true rem' actEp' esLoc' esM' esL' none tblM' tblL' → LeAdd (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') (rSide true (k u) esL' none tblL')) :
    LeAdd (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esLoc winEp)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esM winEp tblM)
      (rSide true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esL winEp tblL) := by
  obtain rfl := hinv.hwe; have hesL_eq : esL = esM := (hinv.hphase1 rfl).2.1; have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  rcases injectE_coupled_r71inj C Dh encPt encT idOf ℓ q qep tL par ks bs hinv P c with ⟨_, hL', tblL', hinjL, hlf_true⟩ | ⟨out, actEp', esLoc', esM', tblM', tblL', hinjLoc, hinjM, hwin_eq, hpost⟩
  · rw [runSideCont_inject_step_r71inj C Dh encPt encT idOf ℓ q qep tL par true P c k (by rw [hesL_eq]; exact hwinM) hinjL]
    simp only [hwinM, Bool.false_eq_true, ↓reduceIte]; exact lfWin_exit_leAdd C Dh encPt encT idOf ℓ q qep tL par (k none) { esM with h := hL', abort := true } none tblL' rfl hlf_true
  · rw [runLocCont_inject_step_r71inj C Dh encPt encT idOf ℓ q qep tL par ks P c k hinv.hwin_loc hinjLoc,
        runSideCont_inject_step_r71inj C Dh encPt encT idOf ℓ q qep tL par false P c k hwinM hinjM, hwin_eq]
    rcases hpost with ⟨hhalt, hab, her⟩ | ⟨hwin_false, hinjL, hinv'⟩
    · exact leAdd_of_le_main (halted_exit_leOne_r71dc C Dh encPt encT idOf ℓ q qep tL par ks (k out) esLoc' esM' _ tblM' hhalt hab her)
    · rw [runSideCont_inject_step_r71inj C Dh encPt encT idOf ℓ q qep tL par true P c k (by rw [hesL_eq]; exact hwinM) (hinjL rfl), hwin_eq]
      simp only [hwin_false, Bool.false_eq_true, ↓reduceIte] at hinv' ⊢; exact ih out actEp' esLoc' esM' esM' tblM' tblL' hinv'

/-! ## 2. Adversary Induction (`LeOne` for `phase1 = false`, `LeAdd` for `phase1 = true`) -/

private theorem runLocCont_unif_step (n : ℕ) (k : Fin (n + 1) → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (winEp : Option ℕ) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inl n)) >>= k) esLoc winEp =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => rLoc (k u) esLoc winEp) := by
  rw [runLocCont_step]; dsimp only [implLocalMainSlot, QueryImpl.add_apply_inl, keySlotFixedImpl]
  simp only [stateT_lift_run, query_eq_liftM, simulateQ_bind, simulateQ_query, simulateQ_pure, OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.ofLift_apply, bind_assoc, pure_bind]; rfl

private theorem runSideCont_unif_step (la : Bool) (n : ℕ) (k : Fin (n + 1) → Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inl n)) >>= k) esS winEp tbl =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => rSide la (k u) esS winEp tbl) := by
  rw [runSideCont_step]
  have hhead : (simulateQ (pubIN la) ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL (.inl n)).run (esS, winEp))).run (fun _ => false, tbl) =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure ((u, (esS, winEp)), (fun _ => false, tbl))) := by
    dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inl]; rw [stateT_lift_run, query_eq_liftM, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]; simp only [simulateQ_pure, StateT.run_bind, StateT.run_pure, pubFsMultiImpl_inl_run, bind_assoc, pure_bind]
  erw [hhead]; simp only [bind_assoc, pure_bind, map_bind]; rfl

private theorem runLocCont_chall_step (P : Party) (m₀ m₁ : Pl ℓ) (r : Option (BitVec 256)) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (winEp : Option ℕ) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) >>= k) esLoc winEp = rLoc (k none) esLoc winEp := by
  rw [runLocCont_step]; dsimp only [implLocalMainSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; simp only [StateT.run_pure, simulateQ_pure, pure_bind]

private theorem runSideCont_chall_step (la : Bool) (P : Party) (m₀ m₁ : Pl ℓ) (r : Option (BitVec 256)) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) >>= k) esS winEp tbl = rSide la (k none) esS winEp tbl := by
  rw [runSideCont_step]
  have hhead : (simulateQ (pubIN la) ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (esS, winEp))).run (fun _ => false, tbl) =
      pure ((none, (esS, winEp)), (fun _ => false, tbl)) := by dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; simp only [StateT.run_pure, simulateQ_pure]
  erw [hhead]; rw [pure_bind]; rfl

private theorem runLocCont_corr_false_step (P : Party) (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (winEp : Option ℕ)
    (hab : esLoc.abort = false) (hwin : esLoc.g.win = false) (hcorr : esLoc.g.corrAllowed P = false) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esLoc winEp = rLoc (k none) esLoc winEp := by
  rw [runLocCont_step]; dsimp only [implLocalMainSlot, QueryImpl.add_apply_inr]; simp [hab, hwin, hcorr]

private theorem runSideCont_corr_false_step (la : Bool) (P : Party) (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ)
    (hab : esS.abort = false) (hwin : esS.g.win = false) (hcorr : esS.g.corrAllowed P = false) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esS winEp tbl = rSide la (k none) esS winEp tbl := by
  rw [runSideCont_step]
  have hhead : (simulateQ (pubIN la) ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL (.inr (.inr P))).run (esS, winEp))).run (fun _ => false, tbl) =
      pure ((none, (esS, winEp)), (fun _ => false, tbl)) := by dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr]; simp [hab, hwin, hcorr]
  erw [hhead]; rw [pure_bind]; rfl

private theorem phase2_coupling_leOne (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (oa : Fig8Adv Pt ℓ) :
    ∀ (rem : ℕ) (actEp : ActMap) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ) (winEp : Option ℕ) (tblM : ℕ → SessHSt Pt ℓ),
      oa.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt))) rem →
      oa.IsQueryBoundP (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt) (fun m : Pl ℓ => atomicShortPubB m.1) t = true) 0 →
      CInv false rem actEp esLoc esM esM winEp tblM tblM → LeOne (rLoc oa esLoc winEp) (rSide false oa esM winEp tblM) := by
  have hrt := _root_.CryptoVerification.LibsignalSession.signalRoundTripShort_proto
  have hℓB : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ hinv; rcases hinv.hwe with rfl; refine leOne_of_lhs_zero ?_; unfold runLocCont mainParOut; simp
  | query_bind qy k ih =>
    intro rem actEp esLoc esM winEp tblM hoa hSend hinv
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hoa; rcases hoa with ⟨hq0, hmx⟩
    obtain ⟨hBad, hSendMx⟩ := badSendMsg_query_bind_step (fun m : Pl ℓ => atomicShortPubB m.1) qy k hSend
    rcases qy with n | t_sm
    · simp only [isGameQuery, ↓reduceIte] at hmx; rw [runLocCont_unif_step, runSideCont_unif_step]
      exact leOne_bind _ fun u _ => ih u rem actEp esLoc esM winEp tblM (hmx u) (hSendMx u) hinv
    · simp only [isGameQuery, ↓reduceIte] at hq0 hmx; have hqp : 0 < rem := hq0.resolve_left (by decide); obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hIH : ∀ u actEp' esLoc' esM' tblM', CInv false rem' actEp' esLoc' esM' esM' none tblM' tblM' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') :=
        fun u actEp' esLoc' esM' tblM' hinv' => ih u rem' actEp' esLoc' esM' none tblM' (by simpa using hmx u) (hSendMx u) hinv'
      rcases t_sm with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
      · exact step_transmit_leOne_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓB P pm r
          (atomicShortPubB_imp_shortB (by simpa [CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg] using hBad)) k hinv fun u actEp' esLoc' esM' tblM' _ hinv' => hIH u actEp' esLoc' esM' tblM' hinv'.swap_false
      · rw [runLocCont_chall_step, runSideCont_chall_step]; exact ih none rem' actEp esLoc esM winEp tblM (by simpa using hmx none) (hSendMx none) (hinv.mono_rem (Nat.le_succ rem'))
      · exact step_deliver_leOne_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs hD hℓ P c k hinv hIH
      · exact step_inject_phase2_leOne_r71inj C Dh encPt encT idOf ℓ q qep tL par ks bs P c k hinv fun u actEp' esLoc' esM' tblM' _ hinv' => hIH u actEp' esLoc' esM' tblM' hinv'.swap_false
      · by_cases hcorr : esLoc.g.corrAllowed P = true
        · rcases hinv.hphase2 rfl with ⟨cur, htL, hlt, _⟩
          exact step_corrupt_postLeak_leOne_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs P k hinv hcorr (postLeak_afterCorr_r71dc tL esLoc.g P (by simp [postLeak, htL, hlt])) (fun u esLoc' esM' tblM' hinv' => hIH u actEp esLoc' esM' tblM' hinv')
        · simp only [Bool.not_eq_true] at hcorr
          rw [runLocCont_corr_false_step C Dh encPt encT idOf ℓ q qep tL par ks P k esLoc winEp hinv.habort_loc hinv.hwin_loc hcorr,
              runSideCont_corr_false_step C Dh encPt encT idOf ℓ q qep tL par false P k esM winEp tblM hinv.habort_M ((eraseSt_win hinv.herase).trans hinv.hwin_loc) ((eraseSt_corrAllowed hinv.herase P).trans hcorr)]
          exact ih none rem' actEp esLoc esM winEp tblM (by simpa using hmx none) (hSendMx none) (hinv.mono_rem (Nat.le_succ rem'))

private theorem phase1_coupling_leAdd (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (oa : Fig8Adv Pt ℓ) :
    ∀ (rem : ℕ) (actEp : ActMap) (esLoc : LocESt Pt ℓ) (esM esL : SideESt Pt ℓ) (winEp : Option ℕ) (tblM tblL : ℕ → SessHSt Pt ℓ),
      oa.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt))) rem →
      oa.IsQueryBoundP (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt) (fun m : Pl ℓ => atomicShortPubB m.1) t = true) 0 →
      CInv true rem actEp esLoc esM esL winEp tblM tblL → LeAdd (rLoc oa esLoc winEp) (rSide false oa esM winEp tblM) (rSide true oa esL winEp tblL) := by
  have hrt := _root_.CryptoVerification.LibsignalSession.signalRoundTripShort_proto
  have hℓB : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ _ hinv; rcases hinv.hwe with rfl; refine leAdd_of_lhs_zero ?_; unfold runLocCont mainParOut; simp
  | query_bind qy k ih =>
    intro rem actEp esLoc esM esL winEp tblM tblL hoa hSend hinv
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hoa; rcases hoa with ⟨hq0, hmx⟩
    obtain ⟨hBad, hSendMx⟩ := badSendMsg_query_bind_step (fun m : Pl ℓ => atomicShortPubB m.1) qy k hSend
    rcases qy with n | t_sm
    · simp only [isGameQuery, ↓reduceIte] at hmx; rw [runLocCont_unif_step, runSideCont_unif_step, runSideCont_unif_step]
      exact leAdd_bind _ fun u _ => ih u rem actEp esLoc esM esL winEp tblM tblL (hmx u) (hSendMx u) hinv
    · simp only [isGameQuery, ↓reduceIte] at hq0 hmx; have hqp : 0 < rem := hq0.resolve_left (by decide); obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hP2 : ∀ u actEp' esLoc' esM' tblM', CInv false rem' actEp' esLoc' esM' esM' none tblM' tblM' → LeOne (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') :=
        fun u actEp' esLoc' esM' tblM' hinv' => phase2_coupling_leOne C Dh encPt encT idOf ℓ q qep tL par ks bs hD hℓ (k u) rem' actEp' esLoc' esM' none tblM' (by simpa using hmx u) (hSendMx u) hinv'
      have hIH : ∀ u actEp' esLoc' esM' esL' tblM' tblL', CInv true rem' actEp' esLoc' esM' esL' none tblM' tblL' → LeAdd (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') (rSide true (k u) esL' none tblL') :=
        fun u actEp' esLoc' esM' esL' tblM' tblL' hinv' => ih u rem' actEp' esLoc' esM' esL' none tblM' tblL' (by simpa using hmx u) (hSendMx u) hinv'
      rcases t_sm with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
      · exact step_transmit_phase1_leAdd_r71tx C Dh encPt encT idOf ℓ q qep tL par ks bs hrt hℓB P pm r
          (atomicShortPubB_imp_shortB (by simpa [CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg] using hBad)) k hinv
          (fun u actEp' esLoc' esM' tblM' _ hinv' => hP2 u actEp' esLoc' esM' tblM' hinv'.swap_false) hIH
      · rw [runLocCont_chall_step, runSideCont_chall_step, runSideCont_chall_step]; exact ih none rem' actEp esLoc esM esL winEp tblM tblL (by simpa using hmx none) (hSendMx none) (hinv.mono_rem (Nat.le_succ rem'))
      · exact step_deliver_leAdd_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs hD hℓ P c k hinv hIH
      · exact step_inject_phase1_leAdd_r71inj C Dh encPt encT idOf ℓ q qep tL par ks bs P c k hinv hIH
      · by_cases hcorr : esLoc.g.corrAllowed P = true
        · by_cases hpl_after : postLeak tL (esLoc.g.afterCorr P) = true
          · exact leAdd_of_le_main (step_corrupt_postLeak_leOne_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs P k hinv hcorr hpl_after (fun u esLoc' esM' tblM' hinv' => hP2 u actEp esLoc' esM' tblM' hinv'))
          · simp only [Bool.not_eq_true] at hpl_after
            exact step_corrupt_phase1_noLeak_r71dc C Dh encPt encT idOf ℓ q qep tL par ks bs P k hinv hcorr hpl_after (fun u esLoc' esM' esL' hinv' => hIH u actEp esLoc' esM' esL' tblM tblL hinv')
        · simp only [Bool.not_eq_true] at hcorr; rcases hinv.hphase1 rfl with ⟨_, hesL, _, _⟩; subst esL
          have hwinM := (eraseSt_win hinv.herase).trans hinv.hwin_loc; have hcorrM := (eraseSt_corrAllowed hinv.herase P).trans hcorr
          rw [runLocCont_corr_false_step C Dh encPt encT idOf ℓ q qep tL par ks P k esLoc winEp hinv.habort_loc hinv.hwin_loc hcorr,
              runSideCont_corr_false_step C Dh encPt encT idOf ℓ q qep tL par false P k esM winEp tblM hinv.habort_M hwinM hcorrM,
              runSideCont_corr_false_step C Dh encPt encT idOf ℓ q qep tL par true P k esM winEp tblL hinv.habort_M hwinM hcorrM]
          exact ih none rem' actEp esLoc esM esM winEp tblM tblL (by simpa using hmx none) (hSendMx none) (hinv.mono_rem (Nat.le_succ rem'))

/-! ## 3. Initial State Coupling -/

private theorem mkParties_coupledInv_unalloc (γA γB : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ0 k0 : BitVec 256)
    (fTblLoc fTblM : ℕ → List (Pt × BitVec 256)) (hfLoc : ∀ t, 0 < t → fTblLoc t = []) (hfM : ∀ t, 0 < t → fTblM t = []) :
    let pLoc := mkParties (T := Pt) γA γB σ0 ((fsN).initSender k0) ((fsN).initReceiver k0)
    let pM := mkParties (T := Pt) γA γB σ0 (Sum.inl ((fsN).initSender k0) : RatchetSenderState (BitVec 256) ⊕ ℕ) (Sum.inl ((fsN).initReceiver k0) : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    let gLoc : LocCtx Pt ℓ := { st := (fun P => match P with | .A => pLoc.1 | .B => pLoc.2), b := false }
    let gM : SideCtx Pt ℓ := { st := (fun P => match P with | .A => pM.1 | .B => pM.2), b := false }
    let esLoc : LocESt Pt ℓ := { g := gLoc, h := { loc := { fTable := fTblLoc }, usedSlot := fun _ => false }, abort := false }
    let esM : SideESt Pt ℓ := { g := gM, h := { fTable := fTblM }, abort := false }
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    CInv true q (fun _ => none) esLoc esM esM none tbl0 tbl0 := by
  intro pLoc pM gLoc gM esLoc esM tbl0
  refine {
    habort_loc := rfl, habort_M := rfl, hwin_loc := rfl, hwe := rfl, herase := rfl
    hep_le := fun Q => by cases Q <;> simp [esLoc, gLoc], hep_sends := fun Q h => by exfalso; cases Q <;> simp [esLoc, gLoc] at h
    hphase1 := fun _ => ⟨rfl, rfl, rfl, fun _ ha => (ha rfl).elim⟩, hphase2 := fun h => Bool.noConfusion h
    hparty_id := fun P => by cases P <;> exact ⟨rfl, rfl⟩, hparty_tcur := fun P => by cases P <;> exact ⟨rfl, rfl⟩, hparty_base := fun P => by cases P <;> exact ⟨rfl, rfl, rfl⟩
    htcur_le := fun P => by cases P <;> simp [esLoc, gLoc, pLoc, mkParties]
    hvR_gt := fun P t ht => by cases P <;> simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties] at ht ⊢ <;> omega
    hvS := fun P => by
      cases P
      · simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties, Party.sendsIn]
      · dsimp only [esLoc, esM, gLoc, gM, pLoc, pM, mkParties]; exact ⟨0, le_rfl, by simp [Party.sendsIn], fun _ => rfl, rfl⟩
    hvR := fun P t => by
      cases P
      · by_cases ht0 : t = 0 <;> simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties, ht0, Party.sendsIn]
      · simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties]
    hcache := fun _ => Or.inl ⟨rfl, rfl⟩
    hfuture := fun t ht => ⟨rfl, rfl, rfl, hfLoc t (by rcases hp : Party.senderOf t with _ | _ <;> simp [esLoc, gLoc, pLoc, mkParties, hp] at ht <;> exact ht),
      hfM t (by rcases hp : Party.senderOf t with _ | _ <;> simp [esLoc, gLoc, pLoc, mkParties, hp] at ht <;> exact ht), rfl⟩
    hact := fun _ _ _ ha => (by cases ha), hunalloc := fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, htrans := fun _ hr => by simp [esLoc, gLoc] at hr }

private theorem mkParties_coupledInv_alloc0 (hvg0 : validGuessBucketParAuth 1 none par 0 = true)
    (γA γB : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ0 kDummy : BitVec 256) (lam : Pt) :
    let pLoc := mkParties (T := Pt) γA γB σ0 ((fsN).initSender (ks 0)) ((fsN).initReceiver (ks 0))
    let pM := mkParties (T := Pt) γA γB σ0 (Sum.inr 0 : RatchetSenderState (BitVec 256) ⊕ ℕ) (Sum.inr 0 : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    let gLoc : LocCtx Pt ℓ := { st := (fun P => match P with | .A => pLoc.1 | .B => pLoc.2), b := false }
    let gM : SideCtx Pt ℓ := { st := (fun P => match P with | .A => pM.1 | .B => pM.2), b := false }
    let esLoc : LocESt Pt ℓ := { g := gLoc, h := { loc := { fTable := Function.update (fun _ => []) 0 [(lam, ks 0)] }, usedSlot := Function.update (fun _ => false) 0 true }, abort := false }
    let esM : SideESt Pt ℓ := { g := gM, h := { fTable := Function.update (fun _ => []) 0 [(lam, kDummy)], sessions := Function.update (fun _ => []) 0 [lam] }, abort := false }
    let actEp0 : ActMap := fun t => if t = 0 then some ((fsN).initSender (ks 0), (fsN).initReceiver (ks 0)) else none
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    CoupledInv C ℓ q qep encT idOf none par ks bs true q actEp0 esLoc esM esM none tbl0 tbl0 := by
  intro pLoc pM gLoc gM esLoc esM actEp0 tbl0
  refine {
    habort_loc := rfl, habort_M := rfl, hwin_loc := rfl, hwe := rfl, herase := rfl
    hep_le := fun Q => by cases Q <;> simp [esLoc, gLoc], hep_sends := fun Q h => by exfalso; cases Q <;> simp [esLoc, gLoc] at h
    hphase1 := fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, hphase2 := fun h => Bool.noConfusion h
    hparty_id := fun P => by cases P <;> exact ⟨rfl, rfl⟩, hparty_tcur := fun P => by cases P <;> exact ⟨rfl, rfl⟩, hparty_base := fun P => by cases P <;> exact ⟨rfl, rfl, rfl⟩
    htcur_le := fun P => by cases P <;> simp [esLoc, gLoc, pLoc, mkParties]
    hvR_gt := fun P t ht => by cases P <;> simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties] at ht ⊢ <;> omega
    hvS := fun P => by
      cases P
      · simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties, Party.sendsIn]
      · dsimp only [esLoc, esM, gLoc, gM, pLoc, pM, mkParties]; exact ⟨0, le_rfl, by simp [Party.sendsIn], fun _ => rfl, by simp [actEp0, sIdxMain, healEpoch]⟩
    hvR := fun P t => by
      cases P
      · by_cases ht0 : t = 0 <;> simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties, actEp0, sIdxMain, healEpoch, ht0, Party.sendsIn]
      · simp [esLoc, esM, gLoc, gM, pLoc, pM, mkParties]
    hcache := fun _ => Or.inl ⟨rfl, rfl⟩
    hfuture := fun t ht => by have hne : t ≠ 0 := by rcases hp : Party.senderOf t with _ | _ <;> simp [esLoc, gLoc, pLoc, mkParties, hp] at ht <;> omega
                              exact ⟨by simp [actEp0, hne], rfl, rfl, by simp [esLoc, hne], by simp [esM, hne], by simp [esM, hne]⟩
    hact := fun t0 ssLoc rsLoc ha => by
      by_cases ht0 : t0 = 0
      · subst ht0; simp only [actEp0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha; rcases ha with ⟨rfl, rfl⟩
        exact ⟨by simp [healEpoch], Nat.zero_le _, hvg0, by simp [esLoc, gLoc, pLoc, mkParties], by simpa [sIdxMain, healEpoch, esM, tbl0] using activeSessInv_init C ℓ encT idOf true (ks 0) (bs 0), fun _ => rfl, rfl⟩
      · simp [actEp0, ht0] at ha
    hunalloc := fun sIdx _ hun => by have hne0 : sIdx ≠ 0 := fun h0 => by subst h0; have := hun 0 (by simp [healEpoch]) (by simp [sIdxMain, healEpoch]); simp [actEp0] at this
                                     exact ⟨by simp [esLoc, hne0], rfl, rfl, fun _ => rfl⟩
    htrans := fun _ hr => by simp [esLoc, gLoc] at hr }

/-! ## 4. Glue Theorem (`localAuthBucketMainPar_le_multiSessRealWinProb_split`) -/

attribute [local irreducible] redFSAuthMultiBucketShallow in
private theorem advBr_offRange (lam : Pt) (B0 : ℕ) (la : Bool) (A : Fig8Adv Pt ℓ) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    (multiSessPubToAD protoSignalCodec ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep true la tL par).eval (fun _ => A) ())).IsQueryBoundP
      (fun t => sessOffRange (mSessMain q qep tL) t = true) 0 := by
  refine multiSessPubToAD_offRange protoSignalCodec _ (mSessMain q qep tL) (isQueryBoundP_sessOffRange_of_ge_zero (mSessMain q qep tL) _ fun idx hidx => ?_)
  exact (redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero ℓ Pt C Dh encPt encT idOf lam q B0 qep true la tL par A hq idx (Or.inl (by dsimp [mSessMain] at hidx; rwa [Nat.mul_comm] at hidx))).of_imp
    fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx

private theorem localAuthBucketMainSlot_eq_init (lam : Pt) (A : Fig8Adv Pt ℓ) :
    simulateQ (keySlotFixedImpl ks) (localAuthBucketMainSlot (dhScheme Dh) (rootPRNG C.F encPt) fsN lam 1 q qep (mSessMain q qep tL) tL par A) =
    (do let kr ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256)); let kc ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
        let p ← simulateQ (keySlotFixedImpl ks) ((rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep (mSessMain q qep tL) tL par 0 false lam ((rootPRNG C.F encPt).init kr)).run {})
        let pLoc := mkParties (T := Pt) ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) p.1.1 ((fsN).initSender p.1.2) ((fsN).initReceiver p.1.2)
        let g : LocCtx Pt ℓ := { st := (fun P => match P with | .A => pLoc.1 | .B => pLoc.2), b := false }
        rLoc A { g, h := p.2 } none) := by
  unfold localAuthBucketMainSlot initLocalMainSlot runLocCont mainParOut
  simp only [StateT.run_bind, StateT.run_pure, stateT_lift_run, bind_assoc, pure_bind]
  rw [simulateQ_bind, sim_sampleT_fixed (α := BitVec 256) ks]; refine bind_congr fun _ => ?_
  rw [simulateQ_bind, sim_sampleT_fixed (α := BitVec 256) ks]; refine bind_congr fun _ => ?_; rw [simulateQ_bind]; rfl

private theorem redFSAuthMultiBucket_eq_init (lam : Pt) (la : Bool) (tbl0 : ℕ → SessHSt Pt ℓ) (A : Fig8Adv Pt ℓ) :
    Prod.fst <$> (simulateQ (pubIN la) (redFSAuthMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) fsN lam 1 qep true la tL par A)).run (fun _ => false, tbl0) =
    (do let kr ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256)); let kc ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
        let p ← (simulateQ (pubIN la) ((rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep tL par 0 false lam ((rootPRNG C.F encPt).init kr)).run {})).run (fun _ => false, tbl0)
        let r := regSessOptMultiBucket (q + 1) true tL 0 p.1.1.2.2 p.1.2
        let ssv0 : RatchetSenderState (BitVec 256) ⊕ ℕ := match r.1 with | none => .inl ((fsN).initSender p.1.1.2.1) | some sIdx => .inr sIdx
        let rsv0 : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ := match r.1 with | none => .inl ((fsN).initReceiver p.1.1.2.1) | some sIdx => .inr sIdx
        let pM := mkParties (T := Pt) ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) p.1.1.1 ssv0 rsv0
        let g0 : SideCtx Pt ℓ := { st := (fun P => match P with | .A => pM.1 | .B => pM.2), b := false }
        Prod.fst <$> (simulateQ (pubIN la) (do
          let (_, es, we) ← (simulateQ (implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL) A).run ({ g := g0, h := r.2, abort := false }, none)
          if la then return es.h.lfWin else return mainParOut 3 tL par es we)).run p.2) := by
  unfold redFSAuthMultiBucket initFSMultiBucketAuth mainParOut
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, stateT_lift_run, ↓reduceIte, bind_assoc, pure_bind]
  rw [simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256)]; simp only [bind_assoc, pure_bind, map_bind]; refine bind_congr fun _ => ?_
  rw [simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256)]; simp only [bind_assoc, pure_bind, map_bind]; refine bind_congr fun _ => ?_
  rw [simulateQ_bind, StateT.run_bind, map_bind]; refine bind_congr fun _ => ?_; congr 1; congr 1; congr 1; refine bind_congr fun ⟨_, _, we⟩ => by cases la <;> cases we <;> rfl

end HopSplit

attribute [local irreducible] redFSAuthMultiBucketShallow in
theorem localAuthBucketMainPar_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes) (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q B0 qep : ℕ)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let AdvBr := fun la =>
      multiSessPubToAD protoSignalCodec
        ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
            true la tL par).eval (fun _ => A) ())
    𝒟[localAuthBucketMainPar (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf AdvBr false +
        multiSessRealWinProb C ℓ encT idOf AdvBr true := by
  intro AdvBr
  have _ := hDh; have _ := hinj; have _ := hdum
  let M_sess := mSessMain q qep tL; let cka := dhScheme Dh; let prng := rootPRNG C.F encPt; let fs := locFS C ℓ encT idOf
  have hA_q : A.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt))) q :=
    hq.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hSendOk : A.IsQueryBoundP (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt) (fun m : Pl ℓ => atomicShortPubB m.1) t = true) 0 :=
    hsh.of_imp fun t ht => by rcases t with _ | ((((_ | _) | _) | _) | _) <;> exact ht
  have hoff : ∀ la, (AdvBr la).IsQueryBoundP (fun t => sessOffRange M_sess t = true) 0 :=
    fun la => advBr_offRange C Dh encPt encT idOf ℓ q qep tL par lam B0 la A hq
  rw [localAuthBucketMainPar_eq_eager_ks cka prng fs lam (0 : BitVec 256) 1 q qep M_sess tL par A]
  suffices hK : ∀ (ks : ℕ → BitVec 256) (bs : ℕ → Bool),
      LeAdd (simulateQ (keySlotFixedImpl ks) (localAuthBucketMainSlot cka prng fs lam 1 q qep M_sess tL par A))
        (Prod.fst <$> (simulateQ (sessLift (fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false))) (AdvBr false)).run (fun i => hInit (bs i) (.seed (ks i))))
        (Prod.fst <$> (simulateQ (sessLift (fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 true))) (AdvBr true)).run (fun i => hInit (bs i) (.seed (ks i)))) by
    have hStep : LeAdd
        (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) (0 : BitVec 256) M_sess >>= fun ks => simulateQ (keySlotFixedImpl ks) (localAuthBucketMainSlot cka prng fs lam 1 q qep M_sess tL par A))
        (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) (0 : BitVec 256) M_sess >>= fun ks => sampleVec ($ᵗ Bool : ProbComp Bool) false M_sess >>= fun bs =>
          Prod.fst <$> (simulateQ (sessLift (fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false))) (AdvBr false)).run (fun i => hInit (bs i) (.seed (ks i))))
        (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) (0 : BitVec 256) M_sess >>= fun ks => sampleVec ($ᵗ Bool : ProbComp Bool) false M_sess >>= fun bs =>
          Prod.fst <$> (simulateQ (sessLift (fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 true))) (AdvBr true)).run (fun i => hInit (bs i) (.seed (ks i)))) :=
      leAdd_bind _ fun ks _ => leAdd_bind_dummy_loc _ fun bs _ => hK ks bs
    exact hStep.trans (add_le_add
      (multiFsEager_le_real (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps M_sess (0 : BitVec 256) false (AdvBr false) (hoff false))
      (multiFsEager_le_real (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps M_sess (0 : BitVec 256) true (AdvBr true) (hoff true)))
  intro ks bs
  let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
  have hSideEq : ∀ la : Bool,
      Prod.fst <$> (simulateQ (sessLift (fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la))) (AdvBr la)).run tbl0 =
      Prod.fst <$> (simulateQ (pubImpl C encT idOf ℓ la) (redFSAuthMultiBucket (q + 1) cka prng fs lam 1 qep true la tL par A)).run (fun _ => false, tbl0) := fun la => by
    dsimp only [AdvBr]; rw [redFSAuthMultiBucket_main_atomic_eq ℓ Pt C Dh encPt encT idOf lam q B0 qep hB0 la tL par A hq hsh, simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
  rw [hSideEq false, hSideEq true, localAuthBucketMainSlot_eq_init C Dh encPt encT idOf ℓ q qep tL par ks lam A,
      redFSAuthMultiBucket_eq_init C Dh encPt encT idOf ℓ q qep tL par lam false tbl0 A,
      redFSAuthMultiBucket_eq_init C Dh encPt encT idOf ℓ q qep tL par lam true tbl0 A]
  refine leAdd_bind _ fun kr _ => leAdd_bind _ fun kc _ => ?_
  cases tL with
  | some l =>
    have hltH : 0 < healEpoch (some l) := by simp [healEpoch]
    have hneH : ¬(0 = healEpoch (some l)) := by simp [healEpoch]
    have hvgF : validGuessBucketParAuth 1 (some l) par 0 = false := by simp [validGuessBucketParAuth, lastLeakGuessAdmissible, healedBy]
    dsimp only [rootLocalMainSlot, rootFSMultiBucketAuth]
    simp only [hvgF, hltH, hneH, Option.isSome_some, beq_iff_eq, Bool.false_eq_true, Bool.true_and, Bool.or_false, not_true_eq_false, ↓reduceIte, Nat.not_lt_zero, decide_false, regSessOptMultiBucket, StateT.run_pure, simulateQ_pure, pure_bind]
    exact phase1_coupling_leAdd C Dh encPt encT idOf ℓ q qep (some l) par ks bs hD hℓ A q (fun _ => none) _ _ _ none tbl0 tbl0 hA_q hSendOk
      (mkParties_coupledInv_unalloc C encT idOf ℓ q qep (some l) par ks bs (cka.initA kc) (cka.initB kc) ((prng.up (prng.init kr) lam).1) ((prng.up (prng.init kr) lam).2) (fun _ => []) (fun _ => []) (fun _ _ => rfl) (fun _ _ => rfl))
  | none =>
    have hMPos : decide (0 < mSessMain q qep none) = true := by rw [decide_eq_true_eq]; dsimp [mSessMain, healEpoch]; exact Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos (qep + 1))
    by_cases hvg0 : validGuessBucketParAuth 1 none par 0 = true
    · have hSlot0 : simulateQ (keySlotFixedImpl ks) ((sampleOrSlot (T := Pt) (Sig := BitVec 256) (K := BitVec 256) (I := Pt) (mSessMain q qep none) true 0).run {}) =
          pure (ks 0, { usedSlot := Function.update (fun _ => false) 0 true }) :=
        sim_slot_pos_run_r71tx ks _ true 0 {} (by simp [hMPos])
      dsimp only [rootLocalMainSlot, rootFSMultiBucketAuth, lookupLocalMainSlotF, lookupMultiBucketF]
      simp only [hvg0, Option.isSome_none, Bool.false_eq_true, Bool.false_and, Bool.or_false, Bool.not_false, Nat.not_lt_zero, decide_false, not_false_eq_true, ↓reduceIte, sIdxMain, healEpoch, Nat.sub_self, Nat.mul_zero, List.lookup_nil, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, stateT_lift_run, bind_assoc, pure_bind]
      rw [simulateQ_bind, hSlot0, simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256), simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256)]
      simp only [simulateQ_pure, StateT.run_pure, regSessOptMultiBucket, regSessMultiBucket, List.not_mem_nil, List.length_nil, Nat.add_zero, ↓reduceIte, bind_assoc, pure_bind, map_bind]
      refine leAdd_bind_dummy_loc _ fun kDummy _ => ?_
      exact phase1_coupling_leAdd C Dh encPt encT idOf ℓ q qep none par ks bs hD hℓ A q _ _ _ _ none tbl0 tbl0 hA_q hSendOk
        (mkParties_coupledInv_alloc0 C encT idOf ℓ q qep par ks bs hvg0 (cka.initA kc) (cka.initB kc) ((prng.up (prng.init kr) lam).1) kDummy lam)
    · simp only [Bool.not_eq_true] at hvg0
      dsimp only [rootLocalMainSlot, rootFSMultiBucketAuth, lookupLocalMainSlotF, lookupMultiBucketF, sampleOrSlot]
      simp only [hvg0, Option.isSome_none, Bool.false_eq_true, Bool.false_and, Bool.or_false, Bool.not_false, healEpoch, Nat.not_lt_zero, decide_false, not_false_eq_true, ↓reduceIte, List.lookup_nil, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, stateT_lift_run, bind_assoc, pure_bind]
      rw [simulateQ_bind, sim_sampleT_fixed (α := BitVec 256) ks, simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256), simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256)]
      simp only [simulateQ_pure, StateT.run_pure, regSessOptMultiBucket, bind_assoc, pure_bind, map_bind]
      refine leAdd_bind _ fun kSample _ => ?_
      exact phase1_coupling_leAdd C Dh encPt encT idOf ℓ q qep none par ks bs hD hℓ A q (fun _ => none) _ _ _ none tbl0 tbl0 hA_q hSendOk
        (mkParties_coupledInv_unalloc C encT idOf ℓ q qep none par ks bs (cka.initA kc) (cka.initB kc) ((prng.up (prng.init kr) lam).1) kSample
          (Function.update (fun _ => []) 0 [(lam, kSample)]) (Function.update (fun _ => []) 0 [(lam, kSample)]) (fun t ht => by simp [Nat.ne_of_gt ht]) (fun t ht => by simp [Nat.ne_of_gt ht]))

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSplit
