/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedSeed
import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedSendRec

public section

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD.Thm5 (hp)
open _root_.CryptoGames.SM (GameState Record)
open _root_.CryptoGames.SM.Engine (Ctx VP)
open _root_.CryptoGames.SM.Construction (Header healEpoch sampleT FSMultiSpec FSMultiBook)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  LibsignalCiphertextWithSalt32 lAeadR lChainPRG lIdeal lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps rustLenBound)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  lookupMultiBucketF regSessOptMultiBucket validGuessBucketParAuth rootFSMultiBucketAuth
  hooksFSMultiBucketAuth implFSMultiBucketAuth)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (mSessMain
  healedBy_of_not_postLeak LeAdd leAdd_bind pubFsMultiImpl pubFsMultiImpl_inl_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux (sIdxForged
  sIdxForged_inj CompUnhealed compUnhealed_epMgmt compUnhealed_record locEpochInv_send SessHSt
  forgedSessInv_transmit)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedSeed (forgedOut
  LocalForgedSlotState ForgedSlotHM sampleOrSlotF lookupLocalForgedSlotF rootLocalForgedSlot
  hooksLocalForgedSlot keySlotFixedImplF)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow (isTargetEp
  isTargetEp_imp sendsIn_exclusive run_sampleT_fixedF run_sampleT_inl_gen eraseCtxSt
  eraseCtxSt_safeCh eraseCtxSt_record VPAlign Fig8Γ Fig8Sig Fig8K Fig8SS Fig8RS Fig8E SlotES
  MultiES HookTableInv modify_run hookTableInv_mono_rem ForgedPhase1Inv sampleOrSlotF_false_run
  lookup_off_step hmTargetM lookup_target_step runLocForged runSideForged epMgmt_leaks_tL)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr (
  liftFSMultiBucket_transmit_run)


abbrev locFsOf {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  lFS C protoSignalCodec ℓ encT idOf maxForwardJumps

abbrev hkLocOf {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) :=
  hooksLocalForgedSlot (dhScheme Dh) (rootPRNG C.F encPt) (locFsOf C ℓ encT idOf)
    (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par

abbrev hkMOf {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :=
  hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
    (locFsOf C ℓ encT idOf) 1 qep false tL par la

abbrev pubImplOf {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :=
  pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la))

abbrev fsSendStepSlot {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (s₁Loc : Ctx (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS (LibsignalMsgPublicPart × Plain ℓ) Fig8E)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ)
    (vpLoc1 : VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS) :
    ForgedSlotHM Pt Fig8Sig Fig8K Pt (Option (VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS × Fig8C Pt)) :=
  let h : Header Pt := (vpLoc1.tcur, vpLoc1.curCkaMsg)
  match vpLoc1.vS with
  | none => pure (some (vpLoc1, (h, default)))
  | some v => do
    match ← (hkLocOf C Dh encPt encT idOf ℓ q qep tL par).fsSend s₁Loc P vpLoc1.tcur v h m none with
    | none => pure none
    | some (v', e) => pure (some ({ vpLoc1 with vS := some v' }, (h, e)))

abbrev fsSendStepM {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (s₁M : Ctx (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (LibsignalMsgPublicPart × Plain ℓ) Fig8E)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ)
    (vpM1 : VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ)) :
    _root_.CryptoGames.SM.Engine.HM
      (FSMultiSpec Fig8SS Fig8RS Pt (LibsignalMsgPublicPart × Plain ℓ) Fig8E)
      (FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E)
      (Option (VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) × Fig8C Pt)) :=
  let h : Header Pt := (vpM1.tcur, vpM1.curCkaMsg)
  match vpM1.vS with
  | none => pure (some (vpM1, (h, default)))
  | some v => do
    match ← (hkMOf C Dh encPt encT idOf ℓ q qep tL par la).fsSend s₁M P vpM1.tcur v h m none with
    | none => pure none
    | some (v', e) => pure (some ({ vpM1 with vS := some v' }, (h, e)))


theorem fsSend_record_coupled
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (q qep rem' : ℕ) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256)
    {ssMap : ℕ → Fig8SS} {rsMap : ℕ → Fig8RS}
    {esLoc : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : ForgedPhase1Inv ℓ Pt C encT idOf q qep (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hshort : m.1.shortB = true)
    {s₁Loc : Ctx (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS (LibsignalMsgPublicPart × Plain ℓ) Fig8E}
    {s₁M : Ctx (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (LibsignalMsgPublicPart × Plain ℓ) Fig8E}
    (hepLoc : esLoc.g.epMgmt 3 qep P r.isSome = some s₁Loc)
    (hctx₁ : eraseCtxSt s₁M = eraseCtxSt s₁Loc)
    (hstLoc1 : s₁Loc.st = esLoc.g.st)
    (hstM1 : s₁M.st = esM.g.st)
    (hpl₁ : postLeak tL s₁Loc = false)
    (vpLoc1 : VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS)
    (vpM1 : VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ))
    (hLoc1 : LocalForgedSlotState Pt Fig8Sig Fig8K Pt)
    (hM1 : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E)
    (hvp1 : VPAlign q qep rem' tL par ssMap rsMap P vpLoc1 vpM1)
    (htcur_ep : vpLoc1.tcur = s₁Loc.epoch P)
    (hsends1 : P.sendsIn vpLoc1.tcur = true)
    (htcur_ge : (esLoc.g.st P).tcur ≤ vpLoc1.tcur)
    (htcur_form : vpLoc1.tcur =
      if P.sendsIn ((s₁Loc.st P).tcur + 1) then (s₁Loc.st P).tcur + 1 else (s₁Loc.st P).tcur)
    (htbl1 : HookTableInv Pt q qep rem' tL par ks hLoc1 hM1)
    (hbook1 : hM1.book = esM.h.book)
    (k : Option (Fig8C Pt) →
      OracleComp (unifSpec + _root_.CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (ih : ∀ u {ssMap' rsMap' esLoc' esM' tblM' tblL'},
      ForgedPhase1Inv ℓ Pt C encT idOf q qep rem' tL par ks ssMap' rsMap' esLoc' esM' tblM' tblL' →
      LeAdd (runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k u) esLoc' none)
        (runSideForged C Dh encPt encT idOf ℓ q qep tL par false (k u) esM' none tblM')
        (runSideForged C Dh encPt encT idOf ℓ q qep tL par true (k u) esM' none tblL')) :
    LeAdd
      (simulateQ (keySlotFixedImplF ks)
        ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m vpLoc1).run hLoc1) >>=
        fun p =>
          match p.1 with
          | none => runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k none)
              { esLoc with h := p.2, abort := true } none
          | some (st', ct) =>
            let recE : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
              ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩
            runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k (some ct))
              { esLoc with g := s₁Loc.record 3 P st' recE false, h := p.2 } none)
      (((simulateQ (pubImplOf C ℓ encT idOf false)
        ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par false s₁M P m vpM1).run hM1)).run
          (fun _ => false, tblM)) >>=
        fun q0 =>
          Prod.fst <$> (simulateQ (pubImplOf C ℓ encT idOf false) do
            let (u, es1, we1) := match q0.1.1 with
              | none => (none, { esM with h := q0.1.2, abort := true }, none)
              | some (st', ct) =>
                let recE : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
                  ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩
                (some ct, { esM with g := s₁M.record 3 P st' recE false, h := q0.1.2 }, none)
            let (_, es, winEp) ←
              (simulateQ (implFSMultiBucketAuth (hkMOf C Dh encPt encT idOf ℓ q qep tL par false)
                1 qep (locFsOf C ℓ encT idOf).maxSkip false tL) (k u)).run (es1, we1)
            if false then return es.h.lfWin else return forgedOut 3 tL par es winEp).run q0.2)
      (((simulateQ (pubImplOf C ℓ encT idOf true)
        ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par true s₁M P m vpM1).run hM1)).run
          (fun _ => false, tblL)) >>=
        fun q0 =>
          Prod.fst <$> (simulateQ (pubImplOf C ℓ encT idOf true) do
            let (u, es1, we1) := match q0.1.1 with
              | none => (none, { esM with h := q0.1.2, abort := true }, none)
              | some (st', ct) =>
                let recE : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
                  ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩
                (some ct, { esM with g := s₁M.record 3 P st' recE false, h := q0.1.2 }, none)
            let (_, es, winEp) ←
              (simulateQ (implFSMultiBucketAuth (hkMOf C Dh encPt encT idOf ℓ q qep tL par true)
                1 qep (locFsOf C ℓ encT idOf).maxSkip false tL) (k u)).run (es1, we1)
            if true then return es.h.lfWin else return forgedOut 3 tL par es winEp).run q0.2) := by
  let locFs := locFsOf C ℓ encT idOf
  let hkLoc := hkLocOf C Dh encPt encT idOf ℓ q qep tL par
  let hkM := hkMOf C Dh encPt encT idOf ℓ q qep tL par
  let pubImpl := pubImplOf C ℓ encT idOf
  let stepSlot := fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m vpLoc1
  let stepM := fun la => fsSendStepM C Dh encPt encT idOf ℓ q qep tL par la s₁M P m vpM1
  have hepM_ep : s₁M.epoch = s₁Loc.epoch := congrArg GameState.epoch hctx₁
  have hidxM_eq : s₁M.idx = s₁Loc.idx := congrArg GameState.idx hctx₁
  have hwin1 : s₁Loc.win = false := by
    unfold GameState.epMgmt GameState.leak at hepLoc
    split_ifs at hepLoc <;> injection hepLoc with hs <;> subst hs <;> exact hinv.not_win
  have htL1 : ∀ cur, s₁Loc.tL = some cur → ∃ lk ∈ s₁Loc.leaks, cur = lk := epMgmt_leaks_tL hinv.leaks_tL hepLoc
  have hcu1 : CompUnhealed s₁Loc := compUnhealed_epMgmt hinv.comp_unhealed hepLoc
  let hdr : Header Pt := (vpLoc1.tcur, vpLoc1.curCkaMsg)
  have hhdrM : (vpM1.tcur, vpM1.curCkaMsg) = hdr := by simp [hdr, hvp1.tcur_eq, hvp1.cka_eq]
  have hrec_base : ∀ (ssMap' : ℕ → Fig8SS) (stL' : VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS)
      (stM' : VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ)) (ct : Fig8C Pt)
      (hM' : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (tblM' tblL' : ℕ → SessHSt Pt ℓ),
      stL'.id = P → stL'.tcur = vpLoc1.tcur → ct.1.1 = stL'.tcur →
      (∀ Q, Q = P → VPAlign q qep rem' tL par ssMap' rsMap Q stL' stM') →
      (∀ Q, Q ≠ P → VPAlign q qep rem' tL par ssMap' rsMap Q (esLoc.g.st Q) (esM.g.st Q)) →
      HookTableInv Pt q qep rem' tL par ks hLoc1 hM' →
      (∀ t1 idx1, isTargetEp qep tL par t1 = true → idx1 < q →
        (∀ R, R.sendsIn t1 = true → ((s₁Loc.record 3 P stL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false).st R).tcur < t1) →
        ssMap' (sIdxForged q tL t1 idx1) = locFs.initSender (ks (sIdxForged q tL t1 idx1))) →
      (∀ s1, BucketFSAuthBridgeForgedAux.ForgedSessInv C ℓ encT idOf (ks s1) (ssMap' s1) (rsMap s1)
        ((hM'.book s1).getD {}) (tblM' s1) (tblL' s1)) →
      ForgedPhase1Inv ℓ Pt C encT idOf q qep rem' tL par ks ssMap' rsMap
        { esLoc with g := s₁Loc.record 3 P stL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := hLoc1 }
        { esM with g := s₁M.record 3 P stM' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := hM' }
        tblM' tblL' :=
    fun ssMap' stL' stM' ct hM' tblM' tblL' hidL htcurL hctEp hvpP hvpO hhtbl hssF hsess =>
      { not_abort := hinv.not_abort
        not_win := by simp [GameState.record, hwin1]
        not_pl := by simpa [GameState.record, postLeak] using hpl₁
        ctx_eq := eraseCtxSt_record hctx₁
        loc_epoch := locEpochInv_send m hinv.loc_epoch hepLoc hidL (htcurL.trans htcur_form) hctEp
        comp_unhealed := compUnhealed_record hcu1 ⟨rfl, rfl⟩
        leaks_tL := fun cur hcur => by simpa [GameState.record] using htL1 cur (by simpa [GameState.record] using hcur)
        vp_align := fun Q => by
          simp only [GameState.record]
          by_cases hQ : Q = P
          · subst hQ; simpa using hvpP Q rfl
          · simpa [Function.update_of_ne hQ, hstLoc1, hstM1] using hvpO Q hQ
        htbl := hhtbl
        ss_fresh := hssF
        rs_fresh := fun t1 idx1 htar1 hi1 hall =>
          hinv.rs_fresh t1 idx1 htar1 hi1 fun R hR => by
            have h1 := hall R hR; simp only [GameState.record] at h1
            by_cases hRP : R = P
            · subst hRP; simp only [Function.update_self] at h1; omega
            · simpa [Function.update_of_ne hRP, hstLoc1] using h1
        sess_inv := hsess }
  have hss_same : ∀ (stL' : VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS) (ct : Fig8C Pt),
      stL'.tcur = vpLoc1.tcur →
      ∀ t1 idx1, isTargetEp qep tL par t1 = true → idx1 < q →
      (∀ R, R.sendsIn t1 = true → ((s₁Loc.record 3 P stL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false).st R).tcur < t1) →
      ssMap (sIdxForged q tL t1 idx1) = locFs.initSender (ks (sIdxForged q tL t1 idx1)) :=
    fun stL' ct htL t1 idx1 htar1 hi1 hall =>
      hinv.ss_fresh t1 idx1 htar1 hi1 fun R hR => by
        have h1 := hall R hR; simp only [GameState.record] at h1
        by_cases hRP : R = P
        · subst hRP; simp only [Function.update_self] at h1; omega
        · simpa [Function.update_of_ne hRP, hstLoc1] using h1
  have hvpO_same : ∀ Q, Q ≠ P → VPAlign q qep rem' tL par ssMap rsMap Q (esLoc.g.st Q) (esM.g.st Q) :=
    fun Q _ => let hv := hinv.vp_align Q; { hv with tcur_rem := by have := hv.tcur_rem; omega }
  rcases hvp1.vS_align with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ |
      ⟨tS, idx, hidx, htS_le, hheS, htarS, hsendsS, htS_eq_fn, hv1, hv2⟩
  · dsimp only [stepSlot, stepM, fsSendStepSlot, fsSendStepM]
    simp only [hhdrM, hv1, hv2, StateT.run_pure, simulateQ_pure, pure_bind, hepM_ep, hidxM_eq]
    exact ih (some (hdr, default)) (ssMap' := ssMap) (rsMap' := rsMap)
      (hrec_base ssMap vpLoc1 vpM1 (hdr, default) hM1 tblM tblL hvp1.id_loc rfl rfl
        (fun _ hQ => hQ ▸ hvp1) hvpO_same htbl1 (hss_same vpLoc1 _ rfl) (fun s1 => by rw [hbook1]; exact hinv.sess_inv s1))
  · let o := locFs.send ss hdr m
    dsimp only [stepSlot, stepM, fsSendStepSlot, fsSendStepM, hkLoc, hkM, hkLocOf, hkMOf,
      hooksLocalForgedSlot, hooksFSMultiBucketAuth]
    simp only [hhdrM, hv1, hv2, StateT.run_pure, simulateQ_pure, pure_bind, hepM_ep, hidxM_eq]
    exact ih (some (hdr, o.2)) (ssMap' := ssMap) (rsMap' := rsMap)
      (hrec_base ssMap { vpLoc1 with vS := some o.1 } { vpM1 with vS := some (.inl o.1) } (hdr, o.2)
        hM1 tblM tblL hvp1.id_loc rfl rfl (fun _ hQ => hQ ▸ { hvp1 with vS_align := Or.inr (Or.inl ⟨o.1, rfl, rfl⟩) })
        hvpO_same htbl1 (hss_same _ _ rfl) (fun s1 => by rw [hbook1]; exact hinv.sess_inv s1))
  · have htS : tS = vpLoc1.tcur := htS_eq_fn hsends1
    let sIdx := sIdxForged q tL tS idx
    rcases isTargetEp_imp htarS with ⟨_, _, _, _, _, hhS, _, _, _, _⟩
    have hsafeLoc : s₁Loc.safeCh 3 P = true := by
      unfold GameState.safeCh; rw [← htcur_ep, ← htS]; exact healedBy_of_not_postLeak tL s₁Loc tS hpl₁ hhS
    have hsafeM : s₁M.safeCh 3 P = true := (eraseCtxSt_safeCh hctx₁).trans hsafeLoc
    let o := locFs.send (ssMap sIdx) hdr m
    let bk := (esM.h.book sIdx).getD {}
    let bk' : FSMultiBook Pt Fig8E := { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
    have hℓ_bound : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
    rcases forgedSessInv_transmit C signalRoundTripShort_proto ℓ hℓ_bound encT idOf
        (hinv.sess_inv sIdx) hdr m hshort with ⟨sM', sL', htrM, htrL, hsinv'⟩
    have hSlot_run : simulateQ (keySlotFixedImplF ks) (stepSlot.run hLoc1) =
        pure (some ({ vpLoc1 with vS := some o.1 }, (hdr, o.2)), hLoc1) := by
      have hv1' : vpLoc1.vS = some (ssMap sIdx) := hv1
      dsimp only [stepSlot, fsSendStepSlot, hkLoc, hkLocOf, hooksLocalForgedSlot]
      simp only [hv1', StateT.run_pure, simulateQ_pure, pure_bind]; rfl
    let hM2 : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E :=
      { hM1 with book := Function.update hM1.book sIdx (some bk') }
    have hSide_run : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ),
        (CryptoGames.FSAEAD.Thm5.transmitHWith (lIdeal C protoSignalCodec ℓ encT)
          (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la)
          (CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F))
          (none : Option (CryptoGames.FSAEAD.Thm5.SpecialOps _ _ _ ProbComp))
          ((hdr, m.1), m.2)).run (tbl sIdx) = pure (some o.2, s') →
        ((simulateQ (pubImpl la) ((stepM la).run hM1)).run (fun _ => false, tbl)) =
          pure ((some ({ vpM1 with vS := some (.inr sIdx) }, (hdr, o.2)), hM2),
            (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' htr => by
      have hv2' : vpM1.vS = some (.inr sIdx) := hv2
      dsimp only [stepM, fsSendStepM, hkM, hkMOf, pubImpl, pubImplOf, hooksFSMultiBucketAuth]
      simp only [hhdrM, hv2', StateT.run_bind, StateT.run_get, pure_bind, hsafeM,
        Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        simulateQ_bind, bind_assoc,
        liftFSMultiBucket_transmit_run C ℓ encT idOf la sIdx hdr m hM1 tbl htr,
        modify_run, StateT.run_pure, simulateQ_pure]
      simp only [hM2, bk', bk, hbook1]
    rw [hSlot_run, hSide_run false tblM sM' htrM, hSide_run true tblL sL' htrL]
    simp only [pure_bind, hepM_ep, hidxM_eq]
    refine ih (some (hdr, o.2)) (ssMap' := Function.update ssMap sIdx o.1) (rsMap' := rsMap)
      (tblM' := Function.update tblM sIdx sM') (tblL' := Function.update tblL sIdx sL')
      (hrec_base _ { vpLoc1 with vS := some o.1 } { vpM1 with vS := some (.inr sIdx) } (hdr, o.2) hM2 _ _
        hvp1.id_loc rfl rfl
        (fun _ hQ => hQ ▸ { hvp1 with vS_align := Or.inr (Or.inr ⟨tS, idx, hidx, htS_le, hheS, htarS, hsendsS, htS_eq_fn, by simp [sIdx], rfl⟩) })
        (fun Q hQ => let hv := hinv.vp_align Q; { hv with
          tcur_rem := by have := hv.tcur_rem; omega
          vS_align := by
            rcases hv.vS_align with h1 | h2 | ⟨tQ, idxQ, hiQ, htQ_le, hheQ, htarQ, hsendsQ, hfnQ, hvQ1, hvQ2⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · have hne_t : tQ ≠ tS := fun he => hQ (sendsIn_exclusive hsendsQ (he ▸ hsendsS))
              have hne_s : sIdxForged q tL tQ idxQ ≠ sIdx := fun hs => hne_t (sIdxForged_inj hheQ hheS hiQ hidx hs).1
              exact Or.inr (Or.inr ⟨tQ, idxQ, hiQ, htQ_le, hheQ, htarQ, hsendsQ, hfnQ, by simpa [Function.update_of_ne hne_s] using hvQ1, hvQ2⟩) })
        { htbl1 with }
        (fun t1 idx1 htar1 hi1 hall => by
          rcases isTargetEp_imp htar1 with ⟨_, _, _, _, _, _, hhe1, _, _, _⟩
          have hne_t : t1 ≠ tS := by intro he; subst he; have hlt := hall P hsendsS; simp [GameState.record, htS] at hlt
          have hne_s : sIdxForged q tL t1 idx1 ≠ sIdx := fun hs => hne_t (sIdxForged_inj hhe1 hheS hi1 hidx hs).1
          rw [Function.update_of_ne hne_s]; exact hss_same { vpLoc1 with vS := some o.1 } (hdr, o.2) rfl t1 idx1 htar1 hi1 hall)
        (fun s1 => by
          by_cases hs : s1 = sIdx
          · subst hs; simpa [hM2] using hsinv'
          · simpa [hM2, Function.update_of_ne hs, hbook1] using hinv.sess_inv s1))


set_option maxHeartbeats 400000 in
theorem vSend_start_coins_forged
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (q qep rem' : ℕ) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256)
    {ssMap : ℕ → Fig8SS} {rsMap : ℕ → Fig8RS}
    {esLoc : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hinv : ForgedPhase1Inv ℓ Pt C encT idOf q qep (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hshort : m.1.shortB = true)
    {s₁Loc : Ctx (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS (LibsignalMsgPublicPart × Plain ℓ) Fig8E}
    {s₁M : Ctx (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (LibsignalMsgPublicPart × Plain ℓ) Fig8E}
    (hepLoc : esLoc.g.epMgmt 3 qep P r.isSome = some s₁Loc)
    (hctx₁ : eraseCtxSt s₁M = eraseCtxSt s₁Loc)
    (hstLoc1 : s₁Loc.st = esLoc.g.st)
    (hstM1 : s₁M.st = esM.g.st)
    (hpl₁ : postLeak tL s₁Loc = false)
    (hsends : P.sendsIn ((esLoc.g.st P).tcur + 1) = true)
    (hep_t0 : s₁Loc.epoch P = (esLoc.g.st P).tcur + 1)
    (k : Option (Fig8C Pt) →
      OracleComp (unifSpec + _root_.CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (ih : ∀ u {ssMap' rsMap' esLoc' esM' tblM' tblL'},
      ForgedPhase1Inv ℓ Pt C encT idOf q qep rem' tL par ks ssMap' rsMap' esLoc' esM' tblM' tblL' →
      LeAdd (runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k u) esLoc' none)
        (runSideForged C Dh encPt encT idOf ℓ q qep tL par false (k u) esM' none tblM')
        (runSideForged C Dh encPt encT idOf ℓ q qep tL par true (k u) esM' none tblL'))
    (c0 : BitVec 256) :
    let locFs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let hkM := fun (la : Bool) =>
      hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) locFs 1 qep false tL par la
    let pubImpl := fun (la : Bool) =>
      pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la))
    let vpLoc := esLoc.g.st P
    let vpM := esM.g.st P
    let t0 := vpLoc.tcur + 1
    LeAdd
      (simulateQ (keySlotFixedImplF ks)
        ((rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
          (mSessMain q qep tL) tL par t0 false ((dhScheme Dh).send vpLoc.γ c0).2.2 vpLoc.root).run esLoc.h) >>=
        fun r0 =>
          simulateQ (keySlotFixedImplF ks)
            ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m
              { vpLoc with tcur := t0, γ := ((dhScheme Dh).send vpLoc.γ c0).1,
                           curCkaMsg := some ((dhScheme Dh).send vpLoc.γ c0).2.1, root := r0.1.1,
                           vS := some (locFs.initSender r0.1.2) }).run
              { r0.2 with loc := { r0.2.loc with
                  cache := Function.update r0.2.loc.cache t0
                    (some (((dhScheme Dh).send vpLoc.γ c0).2.1, r0.1.1, r0.1.2)) } }) >>=
          fun p =>
            match p.1 with
            | none => runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k none)
                { esLoc with h := p.2, abort := true } none
            | some (st', ct) =>
              let recE : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
                ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩
              runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k (some ct))
                { esLoc with g := s₁Loc.record 3 P st' recE false, h := p.2 } none)
      (((simulateQ (pubImpl false)
        (StateT.run (do
            let (σ', kVal, sid) ← rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep tL par t0 false
              ((dhScheme Dh).send vpLoc.γ c0).2.2 vpLoc.root
            let s1 ← get
            let (optIdx, s2) := regSessOptMultiBucket (q + 1) false tL t0 sid s1
            set ({ s2 with cache := Function.update s2.cache t0 (some (((dhScheme Dh).send vpLoc.γ c0).2.1, σ', kVal, optIdx)) })
            let ssv : Fig8SS ⊕ ℕ := match optIdx with
              | none => .inl (locFs.initSender kVal)
              | some sIdx => .inr sIdx
            return ({ vpM with tcur := t0, γ := ((dhScheme Dh).send vpLoc.γ c0).1,
                               curCkaMsg := some ((dhScheme Dh).send vpLoc.γ c0).2.1, root := σ',
                               vS := some ssv } : VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ))) esM.h)).run
          (fun _ => false, tblM)) >>=
        fun p1 =>
          (((simulateQ (pubImpl false)
            ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par false s₁M P m p1.1.1).run p1.1.2)).run p1.2) >>=
          fun q0 =>
            Prod.fst <$> (simulateQ (pubImpl false) do
              let (u, es1, we1) := match q0.1.1 with
                | none => (none, { esM with h := q0.1.2, abort := true }, none)
                | some (st', ct) =>
                  let recE : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
                    ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩
                  (some ct, { esM with g := s₁M.record 3 P st' recE false, h := q0.1.2 }, none)
              let (_, es, winEp) ←
                (simulateQ (implFSMultiBucketAuth (hkM false) 1 qep locFs.maxSkip false tL) (k u)).run (es1, we1)
              if false then return es.h.lfWin else return forgedOut 3 tL par es winEp).run q0.2))
      (((simulateQ (pubImpl true)
        (StateT.run (do
            let (σ', kVal, sid) ← rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep tL par t0 false
              ((dhScheme Dh).send vpLoc.γ c0).2.2 vpLoc.root
            let s1 ← get
            let (optIdx, s2) := regSessOptMultiBucket (q + 1) false tL t0 sid s1
            set ({ s2 with cache := Function.update s2.cache t0 (some (((dhScheme Dh).send vpLoc.γ c0).2.1, σ', kVal, optIdx)) })
            let ssv : Fig8SS ⊕ ℕ := match optIdx with
              | none => .inl (locFs.initSender kVal)
              | some sIdx => .inr sIdx
            return ({ vpM with tcur := t0, γ := ((dhScheme Dh).send vpLoc.γ c0).1,
                               curCkaMsg := some ((dhScheme Dh).send vpLoc.γ c0).2.1, root := σ',
                               vS := some ssv } : VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ))) esM.h)).run
          (fun _ => false, tblL)) >>=
        fun p1 =>
          (((simulateQ (pubImpl true)
            ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par true s₁M P m p1.1.1).run p1.1.2)).run p1.2) >>=
          fun q0 =>
            Prod.fst <$> (simulateQ (pubImpl true) do
              let (u, es1, we1) := match q0.1.1 with
                | none => (none, { esM with h := q0.1.2, abort := true }, none)
                | some (st', ct) =>
                  let recE : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
                    ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩
                  (some ct, { esM with g := s₁M.record 3 P st' recE false, h := q0.1.2 }, none)
              let (_, es, winEp) ←
                (simulateQ (implFSMultiBucketAuth (hkM true) 1 qep locFs.maxSkip false tL) (k u)).run (es1, we1)
              if true then return es.h.lfWin else return forgedOut 3 tL par es winEp).run q0.2)) := by
  intro locFs hkM pubImpl vpLoc vpM t0
  have hvp := hinv.vp_align P
  have ht0_pos : 1 ≤ t0 := Nat.succ_le_succ (Nat.zero_le _)
  have hrun_sim_bind : ∀ {α β : Type} (la : Bool)
      (m1 : OracleComp (unifSpec + FSMultiSpec Fig8SS Fig8RS Pt (LibsignalMsgPublicPart × Plain ℓ) Fig8E) α)
      (m2 : α → OracleComp (unifSpec + FSMultiSpec Fig8SS Fig8RS Pt (LibsignalMsgPublicPart × Plain ℓ) Fig8E) β)
      (st : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)),
      (simulateQ (pubImpl la) (m1 >>= m2)).run st =
        ((simulateQ (pubImpl la) m1).run st >>= fun p => (simulateQ (pubImpl la) (m2 p.1)).run p.2) :=
    fun _ _ _ _ => by rw [simulateQ_bind, StateT.run_bind]
  let cOut := (dhScheme Dh).send vpLoc.γ c0
  let T' := cOut.2.1; let ik0 := cOut.2.2; let σ0 := vpLoc.root
  let kLocPost (p : Option (VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS × Fig8C Pt) × LocalForgedSlotState Pt Fig8Sig Fig8K Pt) : ProbComp Bool :=
    match p.1 with
    | none => runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k none) { esLoc with h := p.2, abort := true } none
    | some (st', ct) => runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k (some ct))
        { esLoc with g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := p.2 } none
  let kSidePost (la : Bool)
      (q0 : (Option (VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) × Fig8C Pt) × FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) ×
        ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) : ProbComp Bool :=
    Prod.fst <$> (simulateQ (pubImpl la) do
      let (u, es1, we1) := match q0.1.1 with
        | none => (none, { esM with h := q0.1.2, abort := true }, none)
        | some (st', ct) => (some ct, { esM with g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := q0.1.2 }, none)
      let (_, es, winEp) ← (simulateQ (implFSMultiBucketAuth (hkM la) 1 qep locFs.maxSkip false tL) (k u)).run (es1, we1)
      if la then return es.h.lfWin else return forgedOut 3 tL par es winEp).run q0.2
  let stepM0 : _root_.CryptoGames.SM.Engine.HM (FSMultiSpec Fig8SS Fig8RS Pt (LibsignalMsgPublicPart × Plain ℓ) Fig8E)
      (FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ)) := do
    let (σ', kVal, sid) ← rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep tL par t0 false ik0 σ0
    let s1 ← get
    let (optIdx, s2) := regSessOptMultiBucket (q + 1) false tL t0 sid s1
    set ({ s2 with cache := Function.update s2.cache t0 (some (T', σ', kVal, optIdx)) })
    let ssv : Fig8SS ⊕ ℕ := match optIdx with | none => .inl (locFs.initSender kVal) | some sIdx => .inr sIdx
    return { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ssv }
  have hleAdd_of_eq : ∀ {a1 a2 b1 b2 c1 c2 : ProbComp Bool}, LeAdd a2 b2 c2 → a1 = a2 → b1 = b2 → c1 = c2 → LeAdd a1 b1 c1 := by
    rintro _ _ _ _ _ _ h rfl rfl rfl; exact h
  have hEqL : ∀ (mx : ProbComp _), (mx >>= kLocPost) = (mx >>= fun p => match p.1 with
      | none => runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k none) { esLoc with h := p.2, abort := true } none
      | some (st', ct) => runLocForged C Dh encPt encT idOf ℓ q qep tL par ks (k (some ct))
          { esLoc with g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := p.2 } none) :=
    fun _ => congrArg (Bind.bind _) (funext fun _ => rfl)
  have hEqS : ∀ (la : Bool) (mx : ProbComp _), (mx >>= kSidePost la) = (mx >>= fun q0 =>
      Prod.fst <$> (simulateQ (pubImpl la) do
        let (u, es1, we1) := match q0.1.1 with
          | none => (none, { esM with h := q0.1.2, abort := true }, none)
          | some (st', ct) => (some ct, { esM with g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := q0.1.2 }, none)
        let (_, es, winEp) ← (simulateQ (implFSMultiBucketAuth (hkM la) 1 qep locFs.maxSkip false tL) (k u)).run (es1, we1)
        if la then return es.h.lfWin else return forgedOut 3 tL par es winEp).run q0.2) :=
    fun _ _ => congrArg (Bind.bind _) (funext fun _ => rfl)
  have hfin_call : ∀ (σ' : Fig8Sig) (kL : Fig8K) (ssvM : Fig8SS ⊕ ℕ) (kM : Fig8K) (optIdx : Option ℕ)
      (hLoc' : LocalForgedSlotState Pt Fig8Sig Fig8K Pt) (hM' : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E)
      (hbook' : hM'.book = esM.h.book)
      (hvs : BucketFSAuthBridgeForgedShallow.VSAlign q qep tL par ssMap P t0 (some (locFs.initSender kL)) (some ssvM))
      (htbl_upd : HookTableInv Pt q qep rem' tL par ks
        { hLoc' with loc := { hLoc'.loc with cache := Function.update hLoc'.loc.cache t0 (some (T', σ', kL)) } }
        { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kM, optIdx)) }),
      LeAdd
        (simulateQ (keySlotFixedImplF ks)
          ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m
            { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some (locFs.initSender kL) }).run
            { hLoc' with loc := { hLoc'.loc with cache := Function.update hLoc'.loc.cache t0 (some (T', σ', kL)) } }) >>= kLocPost)
        (((simulateQ (pubImpl false)
          ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par false s₁M P m
            { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ssvM }).run
            { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kM, optIdx)) })).run (fun _ => false, tblM)) >>= kSidePost false)
        (((simulateQ (pubImpl true)
          ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par true s₁M P m
            { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ssvM }).run
            { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kM, optIdx)) })).run (fun _ => false, tblL)) >>= kSidePost true) :=
    fun σ' kL ssvM kM optIdx hLoc' hM' hbook' hvs htbl_upd =>
      hleAdd_of_eq
        (fsSend_record_coupled C Dh encPt encT idOf ℓ hℓ q qep rem' tL par ks hinv P m r hshort
          hepLoc hctx₁ hstLoc1 hstM1 hpl₁
          { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some (locFs.initSender kL) }
          { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ssvM }
          { hLoc' with loc := { hLoc'.loc with cache := Function.update hLoc'.loc.cache t0 (some (T', σ', kL)) } }
          { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kM, optIdx)) }
          { id_loc := hvp.id_loc, id_m := hvp.id_m, γ_eq := rfl, root_eq := rfl, cka_eq := rfl, tcur_eq := rfl
            tcur_rem := by have := hvp.tcur_rem; dsimp only [vpLoc, t0] at *; omega
            vR_gt := fun t ht => hvp.vR_gt t (by dsimp only [vpLoc, t0] at *; omega)
            vS_align := hvs, vR_align := hvp.vR_align }
          hep_t0.symm hsends (Nat.le_succ _) (by rw [hstLoc1]; dsimp only [vpLoc, t0]; simp only [hsends, ↓reduceIte])
          htbl_upd hbook' k ih)
        (hEqL _).symm (hEqS false _).symm (hEqS true _).symm
  have hoff_finish : ∀ (hoff : isTargetEp qep tL par t0 = false) (σ' : Fig8Sig) (kVal : Fig8K)
      (hLoc' : LocalForgedSlotState Pt Fig8Sig Fig8K Pt) (hM' : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E)
      (hbook' : hM'.book = esM.h.book) (htbl' : HookTableInv Pt q qep rem' tL par ks hLoc' hM'),
      LeAdd
        (simulateQ (keySlotFixedImplF ks)
          ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m
            { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some (locFs.initSender kVal) }).run
            { hLoc' with loc := { hLoc'.loc with cache := Function.update hLoc'.loc.cache t0 (some (T', σ', kVal)) } }) >>= kLocPost)
        (((simulateQ (pubImpl false)
          ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par false s₁M P m
            { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some (.inl (locFs.initSender kVal)) }).run
            { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kVal, none)) })).run (fun _ => false, tblM)) >>= kSidePost false)
        (((simulateQ (pubImpl true)
          ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par true s₁M P m
            { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some (.inl (locFs.initSender kVal)) }).run
            { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kVal, none)) })).run (fun _ => false, tblL)) >>= kSidePost true) :=
    fun hoff σ' kVal hLoc' hM' hbook' htbl' =>
      hfin_call σ' kVal (.inl (locFs.initSender kVal)) kVal none hLoc' hM' hbook'
        (Or.inr (Or.inl ⟨locFs.initSender kVal, rfl, rfl⟩))
        { htbl' with
          cache_off := fun t1 h1 => by
            by_cases heq : t1 = t0
            · subst heq; simp
            · simpa [Function.update_of_ne heq] using htbl'.cache_off t1 h1
          cache_on := fun t1 h1 => by
            have hne : t1 ≠ t0 := fun heq => by rw [heq, hoff] at h1; cases h1
            simpa [Function.update_of_ne hne] using htbl'.cache_on t1 h1 }
  change LeAdd
    (simulateQ (keySlotFixedImplF ks) ((rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
      (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h) >>= fun r0 =>
      simulateQ (keySlotFixedImplF ks) ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m
        { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := r0.1.1, vS := some (locFs.initSender r0.1.2) }).run
        { r0.2 with loc := { r0.2.loc with cache := Function.update r0.2.loc.cache t0 (some (T', r0.1.1, r0.1.2)) } }) >>= kLocPost)
    (((simulateQ (pubImpl false) (stepM0.run esM.h)).run (fun _ => false, tblM)) >>= fun p1 =>
      ((simulateQ (pubImpl false) ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par false s₁M P m p1.1.1).run p1.1.2)).run p1.2) >>= kSidePost false)
    (((simulateQ (pubImpl true) (stepM0.run esM.h)).run (fun _ => false, tblL)) >>= fun p1 =>
      ((simulateQ (pubImpl true) ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par true s₁M P m p1.1.1).run p1.1.2)).run p1.2) >>= kSidePost true)
  by_cases htar : isTargetEp qep tL par t0 = true
  · rcases isTargetEp_imp htar with ⟨h1_dec, _, hqepF, hv, _, _, hhe, hnot1, hnot2, hntlt⟩
    have hqep_lt : ¬(qep + 1 < t0) := by simpa using hqepF
    have ht0_lt_he : ¬(t0 < healEpoch tL) := by omega
    have hrootL : (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
        (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h =
        ((lookupLocalForgedSlotF (sIdxForged q tL) (mSessMain q qep tL) true t0 ik0).run esLoc.h >>=
          fun p0 => pure ((((rootPRNG C.F encPt).up σ0 ik0).1, p0.1), p0.2)) := by
      unfold rootLocalForgedSlot; simp [h1_dec, hqep_lt, hv, hnot1, ht0_lt_he]
    have hrootM : stepM0.run esM.h =
        ((hmTargetM ℓ (q + 1) tL t0 ik0).run esM.h >>= fun p0 =>
          pure ({ vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T',
                           root := ((rootPRNG C.F encPt).up σ0 ik0).1, vS := some (.inr p0.1.2) },
                { p0.2 with cache := Function.update p0.2.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 ik0).1, p0.1.1, some p0.1.2)) })) := by
      unfold stepM0 rootFSMultiBucketAuth hmTargetM regSessOptMultiBucket
      simp [hqep_lt, hv, hnot2, StateT.run_bind, StateT.run_get, StateT.run_set]
    rw [hrootL, hrootM, simulateQ_bind, bind_assoc, hrun_sim_bind false, hrun_sim_bind true, bind_assoc, bind_assoc]
    simp only [StateT.run_pure, simulateQ_pure, pure_bind]
    refine lookup_target_step (C := C) (encT := encT) (idOf := idOf) (tblM := tblM) (tblL := tblL) htar ik0 hinv.htbl
      (fun p0 => simulateQ (keySlotFixedImplF ks) ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m
          { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := ((rootPRNG C.F encPt).up σ0 ik0).1, vS := some (locFs.initSender p0.1) }).run
          { p0.2 with loc := { p0.2.loc with cache := Function.update p0.2.loc.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 ik0).1, p0.1)) } }) >>= kLocPost)
      (fun la p0 => ((simulateQ (pubImpl la) ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par la s₁M P m
          { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := ((rootPRNG C.F encPt).up σ0 ik0).1, vS := some (.inr p0.1.1.2) }).run
          { p0.1.2 with cache := Function.update p0.1.2.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 ik0).1, p0.1.1.1, some p0.1.1.2)) })).run p0.2) >>= kSidePost la) ?_
    intro idx kD hLoc' hM' hidx_len hidx_q hbook' _ _ htbl'
    let sIdx := sIdxForged q tL t0 idx
    have hss_eq : locFs.initSender (ks sIdx) = ssMap sIdx :=
      (hinv.ss_fresh t0 idx htar hidx_q fun R hR => by
        have hRP : R = P := sendsIn_exclusive hR hsends; subst hRP; dsimp only [vpLoc, t0]; omega).symm
    exact hfin_call ((rootPRNG C.F encPt).up σ0 ik0).1 (ks sIdx) (.inr sIdx) kD (some sIdx) hLoc' hM' hbook'
      (Or.inr (Or.inr ⟨t0, idx, hidx_q, le_rfl, hhe, htar, hsends, fun _ => rfl, by simp [hss_eq, sIdx], rfl⟩))
      { htbl' with
        cache_off := fun t1 h1 => by
          have hne : t1 ≠ t0 := fun heq => by rw [heq, htar] at h1; cases h1
          simpa [Function.update_of_ne hne] using htbl'.cache_off t1 h1
        cache_on := fun t1 h1 => by
          by_cases heq : t1 = t0
          · subst heq; exact Or.inr ⟨T', ((rootPRNG C.F encPt).up σ0 ik0).1, kD, idx, hidx_len, by simp [sIdx], by simp [sIdx]⟩
          · simpa [Function.update_of_ne heq] using htbl'.cache_on t1 h1 }
  · have hoff : isTargetEp qep tL par t0 = false := Bool.eq_false_iff.mpr htar
    have htbl_mono := hookTableInv_mono_rem (Nat.le_succ rem') hinv.htbl
    have hpure_off : (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
        (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h =
        pure ((((rootPRNG C.F encPt).up σ0 ik0).1, ((rootPRNG C.F encPt).up σ0 ik0).2), esLoc.h) →
        stepM0.run esM.h = pure (Prod.mk
          { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T',
                     root := ((rootPRNG C.F encPt).up σ0 ik0).1,
                     vS := some (.inl (locFs.initSender ((rootPRNG C.F encPt).up σ0 ik0).2)) }
          { esM.h with cache := Function.update esM.h.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 ik0).1, ((rootPRNG C.F encPt).up σ0 ik0).2, none)) }) →
        LeAdd
          (simulateQ (keySlotFixedImplF ks) ((rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
            (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h) >>= fun r0 =>
            simulateQ (keySlotFixedImplF ks) ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m
              { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := r0.1.1, vS := some (locFs.initSender r0.1.2) }).run
              { r0.2 with loc := { r0.2.loc with cache := Function.update r0.2.loc.cache t0 (some (T', r0.1.1, r0.1.2)) } }) >>= kLocPost)
          (((simulateQ (pubImpl false) (stepM0.run esM.h)).run (fun _ => false, tblM)) >>= fun p1 =>
            ((simulateQ (pubImpl false) ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par false s₁M P m p1.1.1).run p1.1.2)).run p1.2) >>= kSidePost false)
          (((simulateQ (pubImpl true) (stepM0.run esM.h)).run (fun _ => false, tblL)) >>= fun p1 =>
            ((simulateQ (pubImpl true) ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par true s₁M P m p1.1.1).run p1.1.2)).run p1.2) >>= kSidePost true) := fun hL hM => by
      rw [hL, hM]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hoff_finish hoff ((rootPRNG C.F encPt).up σ0 ik0).1 ((rootPRNG C.F encPt).up σ0 ik0).2 esLoc.h esM.h rfl htbl_mono
    by_cases hqep : qep + 1 < t0
    · exact hpure_off (by unfold rootLocalForgedSlot; simp [hqep, StateT.run_pure])
        (by unfold stepM0 rootFSMultiBucketAuth regSessOptMultiBucket; simp [hqep, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind])
    · have hqep_dec : decide (qep + 1 < t0) = false := decide_eq_false hqep
      have hvF : validGuessBucketParAuth 1 tL par t0 = false := by unfold isTargetEp at hoff; simp [ht0_pos, hqep] at hoff; exact hoff
      by_cases hisH : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · have hisH_beq : (tL.isSome && (t0 == healEpoch tL)) = true := by simpa using hisH
        have hrootL_h : (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
            (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h =
            (StateT.lift (sampleT (tspec := multiSessSpec (BucketFSAuthBridgeHopShallow.keySlotSpec Fig8K)) Pt) >>= fun ir =>
              sampleOrSlotF (mSessMain q qep tL) false (sIdxForged q tL t0 0) >>= fun kSample =>
              pure (((rootPRNG C.F encPt).up σ0 ir).1, kSample)).run esLoc.h := by
          unfold rootLocalForgedSlot
          simp only [hqep_dec, hvF, Bool.and_false, hisH, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hrootM_h : stepM0.run esM.h =
            ((StateT.lift (sampleT (tspec := FSMultiSpec Fig8SS Fig8RS Pt (LibsignalMsgPublicPart × Plain ℓ) Fig8E) Pt) :
              _root_.CryptoGames.SM.Engine.HM _ _ Pt).run esM.h >>= fun pIr =>
              ((StateT.lift (sampleT (tspec := FSMultiSpec Fig8SS Fig8RS Pt (LibsignalMsgPublicPart × Plain ℓ) Fig8E) Fig8K) :
                _root_.CryptoGames.SM.Engine.HM _ _ Fig8K).run pIr.2 >>= fun pK =>
                pure ({ vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T',
                                 root := ((rootPRNG C.F encPt).up σ0 pIr.1).1, vS := some (.inl (locFs.initSender pK.1)) },
                      { pK.2 with cache := Function.update pK.2.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 pIr.1).1, pK.1, none)) }))) := by
          unfold stepM0 rootFSMultiBucketAuth regSessOptMultiBucket
          simp [hqep, hvF, hisH_beq, StateT.run_bind, StateT.run_get, StateT.run_set, bind_assoc]
        rw [hrootL_h, hrootM_h, StateT.run_bind, simulateQ_bind, hrun_sim_bind false, hrun_sim_bind true,
          run_sampleT_fixedF, run_sampleT_inl_gen (pubImpl false) (pubFsMultiImpl_inl_run _),
          run_sampleT_inl_gen (pubImpl true) (pubFsMultiImpl_inl_run _)]
        simp only [bind_assoc, pure_bind]
        refine leAdd_bind ($ᵗ Pt : ProbComp Pt) fun ir _ => ?_
        rw [StateT.run_bind, simulateQ_bind, hrun_sim_bind false, hrun_sim_bind true,
          sampleOrSlotF_false_run, run_sampleT_inl_gen (pubImpl false) (pubFsMultiImpl_inl_run _),
          run_sampleT_inl_gen (pubImpl true) (pubFsMultiImpl_inl_run _)]
        simp only [bind_assoc, pure_bind]
        refine leAdd_bind ($ᵗ Fig8K : ProbComp Fig8K) fun kSample _ => ?_
        simp only [StateT.run_pure, simulateQ_pure, pure_bind]
        exact hoff_finish hoff ((rootPRNG C.F encPt).up σ0 ir).1 kSample esLoc.h esM.h rfl htbl_mono
      · have hisHF : (tL.isSome && decide (t0 = healEpoch tL)) = false := Bool.eq_false_iff.mpr hisH
        have hisH_beqF : (tL.isSome && (t0 == healEpoch tL)) = false := by simpa using hisHF
        by_cases htlt : t0 < healEpoch tL
        · have htlt_dec : decide (t0 < healEpoch tL) = true := decide_eq_true htlt
          exact hpure_off
            (by unfold rootLocalForgedSlot; simp only [hqep_dec, hisHF, htlt_dec, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure])
            (by unfold stepM0 rootFSMultiBucketAuth regSessOptMultiBucket; simp [hqep, hvF, hisH_beqF, htlt, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind])
        · have htlt_decF : decide (t0 < healEpoch tL) = false := decide_eq_false htlt
          have hrootL_off : (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
              (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h =
              ((lookupLocalForgedSlotF (sIdxForged q tL) (mSessMain q qep tL) false t0 ik0).run esLoc.h >>=
                fun p0 => pure ((((rootPRNG C.F encPt).up σ0 ik0).1, p0.1), p0.2)) := by
            unfold rootLocalForgedSlot
            simp only [hqep_dec, hvF, Bool.and_false, hisHF, htlt_decF, Bool.false_or, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure]
          have hrootM_off : stepM0.run esM.h =
              ((lookupMultiBucketF (SS := Fig8SS) (RS := Fig8RS) (M := LibsignalMsgPublicPart × Plain ℓ) t0 ik0).run esM.h >>= fun p0 =>
                pure ({ vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T',
                                 root := ((rootPRNG C.F encPt).up σ0 ik0).1, vS := some (.inl (locFs.initSender p0.1)) },
                      { p0.2 with cache := Function.update p0.2.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 ik0).1, p0.1, none)) })) := by
            unfold stepM0 rootFSMultiBucketAuth regSessOptMultiBucket
            simp [hqep, hvF, hisH_beqF, htlt, StateT.run_bind, StateT.run_get, StateT.run_set]
          rw [hrootL_off, hrootM_off, simulateQ_bind, bind_assoc, hrun_sim_bind false, hrun_sim_bind true, bind_assoc, bind_assoc]
          simp only [StateT.run_pure, simulateQ_pure, pure_bind]
          refine lookup_off_step (C := C) (encT := encT) (idOf := idOf) (tblM := tblM) (tblL := tblL) hoff ik0 htbl_mono
            (fun p0 => simulateQ (keySlotFixedImplF ks) ((fsSendStepSlot C Dh encPt encT idOf ℓ q qep tL par s₁Loc P m
                { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := ((rootPRNG C.F encPt).up σ0 ik0).1, vS := some (locFs.initSender p0.1) }).run
                { p0.2 with loc := { p0.2.loc with cache := Function.update p0.2.loc.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 ik0).1, p0.1)) } }) >>= kLocPost)
            (fun la p0 => ((simulateQ (pubImpl la) ((fsSendStepM C Dh encPt encT idOf ℓ q qep tL par la s₁M P m
                { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := ((rootPRNG C.F encPt).up σ0 ik0).1, vS := some (.inl (locFs.initSender p0.1.1)) }).run
                { p0.1.2 with cache := Function.update p0.1.2.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 ik0).1, p0.1.1, none)) })).run p0.2) >>= kSidePost la) ?_
          intro kVal hLoc' hM' hbook' _ _ htbl'
          exact hoff_finish hoff ((rootPRNG C.F encPt).up σ0 ik0).1 kVal hLoc' hM' hbook' htbl'


end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedSendRec
