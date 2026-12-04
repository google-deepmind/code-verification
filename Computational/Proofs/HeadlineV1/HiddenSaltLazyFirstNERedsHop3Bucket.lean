/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementComposed
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
public import Computational.Proofs.E2E.MultiWireSessionBridge -- proof-setup: allow-public-import

import Computational.Specifications.Session.StatementIdsModel
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBucket
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.E2E.SessionAuthMultiEndBucket
import Computational.Proofs.E2E.SessionAuthMultiEndBucketPot
import Computational.Proofs.E2E.SessionAuthMultiRealBucket
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketMode
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketQuery
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFs
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.TopAssembly
import Computational.Proofs.SessionCostedFs

set_option autoImplicit false

namespace Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket

public section

open scoped ENNReal
open OracleComp OracleSpec
open _root_.ReductionDsl (CostedReduction)
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.PRFPRNG (prngOps prngSMCodecDF)
open _root_.CryptoGames.FSAEAD (EncMsgsOk MakesAtMostQueries RatchetReceiverState
  RatchetSenderState encBadMsg)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoVerification.LibsignalSession (FsAdv FsCostedReds fsAuthCompBoundWith
  fsCostedRedsInst macForgeryTerm)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (GuardedSMDFShort SendMsgsOkDF
  badSendMsgDF)
open _root_.CryptoVerification.E2E (idsOf)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart dummyKey lFS)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses specDF)
open _root_.CryptoGames.SM.Construction (FSMultiSpec Header PartyState fsaeadMultiHeaderAdIface
  healEpoch redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeProg
  redFSAuthDFPaperMultiBucketModeProg_totalQueries sampleT)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF
  localAuthDFPaperBucketForgedHdr localAuthDFPaperBucketMain localAuthDFPaperBucketMode)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
  (localAuthDFPaperBucket_main_add_forgedHdr_le_fsAuthCompBoundWith_of_branches
   localAuthDFPaperBucket_main_add_forgedHdr_le_fsAuthCompBoundWith_of_branches_min
   redFSAuthDFPaperMultiBucketMode_oneADClass_uniform
   redFSAuthDFPaperMultiBucketMode_twoModeMultiSessBounds)
open Computational.Proofs.E2E.SessionAuthBridge (RouterAdvCompat multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthMultiEnd
  (multiSessEndWinProb_redFSAuthDFPaperMultiBucketMode_eq_zero
   multiSessEndWinProb_redFSAuthDFPaperMultiBucketMode_eq_zero_min)
open Computational.Proofs.E2E.SessionAuthMultiEndBucketPot
  (redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP_min)
open Computational.Proofs.E2E.SessionAuthMultiReal
  (localAuthDFPaperBucketMode_le_multiSessRealWinProb)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketMode
  (redFSAuthDFPaperMultiBucketModeProg_eval_lFS)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketQuery
  (redFSAuthDFPaperMultiBucketModeGen_encBadMsg redFSAuthDFPaperMultiBucketModeGen_noCr)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB dhSchemeFb fsAtomicB)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (atomicShortB)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFs (compileFsMultiDFAtomic
  compileFsMultiDFAtomic_encMsgsOk compileFsMultiDFAtomic_isQueryBoundP
  compileFsMultiDFAtomic_routerAdvCompat)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
  (ckaCoinBranchDFRed ckaCoinBranchDFRed_eval_sampleT ckaCoinBranchDFRed_isQueryBoundP
   redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFPaperMultiBucketAtomicProg_eq_compile)

private theorem fsAuthCompBoundWith_eq_fsAeadAuthSlotSumBound
    {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} (qR : ℕ)
    (R : FsCostedReds C protoSignalCodec ℓ encT idOf)
    (A : Bool → Bool → FsAdv Pt ℓ) :
    fsAuthCompBoundWith C protoSignalCodec ℓ qR R A =
      CryptoVerification.E2E.fsAeadAuthSlotSumBound C qR R A := by
  unfold fsAuthCompBoundWith CryptoVerification.E2E.fsAeadAuthSlotSumBound
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ => ?_)
  dsimp only
  rw [add_assoc]

private theorem admissibleLastLeakGuesses_four_some_le {N : ℕ} {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses 4 (N + 1)) :
    ∀ x, tL = some x → x ≤ N + 3 := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htL
  rintro x rfl
  rcases htL with h | ⟨l, hl, h⟩
  · cases h
  · cases h
    omega

private theorem sum_Ico_min_le_B_fs_u_sum
    {R Adv : Type} (tL : Option ℕ) (q qep : ℕ)
    (evalR : R → Adv)
    (B : (Bool → Bool → Adv) → ℝ≥0∞)
    (P : Bool → Bool → ℕ → R) (D : R) :
    ∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
      ∑ j ∈ Finset.range q,
        B (fun stage la => evalR (P stage la (q * (t - healEpoch tL) + j))) ≤
    ∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∑ j ∈ Finset.range q,
        B (fun stage la =>
          evalR (if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
            P stage la (q * (t - healEpoch tL) + j)
          else
            D)) := by
  calc
    _ = ∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
          ∑ j ∈ Finset.range q,
            B (fun stage la =>
              evalR (if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
                P stage la (q * (t - healEpoch tL) + j)
              else
                D)) := by
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico, Finset.mem_range] at ht hj
      have hcond : healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q :=
        ⟨ht.1, by omega, hj⟩
      congr 1; funext stage; funext la
      rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset (fun t ht => by
        simp only [Finset.mem_Ico] at ht ⊢
        exact ⟨ht.1, by omega⟩)

private theorem localAuthDFPaperBucketMode_true_eq_main
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) :
    localAuthDFPaperBucketMode cka prng fs lam Δcka qep true tL par A =
      localAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par A := by
  unfold localAuthDFPaperBucketMode localAuthDFPaperBucketMain
  rfl

private theorem localAuthDFPaperBucketMode_false_eq_forgedHdr
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) :
    localAuthDFPaperBucketMode cka prng fs lam Δcka qep false tL par A =
      localAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par A := by
  unfold localAuthDFPaperBucketMode localAuthDFPaperBucketForgedHdr
  rfl

private theorem redFSAuthDFPaperMultiBucketModeProg_eq_beq
    {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (L B0 qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :
    (redFSAuthDFPaperMultiBucketModeProg
        (KR := BitVec 256) (RSt := BitVec 256) (K := BitVec 256)
        (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
        (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
        (prngInit := (rootPRNG Z.F encPt).init) (prngUp := (rootPRNG Z.F encPt).up)
        (fsInitSender := (fsAtomicB Z ℓ encT idOf B0).initSender)
        (fsInitReceiver := (fsAtomicB Z ℓ encT idOf B0).initReceiver)
        (fsSend := (fsAtomicB Z ℓ encT idOf B0).send)
        (fsReceive := (fsAtomicB Z ℓ encT idOf B0).receive)
        (eqT := (· == ·)) (eqI := (· == ·))
        (eqM := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
        (eqE := @BEq.beq (ℕ × LibsignalCiphertextWithSalt32) instBEqOfDecidableEq)
        (lam := lam) (defaultE := default)
        (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
        (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
        L B0 1 4 qep maxSkip gMain la tL par).eval (fun _ => A) () =
      (redFSAuthDFPaperMultiBucketModeProg
        (KR := BitVec 256) (RSt := BitVec 256) (K := BitVec 256)
        (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
        (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
        (prngInit := (rootPRNG Z.F encPt).init) (prngUp := (rootPRNG Z.F encPt).up)
        (fsInitSender := (fsAtomicB Z ℓ encT idOf B0).initSender)
        (fsInitReceiver := (fsAtomicB Z ℓ encT idOf B0).initReceiver)
        (fsSend := (fsAtomicB Z ℓ encT idOf B0).send)
        (fsReceive := (fsAtomicB Z ℓ encT idOf B0).receive)
        (eqT := (· == ·)) (eqI := (· == ·)) (eqM := (· == ·)) (eqE := (· == ·))
        (lam := lam) (defaultE := default)
        (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
        (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
        L B0 1 4 qep maxSkip gMain la tL par).eval (fun _ => A) () := by
  have heqM_beq :
      (@BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq) = (· == ·) := by
    funext x1 x2
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans beq_iff_eq.symm)
  have heqE_beq :
      (@BEq.beq (ℕ × LibsignalCiphertextWithSalt32) instBEqOfDecidableEq) = (· == ·) := by
    funext x1 x2
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans beq_iff_eq.symm)
  exact congrArg₂
    (fun eqM_fn eqE_fn =>
      (redFSAuthDFPaperMultiBucketModeProg
        (KR := BitVec 256) (RSt := BitVec 256) (K := BitVec 256)
        (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
        (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
        (prngInit := (rootPRNG Z.F encPt).init) (prngUp := (rootPRNG Z.F encPt).up)
        (fsInitSender := (fsAtomicB Z ℓ encT idOf B0).initSender)
        (fsInitReceiver := (fsAtomicB Z ℓ encT idOf B0).initReceiver)
        (fsSend := (fsAtomicB Z ℓ encT idOf B0).send)
        (fsReceive := (fsAtomicB Z ℓ encT idOf B0).receive)
        (eqT := (· == ·)) (eqI := (· == ·)) (eqM := eqM_fn) (eqE := eqE_fn)
        (lam := lam) (defaultE := default)
        (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
        (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
        L B0 1 4 qep maxSkip gMain la tL par).eval (fun _ => A) ())
    heqM_beq heqE_beq

private theorem localAuthDFPaperBucket_main_add_forgedHdr_le_qepC_sum_min
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idA idB : IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (tL : Option ℕ) (htL_clamp : ∀ x, tL = some x → x ≤ min (qep + 1) (q + 11) + 3) (par : Bool)
    (challAdvDF : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : MakesAtMostQueriesDF challAdvDF q)
    (hsh_ch : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) challAdvDF)
    (hg_ch : GuardedSMDFShort challAdvDF) :
    𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep + 1) true tL par challAdvDF] {true} +
      𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep + 1) false tL par challAdvDF] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
        ∑ j ∈ Finset.range q,
          CryptoVerification.E2E.fsAeadAuthSlotSumBound Z (min (2 * q) (q + 2))
            (fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf idA idB) (min (2 * q) (q + 2)))
            (fun stage la =>
              (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf idA idB) lam
                stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par).eval
                (fun _ => challAdvDF) ())) +
      4 * macForgeryTerm Z q := by
  let _ := hDh
  let idOf := idsOf idA idB
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let qepC := min (qep + 1) (q + 11)
  let qR := min (2 * q) (q + 2)
  have hms25000 : (25000 : ℕ) = maxForwardJumps := rfl
  rw [hms25000,
    Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_eq_min_qep
      (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT idOf maxForwardJumps)
      lam 1 q qep true tL par challAdvDF hq_ch,
    Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_eq_min_qep
      (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT idOf maxForwardJumps)
      lam 1 q qep false tL par challAdvDF hq_ch]
  obtain ⟨R_mode, hR_mode⟩ :
      ∃ R_mode : Bool → Bool → CostedReduction (fig8CkaOpsShallow ℓ Pt Z Dh encPt encT idOf lam B0)
        (fsaeadMultiHeaderAdIface (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
        (specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
        (prngSMCodecDF (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
        .unit .unit .bool .bool,
      ∀ gMain la, R_mode gMain la =
        redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 qepC maxForwardJumps gMain la tL par :=
    ⟨_, fun _ _ => rfl⟩
  let R_coin := fun la : Bool =>
    ckaCoinBranchDFRed ℓ Pt Z Dh encPt encT idOf lam B0 (R_mode true la) (R_mode false la)
  let RBr := fun gMain la : Bool =>
    redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qepC gMain la tL par challAdvDF
  let F : Bool → Bool → ℕ → ℕ → FsAdv Pt ℓ := fun stage la j t =>
    (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT idOf lam
      stage la (q * (t - healEpoch tL) + j) qR q (qep + 1) tL par).eval
      (fun _ => challAdvDF) ()
  have hActive : ∀ stage la idx,
      redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT idOf lam
        stage la idx qR q (qep + 1) tL par =
      compileFsMultiDFAtomic ℓ Pt Z Dh encPt encT idOf lam stage la idx qepC qR B0 (R_coin la) := by
    intro stage la idx
    dsimp only [R_coin, qR]
    rw [hR_mode true la, hR_mode false la]
    exact redFSAuthDFPaperMultiBucketAtomicProg_eq_compile ℓ Pt Z Dh encPt encT idOf lam
      stage la idx (min (2 * q) (q + 2)) q (qep + 1) tL par htL_clamp (by omega)
  have hEvalMode : ∀ gMain la, (R_mode gMain la).eval (fun _ => challAdvDF) () = RBr gMain la := by
    intro gMain la
    have hEqEval :
        (R_mode gMain la).eval (fun _ => challAdvDF) () =
        (redFSAuthDFPaperMultiBucketModeProg
          (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
          (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
          (prngInit := (rootPRNG Z.F encPt).init) (prngUp := (rootPRNG Z.F encPt).up)
          (fsInitSender := (fsAtomicB Z ℓ encT idOf B0).initSender)
          (fsInitReceiver := (fsAtomicB Z ℓ encT idOf B0).initReceiver)
          (fsSend := (fsAtomicB Z ℓ encT idOf B0).send)
          (fsReceive := (fsAtomicB Z ℓ encT idOf B0).receive)
          (eqT := (· == ·)) (eqI := (· == ·)) (eqM := (· == ·)) (eqE := (· == ·))
          (lam := lam) (defaultE := default)
          (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
          (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
          (q + 1) B0 1 4 qepC maxForwardJumps gMain la tL par).eval (fun _ => challAdvDF) () := by
      rw [hR_mode gMain la]
      exact redFSAuthDFPaperMultiBucketModeProg_eq_beq ℓ Z Dh encPt encT idOf lam
        (q + 1) B0 qepC maxForwardJumps gMain la tL par challAdvDF
    exact hEqEval.trans (redFSAuthDFPaperMultiBucketModeProg_eval_lFS ℓ Z Dh encPt encT idOf lam
      q B0 qepC gMain la tL par rfl challAdvDF hq_ch hsh_ch)
  have hEvalCoin : ∀ la, (R_coin la).eval (fun _ => challAdvDF) () =
      (sampleT Bool >>= fun gMain => RBr gMain la) := by
    intro la
    rw [ckaCoinBranchDFRed_eval_sampleT ℓ Pt Z Dh encPt encT idOf lam B0
      (R_mode true la) (R_mode false la) (fun _ => challAdvDF) ()]
    congr 1; funext gMain; cases gMain <;> simp [hEvalMode]
  have hSessQ_mode : ∀ gMain la s,
      ((R_mode gMain la).eval (fun _ => challAdvDF) ()).IsQueryBoundP
        (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true) qR := by
    intro gMain la s
    rw [hEvalMode gMain la]
    dsimp only [RBr, qR]
    exact (redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP_min (q + 1) (dhScheme Dh)
      (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT idOf maxForwardJumps) lam q 1 4 qepC
      gMain tL par la challAdvDF hq_ch s).of_imp
      (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx)
  have hSessQ_coin : ∀ la s,
      ((R_coin la).eval (fun _ => challAdvDF) ()).IsQueryBoundP
        (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true) qR :=
    fun la s =>
      ckaCoinBranchDFRed_isQueryBoundP ℓ Pt Z Dh encPt encT idOf lam B0
        (R_mode true la) (R_mode false la) (fun _ => challAdvDF) () _ qR
        (fun _ => by simp) (hSessQ_mode true la s) (hSessQ_mode false la s)
  have hNoCr_mode : ∀ gMain la,
      ((R_mode gMain la).eval (fun _ => challAdvDF) ()).IsQueryBoundP
        (fun x => (match x with | .inr ⟨_, .inl (.inl (.inr _))⟩ => true | _ => false) = true) 0 := by
    intro gMain la
    rw [hEvalMode gMain la]
    dsimp only [RBr, redFSAuthDFPaperMultiBucketMode]
    exact (redFSAuthDFPaperMultiBucketModeGen_noCr (q + 1) (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qepC gMain la tL par challAdvDF).of_imp
      (fun x hx => by rcases x with _ | ⟨_, ((_ | _) | _) | _⟩ <;> exact hx)
  have hNoCr_coin : ∀ la,
      ((R_coin la).eval (fun _ => challAdvDF) ()).IsQueryBoundP
        (fun x => (match x with | .inr ⟨_, .inl (.inl (.inr _))⟩ => true | _ => false) = true) 0 :=
    fun la =>
      ckaCoinBranchDFRed_isQueryBoundP ℓ Pt Z Dh encPt encT idOf lam B0
        (R_mode true la) (R_mode false la) (fun _ => challAdvDF) () _ 0
        (fun _ => by simp) (hNoCr_mode true la) (hNoCr_mode false la)
  have hShort_mode : ∀ gMain la s,
      ((R_mode gMain la).eval (fun _ => challAdvDF) ()).IsQueryBoundP
        (fun x => (match x with
          | .inl _ => false
          | .inr ⟨s', qv⟩ => decide (s' = s) &&
              encBadMsg (SS := RatchetSenderState (BitVec 256))
                (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
                (AD := Header Pt) (C := ℕ × LibsignalCiphertextWithSalt32)
                (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (.inr qv)) = true) 0 := by
    intro gMain la s
    rw [hEvalMode gMain la]
    exact redFSAuthDFPaperMultiBucketModeGen_encBadMsg Z Dh encPt encT idOf lam
      (q + 1) ℓ 1 4 qepC gMain la tL par s challAdvDF hsh_ch
  have hShort_coin : ∀ la s,
      ((R_coin la).eval (fun _ => challAdvDF) ()).IsQueryBoundP
        (fun x => (match x with
          | .inl _ => false
          | .inr ⟨s', qv⟩ => decide (s' = s) &&
              encBadMsg (SS := RatchetSenderState (BitVec 256))
                (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
                (AD := Header Pt) (C := ℕ × LibsignalCiphertextWithSalt32)
                (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (.inr qv)) = true) 0 :=
    fun la s =>
      ckaCoinBranchDFRed_isQueryBoundP ℓ Pt Z Dh encPt encT idOf lam B0
        (R_mode true la) (R_mode false la) (fun _ => challAdvDF) () _ 0
        (fun _ => by simp) (hShort_mode true la s) (hShort_mode false la s)
  have hMB0 : ((qepC + 2) - healEpoch tL) * q ≤ (qepC + 2) * B0 + B0 * B0 + 1 := by
    have hqB0 : q ≤ B0 := by dsimp only [B0]; unfold maxForwardJumps; omega
    have hmul : ((qepC + 2) - healEpoch tL) * q ≤ (qepC + 2) * B0 :=
      Nat.mul_le_mul (Nat.sub_le _ _) hqB0
    omega
  have hqR_B0 : qR ≤ B0 := by dsimp only [qR, B0]; unfold maxForwardJumps; omega
  have hCompat0 := compileFsMultiDFAtomic_routerAdvCompat ℓ Pt Z Dh encPt encT
    (pure ()) (fun _ => idOf) (fun _ => lam) hℓ hinj qepC qR (((qepC + 2) - healEpoch tL) * q) B0
    hMB0 hqR_B0
    (fun la _ _ => R_coin la) (fun _ => challAdvDF)
    (fun la _ _ s => ((hSessQ_coin la s).mono (by dsimp only [qR]; omega)).of_imp
      (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx))
    (fun la _ _ => (hNoCr_coin la).of_imp
      (fun x hx => by rcases x with _ | ⟨_, ((_ | _) | _) | _⟩ <;> exact hx))
    (fun la _ _ s => (hShort_coin la s).of_imp
      (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx))
  have hAdvEq :
      (fun la (_ : Unit) => multiSessPubToAD protoSignalCodec ((R_coin la).eval (fun _ => challAdvDF) ())) =
      (fun la (_ : Unit) => multiSessPubToAD protoSignalCodec (sampleT Bool >>= fun gMain => RBr gMain la)) := by
    funext la _; rw [hEvalCoin la]
  have hSlotEq :
      (fun stage la idx (_ : Unit) =>
        (compileFsMultiDFAtomic ℓ Pt Z Dh encPt encT idOf lam stage la idx qepC qR B0
          (R_coin la)).eval (fun _ => challAdvDF) ()) =
      (fun stage la idx (_ : Unit) => F stage la (idx % q) (healEpoch tL + idx / q)) := by
    funext stage la idx _
    dsimp only [F]
    rw [Nat.add_sub_cancel_left, Nat.div_add_mod, hActive stage la idx]
  have hCompat : RouterAdvCompat Z protoSignalCodec ℓ encT (pure ()) (fun _ => idOf)
      maxForwardJumps qR (((qepC + 2) - healEpoch tL) * q)
      (fun la (_ : Unit) => multiSessPubToAD protoSignalCodec (sampleT Bool >>= fun gMain => RBr gMain la))
      (fun stage la idx _ => F stage la (idx % q) (healEpoch tL + idx / q)) := by
    simpa only [hAdvEq, hSlotEq] using hCompat0
  have hF_q : ∀ j < q, ∀ t ∈ Finset.Ico (healEpoch tL) (qepC + 2), ∀ stage la,
      MakesAtMostQueries (F stage la j t) qR := by
    intro j _ t _ stage la
    dsimp only [F]
    rw [hActive stage la (q * (t - healEpoch tL) + j)]
    have hQ := compileFsMultiDFAtomic_isQueryBoundP ℓ Pt Z Dh encPt encT idOf lam
      stage la (q * (t - healEpoch tL) + j) qepC qR B0 (R_coin la) challAdvDF
      (fun _ => true) qR
      ((hSessQ_coin la (q * (t - healEpoch tL) + j)).of_imp
        (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> simp only [Bool.and_true] at hx <;> exact hx))
    exact hQ.of_imp fun x hx => by cases x <;> exact hx
  have hF_sh : ∀ j < q, ∀ t ∈ Finset.Ico (healEpoch tL) (qepC + 2), ∀ stage la,
      EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (F stage la j t) := by
    intro j _ t _ stage la
    dsimp only [F]
    rw [hActive stage la (q * (t - healEpoch tL) + j)]
    exact compileFsMultiDFAtomic_encMsgsOk ℓ Pt Z Dh encPt encT idOf lam
      stage la (q * (t - healEpoch tL) + j) qepC qR B0 (R_coin la) challAdvDF
      (fun m => atomicShortB m.1)
      ((hShort_coin la (q * (t - healEpoch tL) + j)).of_imp
        (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx))
  have hbdsT := redFSAuthDFPaperMultiBucketMode_twoModeMultiSessBounds ℓ Pt Z Dh encPt encT idOf lam hℓ
    q 1 4 qepC (by omega) true tL par challAdvDF hq_ch hsh_ch hg_ch
  have hbdsF := redFSAuthDFPaperMultiBucketMode_twoModeMultiSessBounds ℓ Pt Z Dh encPt encT idOf lam hℓ
    q 1 4 qepC (by omega) false tL par challAdvDF hq_ch hsh_ch hg_ch
  have hMain :=
    localAuthDFPaperBucket_main_add_forgedHdr_le_fsAuthCompBoundWith_of_branches_min
      ℓ Pt Z Dh encPt encT hinj hdum idOf lam hℓ q qepC hq32 tL par challAdvDF RBr F
      (localAuthDFPaperBucketMode_le_multiSessRealWinProb ℓ Pt Z Dh hD encPt encT hinj hdum
        idOf lam hℓ q qepC true tL par challAdvDF hq_ch hsh_ch)
      (localAuthDFPaperBucketMode_le_multiSessRealWinProb ℓ Pt Z Dh hD encPt encT hinj hdum
        idOf lam hℓ q qepC false tL par challAdvDF hq_ch hsh_ch)
      ⟨hbdsT.1, hbdsT.2, hbdsT.3, hbdsT.4, hbdsT.5⟩
      ⟨hbdsF.1, hbdsF.2, hbdsF.3, hbdsF.4, hbdsF.5⟩
      (redFSAuthDFPaperMultiBucketMode_oneADClass_uniform ℓ Pt Z Dh encPt encT idOf lam
        q 1 4 qepC (by omega) tL par challAdvDF hq_ch hsh_ch)
      hCompat hF_q hF_sh
      (fun gMain la => multiSessEndWinProb_redFSAuthDFPaperMultiBucketMode_eq_zero_min
        ℓ Pt Z Dh encPt encT idOf lam q qR 1 4 qepC gMain tL par la (by omega)
        challAdvDF hq_ch le_rfl)
  rw [localAuthDFPaperBucketMode_true_eq_main, localAuthDFPaperBucketMode_false_eq_forgedHdr]
  simpa only [fsAuthCompBoundWith_eq_fsAeadAuthSlotSumBound] using hMain

/-- Direct `v1SessionRedsPaper.B_fs_u` corollary at `qR = min (2 * q) (q + 2)` (zero `hqep`). -/
theorem localAuthDFPaperBucket_main_add_forgedHdr_le_B_fs_u_sum_min
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idA idB : IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool)
    (challAdvDF : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : MakesAtMostQueriesDF challAdvDF q)
    (hsh_ch : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) challAdvDF)
    (hg_ch : GuardedSMDFShort challAdvDF) :
    𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep + 1) true tL par challAdvDF] {true} +
      𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000) lam 1 (qep + 1) false tL par challAdvDF] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        ∑ j ∈ Finset.range q,
          CryptoVerification.E2E.fsAeadAuthSlotSumBound Z (min (2 * q) (q + 2))
            (fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf idA idB) (min (2 * q) (q + 2)))
            (fun stage la =>
              (if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
                redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf idA idB) lam
                  stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par
              else
                dummyFsStage2AtomicProg Dh encPt Z ℓ encT (idsOf idA idB) lam).eval
                (fun _ => challAdvDF) ())) +
      4 * macForgeryTerm Z q := by
  by_cases htL_clamp : ∀ x, tL = some x → x ≤ min (qep + 1) (q + 11) + 3
  · refine (localAuthDFPaperBucket_main_add_forgedHdr_le_qepC_sum_min
      ℓ Z Dh hDh hD encPt encT hinj hdum idA idB lam hℓ q qep hq32 tL htL_clamp par
      challAdvDF hq_ch hsh_ch hg_ch).trans
      (add_le_add ?_ le_rfl)
    exact sum_Ico_min_le_B_fs_u_sum tL q qep
      (fun R => R.eval (fun _ => challAdvDF) ())
      (fun A => CryptoVerification.E2E.fsAeadAuthSlotSumBound Z (min (2 * q) (q + 2))
        (fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf idA idB) (min (2 * q) (q + 2))) A)
      (fun stage la idx => redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf idA idB) lam
        stage la idx (min (2 * q) (q + 2)) q (qep + 1) tL par)
      (dummyFsStage2AtomicProg Dh encPt Z ℓ encT (idsOf idA idB) lam)
  · push Not at htL_clamp
    obtain ⟨x, hx, hgt⟩ := htL_clamp
    have hx_le := admissibleLastLeakGuesses_four_some_le htL x hx
    have hlt : q < healEpoch tL := by
      rw [hx]
      change q < x + 2
      omega
    rw [Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_evalDist_true_eq_zero_of_lt_healEpoch
          (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000)
          lam q (qep + 1) true tL par hlt challAdvDF hq_ch,
        Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_evalDist_true_eq_zero_of_lt_healEpoch
          (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idsOf idA idB) 25000)
          lam q (qep + 1) false tL par hlt challAdvDF hq_ch]
    simp only [zero_add]
    exact zero_le

private theorem localAuthDFPaperBucket_mix_main_add_forgedHdr_le_qepC_sum_min_both
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (tL : Option ℕ) (htL_clamp : ∀ x, tL = some x → x ≤ min (qep + 1) (q + 11) + 3) (par : Bool)
    (challAdvDF : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : ∀ o, MakesAtMostQueriesDF (challAdvDF o) q)
    (hsh_ch : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (challAdvDF o))
    (hg_ch : ∀ o, GuardedSMDFShort (challAdvDF o)) :
    (𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) true tL par (challAdvDF o)] {true} +
      𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) false tL par (challAdvDF o)] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
        ∑ j ∈ Finset.range q,
          CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
            (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
            (fun stage la o =>
              (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par).eval
                (fun _ => challAdvDF o) ())) +
      4 * macForgeryTerm Z q) ∧
    (𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) true tL par (challAdvDF o)] {true} +
      𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) false tL par (challAdvDF o)] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
        ∑ j ∈ Finset.range q,
          2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
            Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
            (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
            (fun stage la o =>
              (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par).eval
                (fun _ => challAdvDF o) ())) +
      4 * macForgeryTerm Z q) := by
  let _ := hDh
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let qepC := min (qep + 1) (q + 11)
  let qR := min (2 * q) (q + 2)
  let M := ((qepC + 2) - healEpoch tL) * q
  obtain ⟨R_mode, hR_mode⟩ :
      ∃ R_mode : Bool → Bool → (o : α) → CostedReduction (fig8CkaOpsShallow ℓ Pt Z Dh encPt encT (idOf o) lam B0)
        (fsaeadMultiHeaderAdIface (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
        (specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
        (prngSMCodecDF (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
        .unit .unit .bool .bool,
      ∀ gMain la o, R_mode gMain la o =
        redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 qepC maxForwardJumps gMain la tL par :=
    ⟨_, fun _ _ _ => rfl⟩
  let R_coin := fun (la : Bool) (o : α) =>
    ckaCoinBranchDFRed ℓ Pt Z Dh encPt encT (idOf o) lam B0 (R_mode true la o) (R_mode false la o)
  let RBr := fun (gMain la : Bool) (o : α) =>
    redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 4 qepC gMain la tL par (challAdvDF o)
  let F : Bool → Bool → ℕ → ℕ → α → FsAdv Pt ℓ := fun stage la j t o =>
    (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idOf o) lam
      stage la (q * (t - healEpoch tL) + j) qR q (qep + 1) tL par).eval
      (fun _ => challAdvDF o) ()
  have hActive : ∀ stage la idx o,
      redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idOf o) lam
        stage la idx qR q (qep + 1) tL par =
      compileFsMultiDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam stage la idx qepC qR B0 (R_coin la o) := by
    intro stage la idx o
    dsimp only [R_coin, qR]
    rw [hR_mode true la o, hR_mode false la o]
    exact redFSAuthDFPaperMultiBucketAtomicProg_eq_compile ℓ Pt Z Dh encPt encT (idOf o) lam
      stage la idx (min (2 * q) (q + 2)) q (qep + 1) tL par htL_clamp (by omega)
  have hEvalMode : ∀ gMain la o, (R_mode gMain la o).eval (fun _ => challAdvDF o) () = RBr gMain la o := by
    intro gMain la o
    have hEqEval :
        (R_mode gMain la o).eval (fun _ => challAdvDF o) () =
        (redFSAuthDFPaperMultiBucketModeProg
          (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
          (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
          (prngInit := (rootPRNG Z.F encPt).init) (prngUp := (rootPRNG Z.F encPt).up)
          (fsInitSender := (fsAtomicB Z ℓ encT (idOf o) B0).initSender)
          (fsInitReceiver := (fsAtomicB Z ℓ encT (idOf o) B0).initReceiver)
          (fsSend := (fsAtomicB Z ℓ encT (idOf o) B0).send)
          (fsReceive := (fsAtomicB Z ℓ encT (idOf o) B0).receive)
          (eqT := (· == ·)) (eqI := (· == ·)) (eqM := (· == ·)) (eqE := (· == ·))
          (lam := lam) (defaultE := default)
          (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
          (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
          (q + 1) B0 1 4 qepC maxForwardJumps gMain la tL par).eval (fun _ => challAdvDF o) () := by
      rw [hR_mode gMain la o]
      exact redFSAuthDFPaperMultiBucketModeProg_eq_beq ℓ Z Dh encPt encT (idOf o) lam
        (q + 1) B0 qepC maxForwardJumps gMain la tL par (challAdvDF o)
    exact hEqEval.trans (redFSAuthDFPaperMultiBucketModeProg_eval_lFS ℓ Z Dh encPt encT (idOf o) lam
      q B0 qepC gMain la tL par rfl (challAdvDF o) (hq_ch o) (hsh_ch o))
  have hEvalCoin : ∀ la o, (R_coin la o).eval (fun _ => challAdvDF o) () =
      (sampleT Bool >>= fun gMain => RBr gMain la o) := by
    intro la o
    rw [ckaCoinBranchDFRed_eval_sampleT ℓ Pt Z Dh encPt encT (idOf o) lam B0
      (R_mode true la o) (R_mode false la o) (fun _ => challAdvDF o) ()]
    congr 1; funext gMain; cases gMain <;> simp [hEvalMode]
  have hSessQ_mode : ∀ gMain la o s,
      ((R_mode gMain la o).eval (fun _ => challAdvDF o) ()).IsQueryBoundP
        (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true) qR := by
    intro gMain la o s
    rw [hEvalMode gMain la o]; dsimp only [RBr, qR]
    exact (redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP_min (q + 1) (dhScheme Dh)
      (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam q 1 4 qepC
      gMain tL par la (challAdvDF o) (hq_ch o) s).of_imp
      (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx)
  have hSessQ_coin : ∀ la o s,
      ((R_coin la o).eval (fun _ => challAdvDF o) ()).IsQueryBoundP
        (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true) qR :=
    fun la o s =>
      ckaCoinBranchDFRed_isQueryBoundP ℓ Pt Z Dh encPt encT (idOf o) lam B0
        (R_mode true la o) (R_mode false la o) (fun _ => challAdvDF o) () _ qR
        (fun _ => by simp) (hSessQ_mode true la o s) (hSessQ_mode false la o s)
  have hNoCr_mode : ∀ gMain la o,
      ((R_mode gMain la o).eval (fun _ => challAdvDF o) ()).IsQueryBoundP
        (fun x => (match x with | .inr ⟨_, .inl (.inl (.inr _))⟩ => true | _ => false) = true) 0 := by
    intro gMain la o
    rw [hEvalMode gMain la o]; dsimp only [RBr, redFSAuthDFPaperMultiBucketMode]
    exact (redFSAuthDFPaperMultiBucketModeGen_noCr (q + 1) (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 4 qepC gMain la tL par (challAdvDF o)).of_imp
      (fun x hx => by rcases x with _ | ⟨_, ((_ | _) | _) | _⟩ <;> exact hx)
  have hNoCr_coin : ∀ la o,
      ((R_coin la o).eval (fun _ => challAdvDF o) ()).IsQueryBoundP
        (fun x => (match x with | .inr ⟨_, .inl (.inl (.inr _))⟩ => true | _ => false) = true) 0 :=
    fun la o =>
      ckaCoinBranchDFRed_isQueryBoundP ℓ Pt Z Dh encPt encT (idOf o) lam B0
        (R_mode true la o) (R_mode false la o) (fun _ => challAdvDF o) () _ 0
        (fun _ => by simp) (hNoCr_mode true la o) (hNoCr_mode false la o)
  have hShort_mode : ∀ gMain la o s,
      ((R_mode gMain la o).eval (fun _ => challAdvDF o) ()).IsQueryBoundP
        (fun x => (match x with
          | .inl _ => false
          | .inr ⟨s', qv⟩ => decide (s' = s) &&
              encBadMsg (SS := RatchetSenderState (BitVec 256))
                (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
                (AD := Header Pt) (C := ℕ × LibsignalCiphertextWithSalt32)
                (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (.inr qv)) = true) 0 := by
    intro gMain la o s
    rw [hEvalMode gMain la o]
    exact redFSAuthDFPaperMultiBucketModeGen_encBadMsg Z Dh encPt encT (idOf o) lam
      (q + 1) ℓ 1 4 qepC gMain la tL par s (challAdvDF o) (hsh_ch o)
  have hShort_coin : ∀ la o s,
      ((R_coin la o).eval (fun _ => challAdvDF o) ()).IsQueryBoundP
        (fun x => (match x with
          | .inl _ => false
          | .inr ⟨s', qv⟩ => decide (s' = s) &&
              encBadMsg (SS := RatchetSenderState (BitVec 256))
                (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
                (AD := Header Pt) (C := ℕ × LibsignalCiphertextWithSalt32)
                (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (.inr qv)) = true) 0 :=
    fun la o s =>
      ckaCoinBranchDFRed_isQueryBoundP ℓ Pt Z Dh encPt encT (idOf o) lam B0
        (R_mode true la o) (R_mode false la o) (fun _ => challAdvDF o) () _ 0
        (fun _ => by simp) (hShort_mode true la o s) (hShort_mode false la o s)
  have hMB0 : M ≤ (qepC + 2) * B0 + B0 * B0 + 1 := by
    have hqB0 : q ≤ B0 := by dsimp only [B0]; unfold maxForwardJumps; omega
    have hmul : M ≤ (qepC + 2) * B0 := Nat.mul_le_mul (Nat.sub_le _ _) hqB0
    omega
  have hqR_B0 : qR ≤ B0 := by dsimp only [qR, B0]; unfold maxForwardJumps; omega
  let Adv : Bool → Bool → α → Computational.Proofs.E2E.SessionAuthBridge.MultiSessFsAdv Pt ℓ :=
    fun gMain la o => multiSessPubToAD protoSignalCodec (RBr gMain la o)
  let AdvCoin : Bool → α → Computational.Proofs.E2E.SessionAuthBridge.MultiSessFsAdv Pt ℓ :=
    fun la o => multiSessPubToAD protoSignalCodec (sampleT Bool >>= fun gMain => RBr gMain la o)
  let FIdx : Bool → Bool → ℕ → α → FsAdv Pt ℓ :=
    fun stage la idx o => F stage la (idx % q) (healEpoch tL + idx / q) o
  have hCompat0 := compileFsMultiDFAtomic_routerAdvCompat ℓ Pt Z Dh encPt encT
    oa idOf (fun _ => lam) hℓ hinj qepC qR M B0 hMB0 hqR_B0
    (fun la _ o => R_coin la o) challAdvDF
    (fun la o _ s => ((hSessQ_coin la o s).mono (by dsimp only [qR]; omega)).of_imp
      (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx))
    (fun la o _ => (hNoCr_coin la o).of_imp
      (fun x hx => by rcases x with _ | ⟨_, ((_ | _) | _) | _⟩ <;> exact hx))
    (fun la o _ s => (hShort_coin la o s).of_imp
      (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx))
  have hAdvEq :
      (fun la o => multiSessPubToAD protoSignalCodec ((R_coin la o).eval (fun _ => challAdvDF o) ())) =
      AdvCoin := by
    funext la o; rw [hEvalCoin la o]
  have hSlotEq :
      (fun stage la idx o =>
        (compileFsMultiDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam stage la idx qepC qR B0
          (R_coin la o)).eval (fun _ => challAdvDF o) ()) =
      FIdx := by
    funext stage la idx o
    dsimp only [FIdx, F]
    rw [Nat.add_sub_cancel_left, Nat.div_add_mod, hActive stage la idx o]
  have hCompat : RouterAdvCompat Z protoSignalCodec ℓ encT oa idOf 25000 qR M AdvCoin FIdx := by
    have hms25000 : maxForwardJumps = 25000 := rfl
    simpa only [hms25000, hAdvEq, hSlotEq] using hCompat0
  have hIdx (idx : ℕ) (hidx : idx < M) :
      idx % q < q ∧ healEpoch tL + idx / q ∈ Finset.Ico (healEpoch tL) (qepC + 2) := by
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by dsimp only [M] at hidx; subst h0; simp at hidx
    have hdiv : idx / q < (qepC + 2) - healEpoch tL := Nat.div_lt_of_lt_mul (by dsimp only [M] at hidx; rwa [Nat.mul_comm])
    refine ⟨Nat.mod_lt idx hq0, ?_⟩
    rw [Finset.mem_Ico]; generalize idx / q = d at hdiv ⊢; omega
  have hF_q : ∀ idx < M, ∀ stage la o, MakesAtMostQueries (FIdx stage la idx o) qR := by
    intro idx _ stage la o
    dsimp only [FIdx, F]
    rw [Nat.add_sub_cancel_left, Nat.div_add_mod, hActive stage la idx o]
    have hQ := compileFsMultiDFAtomic_isQueryBoundP ℓ Pt Z Dh encPt encT (idOf o) lam
      stage la idx qepC qR B0 (R_coin la o) (challAdvDF o) (fun _ => true) qR
      ((hSessQ_coin la o idx).of_imp
        (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> simp only [Bool.and_true] at hx <;> exact hx))
    exact hQ.of_imp fun x hx => by cases x <;> exact hx
  have hF_sh : ∀ idx < M, ∀ stage la o,
      EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (FIdx stage la idx o) := by
    intro idx _ stage la o
    dsimp only [FIdx, F]
    rw [Nat.add_sub_cancel_left, Nat.div_add_mod, hActive stage la idx o]
    exact compileFsMultiDFAtomic_encMsgsOk ℓ Pt Z Dh encPt encT (idOf o) lam
      stage la idx qepC qR B0 (R_coin la o) (challAdvDF o) (fun m => atomicShortB m.1)
      ((hShort_coin la o idx).of_imp
        (fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx))
  have hbdsT0 := fun o => redFSAuthDFPaperMultiBucketMode_twoModeMultiSessBounds ℓ Pt Z Dh encPt encT (idOf o) lam hℓ
    q 1 4 qepC (by omega) true tL par (challAdvDF o) (hq_ch o) (hsh_ch o) (hg_ch o)
  have hbdsF0 := fun o => redFSAuthDFPaperMultiBucketMode_twoModeMultiSessBounds ℓ Pt Z Dh encPt encT (idOf o) lam hℓ
    q 1 4 qepC (by omega) false tL par (challAdvDF o) (hq_ch o) (hsh_ch o) (hg_ch o)
  have hbdsT : Computational.Proofs.E2E.SessionAuthBridge.TwoModeMultiSessBounds 25000 qR M q (Adv true) :=
    ⟨fun la o => (hbdsT0 o).offRange la (),
     fun la o => (hbdsT0 o).decBound la (),
     fun la o => (hbdsT0 o).shortAD la (),
     fun la o => (hbdsT0 o).guardedShort la (),
     fun la j o => (hbdsT0 o).oneADClass la j ()⟩
  have hbdsF : Computational.Proofs.E2E.SessionAuthBridge.TwoModeMultiSessBounds 25000 qR M q (Adv false) :=
    ⟨fun la o => (hbdsF0 o).offRange la (),
     fun la o => (hbdsF0 o).decBound la (),
     fun la o => (hbdsF0 o).shortAD la (),
     fun la o => (hbdsF0 o).guardedShort la (),
     fun la j o => (hbdsF0 o).oneADClass la j ()⟩
  have hCoinEq : AdvCoin = (fun la o => sampleT Bool >>= fun gMain => Adv gMain la o) := by
    funext la o
    exact Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.multiSessPubToAD_sampleT_bind
      protoSignalCodec (fun gMain => RBr gMain la o)
  have hbdsCoin : Computational.Proofs.E2E.SessionAuthBridge.TwoModeMultiSessBounds 25000 qR M q AdvCoin := by
    rw [hCoinEq]
    exact Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.twoModeMultiSessBounds_sampleT_bool
      Adv hbdsT hbdsF
      (fun la j o => redFSAuthDFPaperMultiBucketMode_oneADClass_uniform ℓ Pt Z Dh encPt encT (idOf o) lam
        q 1 4 qepC (by omega) tL par (challAdvDF o) (hq_ch o) (hsh_ch o) la j)
  have hcut : qR + (25000 + 1) ≤ 2 ^ 32 := by dsimp only [qR]; omega
  have hend : ∀ la : Bool,
      𝒟[oa >>= fun o => Prod.fst <$>
        (simulateQ (_root_.CryptoVerification.E2E.Signed.SessionRouter.sessLift
          (_root_.CryptoVerification.E2E.Signed.SessionRouter.lazyInit
            _root_.CryptoVerification.E2E.Signed.SessionFS.fsInit
            (_root_.CryptoVerification.E2E.Signed.SessionFS.fsImpl
              (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal Z protoSignalCodec ℓ encT)
              (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR Z protoSignalCodec ℓ encT (idOf o))
              (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG Z.F) 25000
              (_root_.CryptoGames.FSAEAD.Thm5.hp
                (Computational.Proofs.E2E.SessionAuthBridge.authHopCutoff 25000 qR la)
                (Computational.Proofs.E2E.SessionAuthBridge.authHopCutoff 25000 qR la) la))))
          (AdvCoin la o)).run (fun _ => none)] {true} = 0 := by
    intro la
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    have h0 : ∀ o,
        Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessEndWinProb Z ℓ encT (idOf o) qR
          (fun la' => AdvCoin la' o) la = 0 := by
      intro o
      have hFunO : (fun la' => AdvCoin la' o) = (fun la' => sampleT Bool >>= fun gMain => Adv gMain la' o) := by
        funext la'
        exact Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.multiSessPubToAD_sampleT_bind
          protoSignalCodec (fun gMain => RBr gMain la' o)
      rw [hFunO]
      exact Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.multiSessEndWinProb_sampleT_bool_eq_zero
        Z ℓ encT (idOf o) qR (fun gMain la' => Adv gMain la' o) la
        (multiSessEndWinProb_redFSAuthDFPaperMultiBucketMode_eq_zero_min ℓ Pt Z Dh encPt encT (idOf o) lam
          q qR 1 4 qepC true tL par la (by omega) (challAdvDF o) (hq_ch o) le_rfl)
        (multiSessEndWinProb_redFSAuthDFPaperMultiBucketMode_eq_zero_min ℓ Pt Z Dh encPt encT (idOf o) lam
          q qR 1 4 qepC false tL par la (by omega) (challAdvDF o) (hq_ch o) le_rfl)
    have h0' : ∀ o,
        𝒟[Prod.fst <$>
          (simulateQ (_root_.CryptoVerification.E2E.Signed.SessionRouter.sessLift
            (_root_.CryptoVerification.E2E.Signed.SessionRouter.lazyInit
              _root_.CryptoVerification.E2E.Signed.SessionFS.fsInit
              (_root_.CryptoVerification.E2E.Signed.SessionFS.fsImpl
                (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal Z protoSignalCodec ℓ encT)
                (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR Z protoSignalCodec ℓ encT (idOf o))
                (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG Z.F) 25000
                (_root_.CryptoGames.FSAEAD.Thm5.hp
                  (Computational.Proofs.E2E.SessionAuthBridge.authHopCutoff 25000 qR la)
                  (Computational.Proofs.E2E.SessionAuthBridge.authHopCutoff 25000 qR la) la))))
            (AdvCoin la o)).run (fun _ => none)] {true} = 0 := h0
    simp [h0']
  have hPt : ∀ o,
      𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) true tL par (challAdvDF o)] {true} +
        𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) false tL par (challAdvDF o)] {true} ≤
      2 * (Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o)
            (fun la => AdvCoin la o) false +
          Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o)
            (fun la => AdvCoin la o) true) := by
    intro o
    have hms25000 : (25000 : ℕ) = maxForwardJumps := rfl
    rw [hms25000,
      Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_eq_min_qep
        (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
        lam 1 q qep true tL par (challAdvDF o) (hq_ch o),
      Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_eq_min_qep
        (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
        lam 1 q qep false tL par (challAdvDF o) (hq_ch o)]
    have hRealT := localAuthDFPaperBucketMode_le_multiSessRealWinProb ℓ Pt Z Dh hD encPt encT hinj hdum
      (idOf o) lam hℓ q qepC true tL par (challAdvDF o) (hq_ch o) (hsh_ch o)
    have hRealF := localAuthDFPaperBucketMode_le_multiSessRealWinProb ℓ Pt Z Dh hD encPt encT hinj hdum
      (idOf o) lam hℓ q qepC false tL par (challAdvDF o) (hq_ch o) (hsh_ch o)
    refine (add_le_add hRealT hRealF).trans (le_of_eq ?_)
    have hFunO : (fun la' => sampleT Bool >>= fun gMain => Adv gMain la' o) = (fun la' => AdvCoin la' o) := by
      funext la'
      exact (Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.multiSessPubToAD_sampleT_bind
        protoSignalCodec (fun gMain => RBr gMain la' o)).symm
    have h1 :
        (Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv true la o) false +
          Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv true la o) true) +
        (Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv false la o) false +
          Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv false la o) true) =
        (Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv true la o) false +
          Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv false la o) false) +
        (Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv true la o) true +
          Computational.Proofs.SessionCostedFig8.TopAssembly.multiSessRealWinProb Z ℓ encT (idOf o) (fun la => Adv false la o) true) := by
      ac_rfl
    rw [h1,
      Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.multiSessRealWinProb_add_eq_two_mul_sampleT_bool
        Z ℓ encT (idOf o) (fun gMain la => Adv gMain la o) false,
      Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.multiSessRealWinProb_add_eq_two_mul_sampleT_bool
        Z ℓ encT (idOf o) (fun gMain la => Adv gMain la o) true,
      ← mul_add, hFunO]
  have hSum :
      𝒟[oa >>= fun o =>
          localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) true tL par (challAdvDF o)] {true} +
        𝒟[oa >>= fun o =>
          localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) false tL par (challAdvDF o)] {true} ≤
      2 * (𝒟[oa >>= fun o => Prod.fst <$>
            (simulateQ (_root_.CryptoVerification.E2E.Signed.SessionRouter.sessLift
              (_root_.CryptoVerification.E2E.Signed.SessionRouter.lazyInit
                _root_.CryptoVerification.E2E.Signed.SessionFS.fsInit
                (_root_.CryptoVerification.E2E.Signed.SessionFS.fsImpl
                  (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal Z protoSignalCodec ℓ encT)
                  (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR Z protoSignalCodec ℓ encT (idOf o))
                  (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG Z.F) 25000
                  (_root_.CryptoGames.FSAEAD.Thm5.hp 0 0 false))))
              (AdvCoin false o)).run (fun _ => none)] {true} +
          𝒟[oa >>= fun o => Prod.fst <$>
            (simulateQ (_root_.CryptoVerification.E2E.Signed.SessionRouter.sessLift
              (_root_.CryptoVerification.E2E.Signed.SessionRouter.lazyInit
                _root_.CryptoVerification.E2E.Signed.SessionFS.fsInit
                (_root_.CryptoVerification.E2E.Signed.SessionFS.fsImpl
                  (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal Z protoSignalCodec ℓ encT)
                  (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR Z protoSignalCodec ℓ encT (idOf o))
                  (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG Z.F) 25000
                  (_root_.CryptoGames.FSAEAD.Thm5.hp 0 0 true))))
              (AdvCoin true o)).run (fun _ => none)] {true}) := by
    rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
    exact MeasureTheory.lintegral_mono hPt
  have hMain :=
    Computational.Proofs.E2E.SessionAuthBridge.sessionHybrid_two_modes_le_sum_fsAeadAuthMixtureCompBound
      Z ℓ encT oa idOf qR M q AdvCoin FIdx hℓ hinj hdum hcut hbdsCoin hCompat hF_q hF_sh
      (hend false) (hend true)
  have hMainMW :=
    Computational.Proofs.E2E.MultiWireSessionBridge.sessionHybrid_two_modes_le_sum_fsAeadAuthMixtureCompBoundMW
      Z ℓ encT oa idOf qR M q AdvCoin FIdx hℓ hinj hdum hcut hbdsCoin hCompat hF_q hF_sh
      (hend false) (hend true)
  refine ⟨?_, ?_⟩
  · refine (hSum.trans hMain).trans (add_le_add ?_ le_rfl)
    by_cases hle : healEpoch tL ≤ qepC + 2
    · rw [Computational.Proofs.SessionCostedFig8.TopAssembly.sum_range_mul_mod_div
        ((qepC + 2) - healEpoch tL) q
        (fun j d => CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR
          (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR)
          (fun stage la o => F stage la j (healEpoch tL + d) o)),
        Finset.sum_Ico_eq_sum_range]
    · simp [M, Nat.sub_eq_zero_of_le (by omega : qepC + 2 ≤ healEpoch tL)]
  · have hMul :
        2 * ((∑ idx ∈ Finset.range M,
              Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
                Z protoSignalCodec ℓ oa qR
                (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR)
                (fun stage la o => FIdx stage la idx o)) +
            2 * macForgeryTerm Z q) =
        (∑ idx ∈ Finset.range M,
            2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
              Z protoSignalCodec ℓ oa qR
              (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR)
              (fun stage la o => FIdx stage la idx o)) +
          4 * macForgeryTerm Z q := by
      rw [mul_add, Finset.mul_sum]; ring
    refine (hSum.trans ((mul_le_mul_right hMainMW 2).trans_eq hMul)).trans (add_le_add ?_ le_rfl)
    by_cases hle : healEpoch tL ≤ qepC + 2
    · rw [Computational.Proofs.SessionCostedFig8.TopAssembly.sum_range_mul_mod_div
        ((qepC + 2) - healEpoch tL) q
        (fun j d => 2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
          Z protoSignalCodec ℓ oa qR
          (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR)
          (fun stage la o => F stage la j (healEpoch tL + d) o)),
        Finset.sum_Ico_eq_sum_range]
    · simp [M, Nat.sub_eq_zero_of_le (by omega : qepC + 2 ≤ healEpoch tL)]

/-- Mixture (`oa : ProbComp α`) counterpart of `localAuthDFPaperBucket_main_add_forgedHdr_le_B_fs_u_sum_min`
landing in `CryptoVerification.E2E.fsAeadAuthMixtureCompBound`. -/
theorem localAuthDFPaperBucket_mix_main_add_forgedHdr_le_B_fs_u_sum_min
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool)
    (challAdvDF : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : ∀ o, MakesAtMostQueriesDF (challAdvDF o) q)
    (hsh_ch : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (challAdvDF o))
    (hg_ch : ∀ o, GuardedSMDFShort (challAdvDF o)) :
    𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) true tL par (challAdvDF o)] {true} +
      𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) false tL par (challAdvDF o)] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        ∑ j ∈ Finset.range q,
          CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
            (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
            (fun stage la o =>
              (if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
                redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                  stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par
              else
                dummyFsStage2AtomicProg Dh encPt Z ℓ encT (idsOf (ida o) (idb o)) lam).eval
                (fun _ => challAdvDF o) ())) +
      4 * macForgeryTerm Z q := by
  by_cases htL_clamp : ∀ x, tL = some x → x ≤ min (qep + 1) (q + 11) + 3
  · refine (localAuthDFPaperBucket_mix_main_add_forgedHdr_le_qepC_sum_min_both
      ℓ Z Dh hDh hD encPt encT hinj hdum oa ida idb lam hℓ q qep hq32 tL htL_clamp par
      challAdvDF hq_ch hsh_ch hg_ch).1.trans
      (add_le_add ?_ le_rfl)
    calc
      ∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
        ∑ j ∈ Finset.range q,
          CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
            (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
            (fun stage la o =>
              (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par).eval
                (fun _ => challAdvDF o) ())
        = ∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
            ∑ j ∈ Finset.range q,
              CryptoVerification.E2E.fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
                (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
                (fun stage la o =>
                  (if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
                    redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                      stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par
                  else
                    dummyFsStage2AtomicProg Dh encPt Z ℓ encT (idsOf (ida o) (idb o)) lam).eval
                    (fun _ => challAdvDF o) ()) := by
          refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_Ico, Finset.mem_range] at ht hj
          have hcond : healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q :=
            ⟨ht.1, by omega, hj⟩
          congr 1; funext stage la o
          rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      _ ≤ _ :=
        Finset.sum_le_sum_of_subset fun t ht => by
          simp only [Finset.mem_Ico] at ht ⊢
          exact ⟨ht.1, by omega⟩
  · let _ : MeasurableSpace α := ⊤
    have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    push Not at htL_clamp
    obtain ⟨x, hx, hgt⟩ := htL_clamp
    have hx_le := admissibleLastLeakGuesses_four_some_le htL x hx
    have hlt : q < healEpoch tL := by
      rw [hx]
      change q < x + 2
      omega
    have h0 : ∀ gMain : Bool,
        𝒟[oa >>= fun o =>
          localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) gMain tL par
            (challAdvDF o)] {true} = 0 := by
      intro gMain
      rw [evalDist_bind_of_discrete,
        MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
      have hpt : ∀ o,
          𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) gMain tL par
              (challAdvDF o)] {true} = 0 :=
        fun o =>
          Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_evalDist_true_eq_zero_of_lt_healEpoch
            (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000)
            lam q (qep + 1) gMain tL par hlt (challAdvDF o) (hq_ch o)
      simp [hpt]
    rw [h0 true, h0 false, zero_add]
    exact zero_le

/-- Multi-wire counterpart of `localAuthDFPaperBucket_mix_main_add_forgedHdr_le_B_fs_u_sum_min`
landing in `2 * fsAeadAuthMixtureCompBoundMW + 4 * macForgeryTerm` (the factor `2` is genuine
from `AdvCoin`'s `gMain ← sampleT Bool` branch). -/
theorem localAuthDFPaperBucket_mix_main_add_forgedHdr_le_B_fs_u_sum_min_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q qep : ℕ)
    (hq32 : 2 * q + 25002 < 2 ^ 32)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool)
    (challAdvDF : α → AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_ch : ∀ o, MakesAtMostQueriesDF (challAdvDF o) q)
    (hsh_ch : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (challAdvDF o))
    (hg_ch : ∀ o, GuardedSMDFShort (challAdvDF o)) :
    𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) true tL par (challAdvDF o)] {true} +
      𝒟[oa >>= fun o =>
        localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) false tL par (challAdvDF o)] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        ∑ j ∈ Finset.range q,
          2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
            Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
            (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
            (fun stage la o =>
              (if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
                redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                  stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par
              else
                dummyFsStage2AtomicProg Dh encPt Z ℓ encT (idsOf (ida o) (idb o)) lam).eval
                (fun _ => challAdvDF o) ())) +
      4 * macForgeryTerm Z q := by
  by_cases htL_clamp : ∀ x, tL = some x → x ≤ min (qep + 1) (q + 11) + 3
  · refine (localAuthDFPaperBucket_mix_main_add_forgedHdr_le_qepC_sum_min_both
      ℓ Z Dh hDh hD encPt encT hinj hdum oa ida idb lam hℓ q qep hq32 tL htL_clamp par
      challAdvDF hq_ch hsh_ch hg_ch).2.trans
      (add_le_add ?_ le_rfl)
    calc
      ∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
        ∑ j ∈ Finset.range q,
          2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
            Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
            (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
            (fun stage la o =>
              (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par).eval
                (fun _ => challAdvDF o) ())
        = ∑ t ∈ Finset.Ico (healEpoch tL) (min (qep + 1) (q + 11) + 2),
            ∑ j ∈ Finset.range q,
              2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
                Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
                (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
                (fun stage la o =>
                  (if healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q then
                    redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt Z Dh encPt encT (idsOf (ida o) (idb o)) lam
                      stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep + 1) tL par
                  else
                    dummyFsStage2AtomicProg Dh encPt Z ℓ encT (idsOf (ida o) (idb o)) lam).eval
                    (fun _ => challAdvDF o) ()) := by
          refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_Ico, Finset.mem_range] at ht hj
          have hcond : healEpoch tL ≤ t ∧ t ≤ min (qep + 1) (q + 11) + 3 ∧ j < q :=
            ⟨ht.1, by omega, hj⟩
          congr 2; funext stage la o
          rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      _ ≤ _ :=
        Finset.sum_le_sum_of_subset fun t ht => by
          simp only [Finset.mem_Ico] at ht ⊢
          exact ⟨ht.1, by omega⟩
  · let _ : MeasurableSpace α := ⊤
    have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    push Not at htL_clamp
    obtain ⟨x, hx, hgt⟩ := htL_clamp
    have hx_le := admissibleLastLeakGuesses_four_some_le htL x hx
    have hlt : q < healEpoch tL := by
      rw [hx]; change q < x + 2; omega
    have h0 : ∀ gMain : Bool,
        𝒟[oa >>= fun o =>
          localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) gMain tL par
            (challAdvDF o)] {true} = 0 := by
      intro gMain
      rw [evalDist_bind_of_discrete,
        MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
      have hpt : ∀ o,
          𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) gMain tL par
              (challAdvDF o)] {true} = 0 :=
        fun o =>
          Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3BucketAux.localAuthDFPaperBucketMode_evalDist_true_eq_zero_of_lt_healEpoch
            (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000)
            lam q (qep + 1) gMain tL par hlt (challAdvDF o) (hq_ch o)
      simp [hpt]
    rw [h0 true, h0 false, zero_add]
    exact zero_le

end

end Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket
