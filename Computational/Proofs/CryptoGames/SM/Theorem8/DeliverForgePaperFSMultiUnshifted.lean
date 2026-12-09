/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiShifted
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.E2E.SessionAuthMultiDec
import Computational.Proofs.E2E.SessionAuthMultiShort

/-!
# Unshifted Multi-Session `DeliverForge` `TwoModeMultiSessBounds` (`N04b`)

Proves `redFSAuthDFPaperMulti_twoModeMultiSessBounds` (`qR = 2 * q`, `M = q`, `qd = q`) for
`multiSessPubToAD protoSignalCodec` over `redFSAuthDFPaperMulti`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.SM.Construction (Header redFSAuthDFPaperMulti)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF)
open _root_.CryptoGames.FSAEAD (encBadMsg)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF GuardedSMDFShort)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessOffRange onAnySess)
open _root_.CryptoVerification.E2E.Signed.SessionWireQueries (fsOutsideClass onSess_imp_onAnySess
  onAnySess_fsOutsideClass_inr_spec)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD TwoModeMultiSessBounds)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange
  multiSessPubToAD_decBound multiSessPubToAD_shortAD multiSessPubToAD_oneADClass
  multiSessPubToAD_guardedShort)

public section

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- `TwoModeMultiSessBounds` (`M = q`) for `multiSessPubToAD` on `redFSAuthDFPaperMulti`. -/
theorem redFSAuthDFPaperMulti_twoModeMultiSessBounds
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (ht0 : 0 < t)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (hg : GuardedSMDFShort A) :
    TwoModeMultiSessBounds maxForwardJumps (2 * q) q q
      (fun la (_ : Unit) =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A)) := by
  let AdvPub : Bool → _ := fun la =>
    redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A
  have hComb : ∀ la : Bool,
      (AdvPub la).IsQueryBoundP
        (fun x => badMultiQuery q t
          (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) x = true) 0 := fun la =>
    redFSAuthDFPaperMulti_badMultiQuery_zero
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam
      (fun _ hm => atomicShortPubB_imp_shortB hm) q Δcka qep tL t ht0 la A hq hsh
  refine
    { offRange := fun la _ =>
        multiSessPubToAD_offRange protoSignalCodec (AdvPub la) q
          ((hComb la).of_imp fun x hx => by
            rcases x with _ | ⟨sIdx, q₀⟩
            · simp [sessOffRange] at hx
            · simp only [sessOffRange] at hx; simp [badMultiQuery, hx])
      decBound := fun la _ =>
        multiSessPubToAD_decBound protoSignalCodec (AdvPub la) q
          (Computational.Proofs.E2E.SessionAuthMultiDec.redFSAuthDFPaperMulti_dec_onAnySess
            (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam q Δcka qep tL t la A hq)
      shortAD := fun la _ =>
        multiSessPubToAD_shortAD protoSignalCodec (AdvPub la)
          ((hComb la).of_imp fun x hx => by
            rcases x with _ | ⟨sIdx, q₀⟩
            · simp [onAnySess] at hx
            · have hbad : encBadMsg
                  (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
                  (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
                  (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) (.inr q₀) = true := by
                rcases q₀ with (((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | _) | _) <;> exact hx
              simp [badMultiQuery, hbad])
      guardedShort := fun la _ =>
        multiSessPubToAD_guardedShort protoSignalCodec (AdvPub la)
          (Computational.Proofs.E2E.SessionAuthMultiShort.redFSAuthDFPaperMulti_guardedMultiInjectShort
            C Dh encPt encT idOf lam hℓ Δcka qep tL t la A hsh hg)
      oneADClass := fun la j _ =>
        ⟨t, multiSessPubToAD_oneADClass protoSignalCodec (AdvPub la) j t
          ((hComb la).of_imp fun x hx => by
            have hany := onSess_imp_onAnySess (fsOutsideClass (fun h : Header Pt => h.1) t) j x hx
            rcases x with _ | ⟨sIdx, q₀⟩
            · simp [onAnySess] at hany
            · rw [onAnySess_fsOutsideClass_inr_spec
                  (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
                  (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))] at hany
              simp [badMultiQuery, hany])⟩ }

end LibsignalBridges

end

end Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
