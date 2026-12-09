/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr

/-!
# Atomic-`B` Swap for `redFSAuthMultiBucketShallow` (`gMain = true`)

Specializes `BucketFSAuthBridgeForgedInr.redFSAuthMultiBucket_atomic_eq_lFS` at `gMain = true`
composed with `BucketFSAuthBridgeShallow.redFSAuthMultiBucketShallow_eval_eq`.-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopAtomic

public section

set_option autoImplicit false

open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (redFSAuthMultiBucketShallow)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (redFSAuthMultiBucket)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow
  (redFSAuthMultiBucketShallow_eval_eq)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr
  (redFSAuthMultiBucket_atomic_eq_lFS)

theorem redFSAuthMultiBucket_main_atomic_eq
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q B0 qep : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (la : Bool) (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
        true la tL par).eval (fun _ => A) ()) =
      redFSAuthMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep true la tL par A := by
  rw [redFSAuthMultiBucketShallow_eval_eq ℓ Pt C Dh encPt encT idOf lam q B0 qep true la tL par A hq]
  exact redFSAuthMultiBucket_atomic_eq_lFS ℓ Pt C Dh encPt encT idOf lam q B0 qep hB0 true la tL par A hq hsh

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopAtomic
