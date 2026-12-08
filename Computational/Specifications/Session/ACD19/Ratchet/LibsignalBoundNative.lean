/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.ACD19.Ratchet.LibsignalSim
public import Computational.Specifications.Session.ACD19.SM.Theorem8And12Statements

/-!
# Adversary types and FS-AEAD bound terms of the libsignal session bound (DSL-free part)

**Trusted in part.** The theorems of `Computational/Theorems/` use every definition in this file
except `saltPRFTerm`, `wireOtccaTerm`, `multiSlotAdv`, and `pubToAD`, which are checked by Lean.
See `Computational/docs/TRUSTED_BASE.md`.

Defines the DSL-free query-cap predicates `CKA.MakesAtMostQueries` and `PRFPRNG.MakesAtMostQueries`,
the adversary types `Fig8Adv`, `LibAdv`, and `FsAdv`, the blanking map `lBlank` of ACD19 Lemma 18,
the active hybrid slot count `fsSlotCount`, and the per-slot FS-AEAD terms and `macForgeryTerm`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal

/-- `A` makes at most `q` queries to the Fig. 3 CKA oracles (its own coins are unrestricted). -/
def CryptoGames.CKA.MakesAtMostQueries {State Coins Msg CKey : Type}
    (A : CryptoGames.CKA.Adversary State Coins Msg CKey) (q : ℕ) : Prop :=
  A.IsQueryBoundP (· matches .inr _) q

/-- `A` makes at most `q` queries to the PRF-PRNG oracles (its own coins are unrestricted). -/
def CryptoGames.PRFPRNG.MakesAtMostQueries {State I Out : Type}
    (A : CryptoGames.PRFPRNG.Adversary State I Out) (q : ℕ) : Prop :=
  A.IsQueryBoundP (· matches .inr _) q

namespace CryptoGames.LibsignalSM

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD

/-! ## Adversaries and the blanking map -/

section Types

/-- Adversary against the Fig. 8 instance `lFig8` (messages `LibsignalMsgPublicPart × Plain ℓ`). -/
abbrev Fig8Adv (Pt : Type) (ℓ : ℕ) :=
  SM.Adversary (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt)

/-- Adversary against `libsignalSessionScheme` with fixed-length plaintexts `Plain ℓ`, SPQR send
coins `PQC`, and wire-byte ciphertexts.

**DEV-LS27 (formalization): one message length per session.** ACD19 Def. 8 allows arbitrary message
lengths and requires `|m₀| = |m₁|` only on challenges. Here every session message has `ℓ` bytes
(`Plain ℓ`, matching primitive-level DEV-AEAD2), as the wire format reveals the AES-CBC block
count. -/
abbrev LibAdv (PQ PQC : Type) (ℓ : ℕ) :=
  SM.Adversary (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))

/-- Blanking map for ACD19 Lemma 18 on `lFig8`: keeps the public message part and zeroes the
plaintext (`ThmB.privRedB`; DEV-LS13). -/
def lBlank (ℓ : ℕ) (m : LibsignalMsgPublicPart × Plain ℓ) : LibsignalMsgPublicPart × Plain ℓ := (m.1, default)

end Types

end CryptoGames.LibsignalSM

namespace CryptoVerification.LibsignalSession

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD

/-! ## Symmetric-ratchet FS-AEAD bound terms -/

section Bounds

variable {Pt : Type} [DecidableEq Pt]

/-- Per-message AEAD ciphertext pairing wire `(ser, tag)` with the 32-byte SPQR salt. -/
abbrev LCt := LibsignalCiphertextWithSalt32

/-- FS-AEAD ratchet adversary over libsignal message headers, public parts, `Plain ℓ`, and `LCt`. -/
abbrev FsAdv (Pt : Type) (ℓ : ℕ) :=
  FSAEAD.RatchetAdversary (BitVec 256) (BitVec 256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) LCt

/-- Active hybrid slot count `2 * qR + (maxForwardJumps + 1)` of ACD19 Theorem 5 for a `qR`-query
FS-AEAD adversary: at most `qR` main-chain slots and `qR + maxForwardJumps + 1` lookahead-chain
slots bounded by the skip window (DEV-LS10). -/
def fsSlotCount (qR : ℕ) : ℕ := 2 * qR + (maxForwardJumps + 1)

/-- Adapter moving the public message part into associated data (`FSAEAD.pubRed`; DEV-LS13). -/
def pubToAD (codec : SignalMessageProtoCodec) {ℓ : ℕ} (R : FsAdv Pt ℓ) :=
  FSAEAD.pubRed (fun c : ℕ × LCt => lPubOf codec c.2) R

/-- Multi-slot OT-CCA reduction of ACD19 Theorem 5 on the main (`la = false`) or lookahead
(`la = true`) chain with ideal ciphertexts `lIdeal`. -/
def multiSlotAdv (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) (R : FsAdv Pt ℓ) :=
  FSAEAD.Thm5.multiSlotOtccaReduction (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) (lChainPRG C.F)
    maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la (pubToAD codec R)

/-- Slot `j` salt-PRF advantage of `lSaltRed ∘ slotSaltRed` against the message-key HKDF queried at
SPQR salts (`lSaltPRF32`; DEV-LS25). -/
noncomputable def saltPRFTerm (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (R : FsAdv Pt ℓ) (j : ℕ) : ℝ≥0∞ :=
  let la := FSAEAD.Thm5.isLookaheadHop j
  (lSaltPRF32 C.F).prfAdvantage
    (lSaltRed C codec ℓ encT idOf
      (slotSaltRed C codec ℓ encT idOf
        (if la then qR + (maxForwardJumps + 1) else qR) (j / 2)
        (multiSlotAdv C codec ℓ encT idOf qR la R)))

/-- Slot `j` wire-AEAD OT-CCA advantage of `lWireRed 0 ∘ slotWireRed` against `lWire` at challenge
salt `0` (`_qd` is unused after hoisting the MAC-forgery bad event to the chain level). -/
noncomputable def wireOtccaTerm (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR _qd : ℕ) (R : FsAdv Pt ℓ) (j : ℕ) : ℝ≥0∞ :=
  let la := FSAEAD.Thm5.isLookaheadHop j
  (lWire C codec ℓ).wireOtccaAdvantage
    (lWireRed C codec ℓ encT idOf 0
      (slotWireRed C codec ℓ encT idOf (j / 2)
        (multiSlotAdv C codec ℓ encT idOf qR la R)))

/-- Per-chain MAC-forgery term `qd * macForgeryProb C.F` over at most `qd` decryptions (DEV-LS23),
charged twice per chain (`4 * macForgeryTerm C qd` per FS-AEAD instance). -/
noncomputable def macForgeryTerm (C : Crypto) (qd : ℕ) : ℝ≥0∞ := qd * macForgeryProb C.F

end Bounds

end CryptoVerification.LibsignalSession
