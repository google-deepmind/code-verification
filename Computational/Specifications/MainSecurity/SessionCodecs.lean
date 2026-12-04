/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import LibsignalBinary.Specifications.LibsignalE2E.State

/-!
# Carrier codecs for the Libsignal session records (DSL-free)

**Trusted: definitions used by the statement.** Read this file in full; see `Computational/docs/TRUSTED_BASE.md`.
Moved verbatim from section 2 of `Computational/Proofs/ReductionDsl/Spec/SortCodec.lean` (which now
imports this file), so that the word-RAM headline statements can use these codecs without importing
`ReductionDsl`. Content unchanged.

* `BitCodec.via`: transport of a codec along `f : β → α` with a left inverse `g`.
* `bitCodecPt`: canonical `BitCodec` on an abstract group carrier `Pt` presented via trusted
  `encT : Pt → PublicKey` and `decT : PublicKey → Option Pt`.
* Carrier codecs: `UInt32` (as `BitVec 32`), `Empty`, the Libsignal records
  (`PublicKey`, `IdentityKey`, `PrivateKey`, `KeyPair`, `ChainKey`, `MessageKeyGenerator`,
  `SenderChain`, `ReceiverChain`, `SessionState`, `GhostState`, `EpochGhost`, `BinState`), each the
  product of its fields in declaration order; `Party` as `Bool` (`A ↦ false`, `B ↦ true`).
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity

open CryptoGames CryptoGames.LibsignalSession CryptoVerification.E2E

/-- Transport of a codec on `α` along `f : β → α`, decoding with `g : α → β`. -/
@[reducible] def BitCodec.via {α β : Type} [BitCodec α] (f : β → α) (g : α → β) : BitCodec β where
  encode x := BitCodec.encode (f x)
  decode bs := (BitCodec.decode (α := α) bs).map fun (a, rest) => (g a, rest)

/-- `Empty` (the default group carrier `Pt` of `ReductionDsl.atomicSig`): no values, decoding always
fails. -/
instance instBitCodecEmpty : BitCodec Empty where
  encode x := x.elim
  decode _ := none

/-- `UInt32` as its `BitVec 32` (32 bits). -/
instance instBitCodecUInt32 : BitCodec UInt32 :=
  BitCodec.via UInt32.toBitVec UInt32.ofBitVec

/-- `Party` as `Bool`: `A ↦ false`, `B ↦ true`. -/
instance instBitCodecParty : BitCodec Party :=
  BitCodec.via (fun | .A => false | .B => true) (fun | false => .A | true => .B)

/-- `PublicKey`: its 32 key bytes. -/
instance instBitCodecPublicKey : BitCodec PublicKey :=
  BitCodec.via PublicKey.bytes PublicKey.mk

/-- Canonical `BitCodec` on an abstract group carrier `Pt` presented via trusted
`encT : Pt → PublicKey` and `decT : PublicKey → Option Pt`. Lawful whenever
`∀ p, decT (encT p) = some p`. -/
@[reducible] def bitCodecPt {Pt : Type} (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) :
    BitCodec Pt where
  encode p := BitCodec.encode (encT p)
  decode bs := do
    let (pk, rest) ← BitCodec.decode (α := PublicKey) bs
    let p ← decT pk
    pure (p, rest)

/-- `IdentityKey`: its public key. -/
instance instBitCodecIdentityKey : BitCodec IdentityKey :=
  BitCodec.via IdentityKey.publicKey IdentityKey.mk

/-- `PrivateKey`: its 32 key bytes. -/
instance instBitCodecPrivateKey : BitCodec PrivateKey :=
  BitCodec.via PrivateKey.bytes PrivateKey.mk

/-- `KeyPair`: `(publicKey, privateKey)`. -/
instance instBitCodecKeyPair : BitCodec KeyPair :=
  BitCodec.via (β := KeyPair) (α := PublicKey × PrivateKey)
    (fun k => (k.publicKey, k.privateKey)) (fun p => ⟨p.1, p.2⟩)

/-- `ChainKey`: `(key, index)`. -/
instance instBitCodecChainKey : BitCodec ChainKey :=
  BitCodec.via (β := ChainKey) (α := BitVec 256 × BitVec 32)
    (fun c => (c.key, c.index)) (fun p => ⟨p.1, p.2⟩)

/-- `MessageKeyGenerator`: `(seed, counter)`. -/
instance instBitCodecMessageKeyGenerator : BitCodec MessageKeyGenerator :=
  BitCodec.via (β := MessageKeyGenerator) (α := List (BitVec 8) × BitVec 32)
    (fun m => (m.seed, m.counter)) (fun p => ⟨p.1, p.2⟩)

/-- `SenderChain`: `(ratchetKey, chainKey)`. -/
instance instBitCodecSenderChain : BitCodec SenderChain :=
  BitCodec.via (β := SenderChain) (α := KeyPair × ChainKey)
    (fun c => (c.ratchetKey, c.chainKey)) (fun p => ⟨p.1, p.2⟩)

/-- `ReceiverChain`: `(senderRatchetKey, chainKey, messageKeys)`. -/
instance instBitCodecReceiverChain : BitCodec ReceiverChain :=
  BitCodec.via (β := ReceiverChain)
    (α := PublicKey × Option ChainKey × List MessageKeyGenerator)
    (fun c => (c.senderRatchetKey, c.chainKey, c.messageKeys)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)

/-- `SessionState PQ`: its nine fields in declaration order. -/
instance instBitCodecSessionState {PQ : Type} [BitCodec PQ] : BitCodec (SessionState PQ) :=
  BitCodec.via (β := SessionState PQ)
    (α := BitVec 32 × IdentityKey × Option IdentityKey × BitVec 256 × BitVec 32 ×
      Option SenderChain × List ReceiverChain × Bool × PQ)
    (fun s => (s.sessionVersion, s.localIdentity, s.remoteIdentity, s.rootKey, s.previousCounter,
      s.senderChain, s.receiverChains, s.pendingPreKey, s.pqRatchetState))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩)

/-- `GhostState PQ`: `(party, session, epoch, chainEpochs)`. -/
instance instBitCodecGhostState {PQ : Type} [BitCodec PQ] : BitCodec (GhostState PQ) :=
  BitCodec.via (β := GhostState PQ) (α := Party × SessionState PQ × Nat × List Nat)
    (fun g => (g.party, g.session, g.epoch, g.chainEpochs)) (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)

/-- `EpochGhost`: `(epoch, chains)`. -/
instance instBitCodecEpochGhost : BitCodec EpochGhost :=
  BitCodec.via (β := EpochGhost) (α := Nat × List (PublicKey × Nat))
    (fun e => (e.epoch, e.chains)) (fun p => ⟨p.1, p.2⟩)

/-- `BinState`: `(party, bytes, epochs)`. -/
instance instBitCodecBinState : BitCodec BinState :=
  BitCodec.via (β := BinState) (α := Party × List (BitVec 8) × EpochGhost)
    (fun s => (s.party, s.bytes, s.epochs)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)

end MainSecurity
