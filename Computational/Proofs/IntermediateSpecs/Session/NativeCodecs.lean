/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.SessionCodecs
public import Computational.Specifications.Session.ACD19.Ratchet.LibsignalSim
public import LibsignalBinary.Specifications.CryptoGames.PRNG.Defs
public import LibsignalBinary.Specifications.CryptoGames.CKA.DDHDefs
public import Computational.Specifications.Session.ACD19.SM.Theorem8And12Statements
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative

/-!
# Native bit codecs for the session (Lemma 2) games (DSL-free)

**Checked by Lean.** See `Computational/docs/TRUSTED_BASE.md`. Used by the retained intermediate
Form-1 `Session/HeadlineRAM.lean` statement and Word-RAM proofs, not by the promoted reduction-free
`HeadlineAbstract.lean` headlines. Its import closure contains nothing from `Reductions/ReductionDsl/`.

Canonical prefix-free `BitCodec`s on the native query and answer types of every game that a
session transducer talks to (its source game, which the adversary plays, and its target
assumption game), so that the word-RAM headline statements can use `nativeGameCodec` /
`nativeWire` (`MainSecurity/RAMNative.lean`) on the native oracle specs:

* `SM.spec` / `SM.specDF` (session game over `GhostState Bytes`, Fig. 8 game over `Fig8St Pt`),
* `CKA.spec`, `PRFPRNG.spec`, `FSAEAD.spec`, `AEADScheme.otccaSpec`, `WireAEAD.wireSpec`,
  `MACScheme.prfSpec`.

Products, sums, options, lists, vectors, `BitVec`, `Nat` and the oracle-sigma codecs come from
`MainSecurity/BitCodec.lean`; the Libsignal records (`Party`, `PublicKey`, `GhostState`, ...) from
`MainSecurity/SessionCodecs.lean`. This file adds the remaining records and inductives, each as the
tuple of its fields in declaration order (constructors as `Option` / `Sum` in declaration order):

* `SM.RecvResult M` as `Option (ℕ × ℕ × Option M)` (`rejected ↦ none`);
* `FSAEAD.ReceiveResult M` as `Option (ℕ × Option M)` (`rejected ↦ none`);
* `CKA.DDH.State F G` as `G ⊕ F` (`pub ↦ inl`, `exp ↦ inr`);
* `FSAEAD.RatchetSenderState`, `FSAEAD.RatchetReceiverState`, `LibsignalMsgPublicPart`,
  `SignalHeader`: their fields;
* `SM.Construction.PartyState Γ T Sig SS RS`: its fields, with the receive table
  `vR : ℕ → Option RS` encoded as the list `[vR 0, …, vR tcur]`, and decoded as
  `fun t => l.getD t none`.

Lossy encoding of `PartyState.vR`: because `vR` is a function, it is encoded only on epochs
`0 … tcur`. Every reachable Fig. 8 state has `vR t = none` for `t > tcur` (`initParty` sets only
epoch `0`, and `receive` updates only epochs `t ≤ tcur` after advancing `tcur`), so the encoding is
lossless on reachable states and forgets entries above `tcur` otherwise. Because the codec sits on
the wire between a transducer and a game, a lossy encoding only removes information from what the
transducer can send or receive.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity

open CryptoGames CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst

/-- `SM.RecvResult M` as `Option (ℕ × ℕ × Option M)`: `rejected ↦ none`,
`accepted t i m ↦ some (t, i, m)`. -/
instance instBitCodecSMRecvResult {M : Type} [BitCodec M] : BitCodec (SM.RecvResult M) :=
  BitCodec.via (β := SM.RecvResult M) (α := Option (ℕ × ℕ × Option M))
    (fun | .rejected => none | .accepted t i m => some (t, i, m))
    (fun | none => .rejected | some (t, i, m) => .accepted t i m)

/-- `FSAEAD.ReceiveResult M` as `Option (ℕ × Option M)`: `rejected ↦ none`,
`accepted i m ↦ some (i, m)`. -/
instance instBitCodecFSAEADReceiveResult {M : Type} [BitCodec M] :
    BitCodec (FSAEAD.ReceiveResult M) :=
  BitCodec.via (β := FSAEAD.ReceiveResult M) (α := Option (ℕ × Option M))
    (fun | .rejected => none | .accepted i m => some (i, m))
    (fun | none => .rejected | some (i, m) => .accepted i m)

/-- `CKA.DDH.State F G` as `G ⊕ F`: `pub h ↦ inl h`, `exp x ↦ inr x`. -/
instance instBitCodecDDHState {F G : Type} [BitCodec F] [BitCodec G] :
    BitCodec (CKA.DDH.State F G) :=
  BitCodec.via (β := CKA.DDH.State F G) (α := G ⊕ F)
    (fun | .pub h => .inl h | .exp x => .inr x)
    (fun | .inl h => .pub h | .inr x => .exp x)

/-- `FSAEAD.RatchetSenderState CK`: `(chainKey, lastIndex)`. -/
instance instBitCodecRatchetSenderState {CK : Type} [BitCodec CK] :
    BitCodec (FSAEAD.RatchetSenderState CK) :=
  BitCodec.via (β := FSAEAD.RatchetSenderState CK) (α := CK × ℕ)
    (fun s => (s.chainKey, s.lastIndex)) (fun p => ⟨p.1, p.2⟩)

/-- `FSAEAD.RatchetReceiverState CK MK`: `(chainKey, lastIndex, skippedKeys)`. -/
instance instBitCodecRatchetReceiverState {CK MK : Type} [BitCodec CK] [BitCodec MK] :
    BitCodec (FSAEAD.RatchetReceiverState CK MK) :=
  BitCodec.via (β := FSAEAD.RatchetReceiverState CK MK) (α := CK × ℕ × List (ℕ × MK))
    (fun s => (s.chainKey, s.lastIndex, s.skippedKeys)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)

/-- `LibsignalMsgPublicPart`: `(pn, pqmsg, salt, addrs)`. -/
instance instBitCodecLibsignalMsgPublicPart : BitCodec LibsignalMsgPublicPart :=
  BitCodec.via (β := LibsignalMsgPublicPart)
    (α := BitVec 32 × List (BitVec 8) × Salt32 × Option (List (BitVec 8)))
    (fun p => (p.pn, p.pqmsg, p.salt, p.addrs)) (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)

/-- `SignalHeader`: `(messageVersion, senderRatchetKey, counter, previousCounter, pqRatchet,
addresses)`. -/
instance instBitCodecSignalHeader : BitCodec SignalHeader :=
  BitCodec.via (β := SignalHeader)
    (α := BitVec 8 × PublicKey × BitVec 32 × BitVec 32 × List (BitVec 8) ×
      Option (List (BitVec 8)))
    (fun h => (h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, h.pqRatchet,
      h.addresses))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)

/-- `SM.Construction.PartyState Γ T Sig SS RS`: `(id, root, vS, [vR 0, …, vR tcur], γ, curCkaMsg,
tcur)`; the receive table is decoded as `fun t => l.getD t none` (lossless on reachable states,
see the module docstring). -/
instance instBitCodecPartyState {Γ T Sig SS RS : Type} [BitCodec Γ] [BitCodec T] [BitCodec Sig]
    [BitCodec SS] [BitCodec RS] : BitCodec (SM.Construction.PartyState Γ T Sig SS RS) :=
  BitCodec.via (β := SM.Construction.PartyState Γ T Sig SS RS)
    (α := Party × Sig × Option SS × List (Option RS) × Γ × Option T × ℕ)
    (fun s => (s.id, s.root, s.vS, (List.range (s.tcur + 1)).map s.vR, s.γ, s.curCkaMsg, s.tcur))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, fun t => p.2.2.2.1.getD t none, p.2.2.2.2.1, p.2.2.2.2.2.1,
      p.2.2.2.2.2.2⟩)

/-! ## Per-query answer codecs of a native game spec -/

/-- Per-query answer codecs of an oracle spec `G` (the wire codec of the answer type of each
query), assembled structurally over `→ₒ` and `+`. The statement-fixed fallback for undecodable
answers is `default` (`none` for every `Option`-valued oracle used here). -/
class OracleRangeCodec {ι : Type} (G : OracleSpec ι) where
  /-- Codec of the answers to query `t`. -/
  codec : (t : G.Domain) → BitCodec (G.Range t)
  /-- Fallback answer to query `t`. -/
  dflt : (t : G.Domain) → G.Range t

instance instOracleRangeCodecSingle {Q R : Type} [BitCodec R] [Inhabited R] :
    OracleRangeCodec (Q →ₒ R) where
  codec _ := inferInstanceAs (BitCodec R)
  dflt _ := (default : R)

instance instOracleRangeCodecAdd {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [OracleRangeCodec G₁] [OracleRangeCodec G₂] : OracleRangeCodec (G₁ + G₂) where
  codec
    | .inl t => OracleRangeCodec.codec (G := G₁) t
    | .inr t => OracleRangeCodec.codec (G := G₂) t
  dflt
    | .inl t => OracleRangeCodec.dflt (G := G₁) t
    | .inr t => OracleRangeCodec.dflt (G := G₂) t

/-- Native game codec of a game spec `G` with structural answer codecs: queries by
`BitCodec G.Domain`, answers to query `t` by `OracleRangeCodec.codec t` with fallback
`OracleRangeCodec.dflt t`, and statement-fixed query classifier `kind`. -/
def nativeGameCodecR {ι : Type} (G : OracleSpec ι) [BitCodec G.Domain] [OracleRangeCodec G]
    (kind : G.Domain → Nat) : GameWireCodec G :=
  nativeGameCodec (G := G)
    (fun t => @nativeWire _ (OracleRangeCodec.codec (G := G) t) (OracleRangeCodec.dflt t)) kind

/-! ## Named instances for the SM game specs

Structural instances (`instBitCodecAddOracleSigma`, `instOracleRangeCodecAdd`, ...), named at the
`SM.spec` / `SM.specDF` level so that instance search on the Fig. 8 state stays shallow. -/

section SMSpec

variable {St Msg Coins C : Type} [BitCodec St] [BitCodec Msg] [BitCodec Coins] [BitCodec C]

instance instBitCodecSMSpecDomain : BitCodec (SM.spec St Msg Coins C).Domain := inferInstance

instance instBitCodecSMSpecSigma :
    BitCodec (Σ q : (SM.spec St Msg Coins C).Domain, (SM.spec St Msg Coins C).Range q) :=
  inferInstance

instance instOracleRangeCodecSMSpec : OracleRangeCodec (SM.spec St Msg Coins C) := inferInstance

instance instBitCodecSMSpecDFDomain : BitCodec (SM.specDF St Msg Coins C).Domain := inferInstance

instance instBitCodecSMSpecDFSigma :
    BitCodec (Σ q : (SM.specDF St Msg Coins C).Domain, (SM.specDF St Msg Coins C).Range q) :=
  instBitCodecAddOracleSigma

instance instOracleRangeCodecSMSpecDF : OracleRangeCodec (SM.specDF St Msg Coins C) :=
  instOracleRangeCodecAdd

end SMSpec

end MainSecurity
