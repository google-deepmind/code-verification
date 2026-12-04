/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import Computational.Specifications.MainSecurity.SessionCodecs
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps

/-!
# Bit codecs for `ReductionDsl` sorts (`SigCodec`, `instSigCodecAtomic`)

**Not trusted (moved out of `Specifications/`, D-14b).** No headline theorem depends on
this module; it was moved verbatim during the `ReductionDsl` retirement and is kept for the
existing proofs that use it.

**Checked by Lean.** See `Computational/docs/TRUSTED_BASE.md`.
Ported from `Computational/Specifications/Wire/BitCodec.lean` at `bf4b7760759`, retargeted from
`Wire.Sig` / `Wire.atomicSig` to the honest core's `ReductionDsl.Sig` / `ReductionDsl.atomicSig`
(same 16 sorts and carriers). The proof-side-only `Ty.NoTbl` / `Ty.bitCodec` are dropped; the
carrier codecs (section 2) and `instSigCodecAtomic` (section 3) are unchanged.

Gives every sort carrier of `atomicSig` a canonical prefix-free `BitCodec`, so that the word-RAM
macros (`WordCodec.lean`, `RAMMacroTable.lean`) can serialize and deserialize operation operands,
sampler values, and results.

* `SigCodec S`: a `BitCodec` on the carrier of every abstract sort of `S`.
* `BitCodec.via`: transport of a codec along `f : β → α` with a left inverse `g`.
* `bitCodecPt`: canonical `BitCodec` on an abstract group carrier `Pt` presented via trusted
  `encT : Pt → PublicKey` and `decT : PublicKey → Option Pt`.
* Carrier codecs for `atomicSig`: `UInt32` (as `BitVec 32`), `Empty`, the Libsignal records
  (`PublicKey`, `IdentityKey`, `PrivateKey`, `KeyPair`, `ChainKey`, `MessageKeyGenerator`,
  `SenderChain`, `ReceiverChain`, `SessionState`, `GhostState`, `EpochGhost`, `BinState`), each the
  product of its fields in declaration order; `Party` as `Bool` (`A ↦ false`, `B ↦ true`).
* `instSigCodecAtomic`: `ReductionDsl.SigCodec (ReductionDsl.atomicSig ℓ Pt)` given `[BitCodec Pt]`;
  `sigCodecAtomicPt` instantiates it with `bitCodecPt encT decT`.
-/

@[expose] public section

set_option autoImplicit false

namespace ReductionDsl

open MainSecurity (BitCodec)

/-! ## 1. Signature codecs -/

/-- A `BitCodec` on the carrier of every abstract sort of `S`. -/
class SigCodec (S : Sig) where
  codec : (b : S.Base) → BitCodec (S.den b)

end ReductionDsl

namespace MainSecurity

open CryptoGames CryptoGames.LibsignalSession CryptoVerification.E2E

/-! ## 2. Carrier codecs

Moved to `Computational/Specifications/MainSecurity/SessionCodecs.lean` (imported above). -/

/-! ## 3. The codec of `ReductionDsl.atomicSig` -/

/-- Carrier codecs of the `16` sorts of `ReductionDsl.atomicSig ℓ Pt`: byte strings as `List` of bytes,
`UInt32` / `BitVec n` / `Fin n` / `Plain ℓ` by the canonical codecs, the Libsignal records and
states field by field, and `Pt` by its given codec. -/
instance instSigCodecAtomic (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    ReductionDsl.SigCodec (ReductionDsl.atomicSig ℓ Pt) where
  codec
    | .pbytes _ => inferInstanceAs (BitCodec (List UInt8))
    | .pu32 => inferInstanceAs (BitCodec UInt32)
    | .bytes _ => inferInstanceAs (BitCodec (List (BitVec 8)))
    | .u8 => inferInstanceAs (BitCodec (BitVec 8))
    | .u32 => inferInstanceAs (BitCodec (BitVec 32))
    | .u64 => inferInstanceAs (BitCodec (BitVec 64))
    | .bv128 => inferInstanceAs (BitCodec (BitVec 128))
    | .bv256 => inferInstanceAs (BitCodec (BitVec 256))
    | .bv512 => inferInstanceAs (BitCodec (BitVec 512))
    | .fin n => inferInstanceAs (BitCodec (Fin n))
    | .pk => inferInstanceAs (BitCodec PublicKey)
    | .idKey => inferInstanceAs (BitCodec IdentityKey)
    | .plain => inferInstanceAs (BitCodec (List.Vector (BitVec 8) ℓ))
    | .pt => inferInstanceAs (BitCodec Pt)
    | .ghostSt => inferInstanceAs (BitCodec (GhostState (List (BitVec 8))))
    | .binSt => inferInstanceAs (BitCodec BinState)

/-- Canonical `ReductionDsl.SigCodec` on `ReductionDsl.atomicSig ℓ Pt` from trusted group serialization
`encT : Pt → PublicKey` and `decT : PublicKey → Option Pt`. -/
@[reducible] def sigCodecAtomicPt (ℓ : Nat) {Pt : Type}
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt) :
    ReductionDsl.SigCodec (ReductionDsl.atomicSig ℓ Pt) :=
  @instSigCodecAtomic ℓ Pt (bitCodecPt encT decT)

end MainSecurity
