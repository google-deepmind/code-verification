/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSMInstance

/-!
# Multi-Instance Wire OT-CCA Game and Identity-Tagged Multi-Slot Reduction (`MultiWireDefs`)

**Trusted in part.** The theorems of `Computational/Theorems/` use the multi-instance wire OT-CCA
game (`multiWireSpec`, `MultiWireSlotState`, `MultiWireState`, `multiWireSlotGet`,
`multiWireEncrypt`, `multiWireDecrypt`, `multiWireBranch`, `multiWireOtccaGame`,
`multiWireOtccaAdvantage`) and identity-tagged multi-slot wrapper (`MultiSlotIdsSpec`,
`LibsignalMultiWireOracleSpec`, `lIdsPair`, `prependIdsSlot`, `lMultiWireRedOfIds`) from this file:
read them. Everything else here is checked by Lean. See `Computational/docs/TRUSTED_BASE.md`.

Defines the textbook multi-instance wire OT-CCA game and deterministic wrapper used by
`InSecMultiWireOtcca` in `Computational/Specifications/Session/AbstractInSec.lean` to hoist the
8-byte truncated HMAC-SHA256 tag-guessing floor out of the per-slot FS-AEAD sum.

Its transitive import closure stays strictly inside `LibsignalBinary/Specifications/` (DSL-free).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal

namespace CryptoGames

namespace WireAEAD

variable {K AD H M M' C T : Type}

/-- Multi-instance wire OT-CCA oracles indexed by slot `ℕ`: a one-time `encrypt(idx, a, h, m)`
per slot and an unbounded `decrypt(idx, a, (w, τ))` on arbitrary wire bytes. -/
abbrev multiWireSpec (AD H M M' T : Type) :=
  ((ℕ × AD × H × M) →ₒ Option (List (BitVec 8) × T)) +
    ((ℕ × AD × (List (BitVec 8) × T)) →ₒ Option (H × M'))

/-- A multi-instance wire OT-CCA adversary with its own coins (`unifSpec`). -/
abbrev MultiWireAdversary (AD H M M' T : Type) :=
  OracleComp (unifSpec + multiWireSpec AD H M M' T) Bool

/-- Per-slot state in the multi-instance wire OT-CCA game: sampled key and optional challenge
`(a*, (w*, τ*))`. -/
abbrev MultiWireSlotState (K AD T : Type) := K × Option (AD × (List (BitVec 8) × T))

/-- State of the multi-instance wire OT-CCA game: hidden bit `b` and lazy per-slot states. -/
structure MultiWireState (K AD T : Type) where
  b : Bool
  slots : ℕ → Option (MultiWireSlotState K AD T) := fun _ => none

/-- Lazily sample and store an independent uniform key for slot `idx`. -/
def multiWireSlotGet [SampleableType K] (idx : ℕ) :
    StateT (MultiWireState K AD T) ProbComp (MultiWireSlotState K AD T) := do
  let st ← get
  match st.slots idx with
  | some slot => return slot
  | none =>
      let k ← StateT.lift ($ᵗ K)
      let slot : MultiWireSlotState K AD T := (k, none)
      set { st with slots := fun j => if j = idx then some slot else st.slots j }
      return slot

/-- `encrypt(idx, a, h, m)`: one-time per slot `idx`; `b = false` real, `b = true` ideal wire
ciphertext for header `h`. -/
def multiWireEncrypt [SampleableType K] [SampleableType C] [SampleableType T]
    (ae : WireAEAD K AD H M M' C T) :
    QueryImpl ((ℕ × AD × H × M) →ₒ Option (List (BitVec 8) × T))
      (StateT (MultiWireState K AD T) ProbComp) := QueryImpl.mk fun ⟨idx, a, h, m⟩ => do
  let (k, chal) ← multiWireSlotGet idx
  if chal.isSome then return none
  let st ← get
  let e ← if st.b then StateT.lift (ae.idealEnc h) else pure (ae.enc k a h m)
  set { st with slots := fun j => if j = idx then some (k, some (a, e)) else st.slots j }
  return some e

/-- `decrypt(idx, a, (w, τ))`: always rejects when `b = true`; otherwise lazily initializes slot
`idx`, rejects the exact challenge `(a*, (w*, τ*))` of slot `idx`, and runs `ae.dec`. -/
def multiWireDecrypt [SampleableType K] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T) :
    QueryImpl ((ℕ × AD × (List (BitVec 8) × T)) →ₒ Option (H × M'))
      (StateT (MultiWireState K AD T) ProbComp) := QueryImpl.mk fun ⟨idx, a, e⟩ => do
  let st ← get
  if st.b then return none
  let (k, chal) ← multiWireSlotGet idx
  if chal == some (a, e) then return none
  return ae.dec k a e

/-- Fixed-bit branch (`b = false` real, `b = true` ideal) of the multi-instance wire OT-CCA game. -/
def multiWireBranch [SampleableType K] [SampleableType C] [SampleableType T]
    [DecidableEq AD] [DecidableEq T] (ae : WireAEAD K AD H M M' C T) (b : Bool)
    (A : MultiWireAdversary AD H M M' T) : ProbComp Bool :=
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (MultiWireState K AD T) ProbComp) +
      (ae.multiWireEncrypt + ae.multiWireDecrypt)
  (simulateQ impl A).run' { b }

/-- Multi-instance wire OT-CCA hidden-bit game. -/
def multiWireOtccaGame [SampleableType K] [SampleableType C] [SampleableType T]
    [DecidableEq AD] [DecidableEq T] (ae : WireAEAD K AD H M M' C T)
    (A : MultiWireAdversary AD H M M' T) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let b' ← ae.multiWireBranch b A
  return b == b'

/-- Multi-instance wire OT-CCA advantage `Adv^{multi-wire-ot-cca}(A) = 2·|Pr[b = b'] − 1/2|`. -/
noncomputable def multiWireOtccaAdvantage [SampleableType K] [SampleableType C]
    [SampleableType T] [DecidableEq AD] [DecidableEq T] (ae : WireAEAD K AD H M M' C T)
    (A : MultiWireAdversary AD H M M' T) : ℝ≥0∞ :=
  𝒟[ae.multiWireOtccaGame A].boolBias

end WireAEAD

namespace Ratchet
namespace LibsignalInst

open CBC LibsignalAead SM.Construction LibsignalSession AEADScheme WireAEAD

/-- Identity-tagged multi-slot OT-CCA oracle spec: identical to
`AEADScheme.otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LibsignalCiphertextWithSalt32`
with the session's `(idA, idB)` pair suffixed onto each query. -/
abbrev MultiSlotIdsSpec (Pt : Type) (ℓ : ℕ) :=
  ((((ℕ × (Header Pt × LibsignalMsgPublicPart)) × Plain ℓ) × (IdentityKey × IdentityKey)) →ₒ
      Option LibsignalCiphertextWithSalt32) +
    ((((ℕ × (Header Pt × LibsignalMsgPublicPart)) × LibsignalCiphertextWithSalt32) ×
        (IdentityKey × IdentityKey)) →ₒ
      Option (Plain ℓ))

/-- Multi-instance wire oracle spec for libsignal's `lWire`. -/
abbrev LibsignalMultiWireOracleSpec (ℓ : ℕ) :=
  unifSpec +
    WireAEAD.multiWireSpec SerializedIdentityKeys SignalHeader (Plain ℓ) (List (BitVec 8))
      (BitVec 64)

/-- Identity keys MACed in epoch `t` for an explicit `(idA, idB)` pair (`A` sends in odd epochs). -/
def lIdsPair (ids : IdentityKey × IdentityKey) (t : ℕ) : SerializedIdentityKeys :=
  lIds (fun | .A => ids.1 | .B => ids.2) t

/-- Attach a fixed `(idA, idB)` pair to every `otccaSpec` query of a multi-slot adversary `B`. -/
def prependIdsSlot {Pt : Type} {ℓ : ℕ} (ids : IdentityKey × IdentityKey)
    (B : OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32) :
    OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool :=
  let impl :
      QueryImpl
        (unifSpec +
          otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
            LibsignalCiphertextWithSalt32)
        (OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ)) := QueryImpl.mk fun q =>
    match q with
    | .inl n => query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inl n)
    | .inr (.inl qEnc) => query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inr (.inl (qEnc, ids)))
    | .inr (.inr qDec) => query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inr (.inr (qDec, ids)))
  simulateQ impl B

/-- Explicit deterministic adapter lifting an identity-tagged multi-slot adversary `B` into a
textbook `WireAEAD.MultiWireAdversary` against `lWire`: enforces one encryption per slot, records
each slot's challenge salt, rejects pre-challenge and non-challenge-salt decryptions locally, and
forwards valid queries to `multiWireSpec` using `lIdsPair` and `lHeader`. -/
def lMultiWireRedOfIds {Pt : Type} [DecidableEq Pt] (C : Crypto) (codec : SignalMessageProtoCodec)
    (ℓ : ℕ) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool) :
    WireAEAD.MultiWireAdversary SerializedIdentityKeys SignalHeader (Plain ℓ) (List (BitVec 8))
      (BitVec 64) :=
  show OracleComp (LibsignalMultiWireOracleSpec ℓ) Bool from do
  let _ := (C, codec)
  let impl :
      QueryImpl (unifSpec + MultiSlotIdsSpec Pt ℓ)
        (StateT (ℕ → Option Salt32) (OracleComp (LibsignalMultiWireOracleSpec ℓ))) := QueryImpl.mk fun q =>
    match q with
    | .inl n => StateT.lift (query (spec := LibsignalMultiWireOracleSpec ℓ) (.inl n))
    | .inr (.inl ⟨⟨a, m⟩, ids⟩) => do
        let st ← get
        if (st a.1).isSome then return none
        set fun j => if j = a.1 then some a.2.2.salt else st j
        let r ← StateT.lift (query (spec := LibsignalMultiWireOracleSpec ℓ)
          (.inr (.inl (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))))
        return r.map fun w => (w, a.2.2.salt)
    | .inr (.inr ⟨⟨a, e⟩, ids⟩) => do
        if e.2 ≠ a.2.2.salt then return none
        let st ← get
        match st a.1 with
        | none => return none
        | some s0 =>
            if a.2.2.salt ≠ s0 then return none
            let r ← StateT.lift (query (spec := LibsignalMultiWireOracleSpec ℓ)
              (.inr (.inr (a.1, lIdsPair ids a.2.1.1, e.1))))
            return match r with
              | none => none
              | some (h, m) =>
                  if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none
  (simulateQ impl B).run' (fun _ => none)

end LibsignalInst
end Ratchet
end CryptoGames
