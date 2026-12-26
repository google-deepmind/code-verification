/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VCVio.OracleComp.OracleComp
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Canonical Self-Delimiting Boundary Bit Codecs (`BitCodec`)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md` (§1–§3). `BitCodec`,
`LawfulBitCodec`, `bitsToNat`, `natToBits`, and the 14 canonical boundary instances are unfolded by
the promoted abstract word-RAM headlines (`HeadlineClean.lean`, `HeadlineKeygenClean.lean`);
`CanonBitCodec` and the per-class query-cap helpers `capQ` / `capDec` / `capImpl` / `capQ₀`
(retained for legacy Form-1 proof bridges in `Proofs/IntermediateSpecs/`) are checked by Lean.

Defines the canonical bit-string codec class `BitCodec`, its prefix round-trip laws
`LawfulBitCodec` and (weaker) `CanonBitCodec`, 14 canonical boundary instances (`Unit`, `Bool`,
`Nat`, `Fin`, `BitVec`, `UInt8`, `Option`, `Prod`, `Sum`, `List`, `List.Vector`, and the `unifSpec`
/ single-oracle / summed-oracle query-answer sigma types), and the legacy per-class query-cap wrapper
`capQ` (with `capDec`, `capImpl`, `capQ₀`) retained for Form-1 proof bridges. These are
model-independent; the word-RAM cost model (`OracleWordRAM`) reads and writes oracle queries and
boundary values through the codecs.

The codecs were moved verbatim from the retired `NativeOracleTM.lean`, which adapted them from
historical `PR #1094` (commit `b9e0b1a38a`, retired `Complexity.lean`) by Charles Sutton
(`@charlessutton`).
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity
open OracleComp OracleSpec

/-- Canonical bit-string encoder and prefix decoder on a typed boundary domain `α`. -/
class BitCodec (α : Type) where
  encode : α → List Bool
  decode : List Bool → Option (α × List Bool)

/-- Prefix-free round-trip law for `BitCodec α`. -/
def LawfulBitCodec (α : Type) [BitCodec α] : Prop :=
  ∀ (x : α) (rest : List Bool), BitCodec.decode (BitCodec.encode x ++ rest) = some (x, rest)

/-- Canonical prefix round-trip: decoding an encoding (followed by any suffix) succeeds, consumes
exactly the encoding, and returns a value with the same encoding. Implied by `LawfulBitCodec`; it
admits codecs that identify values with equal encodings (e.g. lossy state codecs). -/
def CanonBitCodec (α : Type) [BitCodec α] : Prop :=
  ∀ (x : α) (rest : List Bool), ∃ y : α, BitCodec.decode (BitCodec.encode x ++ rest) = some (y, rest) ∧
    BitCodec.encode y = BitCodec.encode x

/-- Least-significant-bit-first binary representation of a natural number (`0 ↦ []`). -/
def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 => (decide ((n + 1) % 2 = 1)) :: natToBits ((n + 1) / 2)

/-- Decodes a least-significant-bit-first bit list back to a natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

instance instBitCodecUnit : BitCodec Unit where
  encode _ := []
  decode rest := some ((), rest)

instance instBitCodecBool : BitCodec Bool where
  encode b := [b]
  decode | b :: rest => some (b, rest) | [] => none

/-- Canonical `BitCodec` for `Nat`: `[true, b]` per LSB bit terminated by `[Bool.false, Bool.false]`. -/
instance instBitCodecNat : BitCodec Nat where
  encode n := ((natToBits n).flatMap fun b => [true, b]) ++ [false, false]
  decode bs := (decodeFramedBits bs).map fun (bits, rest) => (bitsToNat bits, rest)
where
  decodeFramedBits : List Bool → Option (List Bool × List Bool)
    | true :: b :: rest => (decodeFramedBits rest).map fun (acc, tail) => (b :: acc, tail)
    | false :: false :: rest => some ([], rest)
    | _ => none

instance instBitCodecFin (n : Nat) : BitCodec (Fin n) where
  encode i := BitCodec.encode i.val
  decode bs := match BitCodec.decode (α := Nat) bs with
    | some (v, rest) => if h : v < n then some (⟨v, h⟩, rest) else none
    | none => none

instance instBitCodecBitVec (w : Nat) : BitCodec (BitVec w) where
  encode v := List.ofFn fun (i : Fin w) => v.getLsbD i.val
  decode bs :=
    if bs.length < w then none else some (BitVec.ofNat w (bitsToNat (bs.take w)), bs.drop w)

instance instBitCodecUInt8 : BitCodec UInt8 where
  encode b := BitCodec.encode b.toBitVec
  decode bs := (BitCodec.decode (α := BitVec 8) bs).map fun (v, rest) => (UInt8.ofBitVec v, rest)

/-- Transport of a codec on `α` along `f : β → α`, decoding with `g : α → β`. -/
@[reducible] def BitCodec.via {α β : Type} [BitCodec α] (f : β → α) (g : α → β) : BitCodec β where
  encode x := BitCodec.encode (f x)
  decode bs := (BitCodec.decode (α := α) bs).map fun (a, rest) => (g a, rest)

/-- Canonical `BitCodec` on `UInt32` as its `BitVec 32` (32 bits). -/
instance instBitCodecUInt32 : BitCodec UInt32 :=
  BitCodec.via UInt32.toBitVec UInt32.ofBitVec

instance instBitCodecOption {α : Type} [BitCodec α] : BitCodec (Option α) where
  encode | none => [false] | some x => true :: BitCodec.encode x
  decode
    | false :: rest => some (none, rest)
    | true :: rest => (BitCodec.decode rest).map fun (x, tail) => (some x, tail)
    | [] => none

instance instBitCodecProd {α β : Type} [BitCodec α] [BitCodec β] : BitCodec (α × β) where
  encode p := BitCodec.encode p.1 ++ BitCodec.encode p.2
  decode bs := do
    let (a, r1) ← BitCodec.decode bs
    let (b, r2) ← BitCodec.decode r1
    some ((a, b), r2)

instance instBitCodecSum {α β : Type} [BitCodec α] [BitCodec β] : BitCodec (α ⊕ β) where
  encode | .inl a => false :: BitCodec.encode a | .inr b => true :: BitCodec.encode b
  decode
    | false :: rest => (BitCodec.decode rest).map fun (a, tail) => (.inl a, tail)
    | true :: rest => (BitCodec.decode rest).map fun (b, tail) => (.inr b, tail)
    | [] => none

instance instBitCodecList {α : Type} [BitCodec α] : BitCodec (List α) where
  encode := encodeList
  decode bs := decodeList bs.length bs
where
  encodeList : List α → List Bool
    | [] => [false]
    | x :: xs => true :: (BitCodec.encode x ++ encodeList xs)
  decodeList : Nat → List Bool → Option (List α × List Bool)
    | 0, _ => none
    | _ + 1, false :: rest => some ([], rest)
    | fuel + 1, true :: rest => do
        let (x, r1) ← BitCodec.decode rest
        let (xs, r2) ← decodeList fuel r1
        some (x :: xs, r2)
    | _ + 1, [] => none

instance instBitCodecVector {α : Type} [BitCodec α] (n : Nat) : BitCodec (List.Vector α n) where
  encode v := v.toList.flatMap BitCodec.encode
  decode bs := decodeVector n bs
where
  decodeVector : (m : Nat) → List Bool → Option (List.Vector α m × List Bool)
    | 0, bs => some (List.Vector.nil, bs)
    | k + 1, bs => do
        let (x, r1) ← BitCodec.decode bs
        let (xs, r2) ← decodeVector k r1
        some (x ::ᵥ xs, r2)

instance instBitCodecUnifSigma : BitCodec (Σ q : unifSpec.Domain, unifSpec.Range q) where
  encode qr := BitCodec.encode (qr.1, qr.2.val)
  decode bs := do
    let ((q, v), rest) ← BitCodec.decode (α := Nat × Nat) bs
    if h : v < q + 1 then some (⟨q, ⟨v, h⟩⟩, rest) else none

instance instBitCodecSingleOracleSigma {Q R : Type} [BitCodec Q] [BitCodec R] :
    BitCodec (Σ q : (Q →ₒ R).Domain, (Q →ₒ R).Range q) where
  encode qr := BitCodec.encode (qr.1, qr.2)
  decode bs := (BitCodec.decode (α := Q × R) bs).map fun ((q, r), rest) => (⟨q, r⟩, rest)

instance instBitCodecAddOracleSigma {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)] [BitCodec (Σ q : spec₂.Domain, spec₂.Range q)] :
    BitCodec (Σ q : (spec₁ + spec₂).Domain, (spec₁ + spec₂).Range q) where
  encode
    | ⟨.inl q₁, r₁⟩ => BitCodec.encode (Sum.inl (⟨q₁, r₁⟩ : Σ q, spec₁.Range q) :
        (Σ q, spec₁.Range q) ⊕ (Σ q, spec₂.Range q))
    | ⟨.inr q₂, r₂⟩ => BitCodec.encode (Sum.inr (⟨q₂, r₂⟩ : Σ q, spec₂.Range q) :
        (Σ q, spec₁.Range q) ⊕ (Σ q, spec₂.Range q))
  decode bs := do
    let (s, rest) ← BitCodec.decode
      (α := (Σ q : spec₁.Domain, spec₁.Range q) ⊕ (Σ q : spec₂.Domain, spec₂.Range q)) bs
    match s with
    | .inl ⟨q₁, r₁⟩ => some (⟨.inl q₁, r₁⟩, rest)
    | .inr ⟨q₂, r₂⟩ => some (⟨.inr q₂, r₂⟩, rest)

/-! ## Per-class query caps (`capQ`)

Copied verbatim from `Proofs/WordRAM/Form1/QueryCapTransfer.lean` (L5, commit `63d57a9`).
`capQ ps b d X` runs `X`, forwarding each query `i` and decrementing the budget of every class `j`
with `ps j i`; once some such class is exhausted it answers the statement-fixed default `d i`
without querying. The capped computation meets every class cap `b j` for every `X`, and equals `X`
whenever `X` already does. The counter bookkeeping is not charged to word-RAM time. -/

section Cap

variable {ι : Type} {T : OracleSpec ι} {k : ℕ}

/-- Decrement the budget of every class containing `i`. -/
def capDec (ps : Fin k → ι → Bool) (i : ι) (b : Fin k → ℕ) : Fin k → ℕ :=
  fun j => if ps j i = true then b j - 1 else b j

/-- Budget-capped forwarding of `T` queries. -/
def capImpl (ps : Fin k → ι → Bool) (d : (i : ι) → T i) :
    QueryImpl T (StateT (Fin k → ℕ) (OracleComp T)) :=
  QueryImpl.mk fun i => fun b =>
    if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
    else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))

/-- The capped computation. -/
def capQ {α : Type} (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (X : OracleComp T α) : OracleComp T α :=
  (simulateQ (capImpl ps d) X).run' b

/-- `capQ` with the `Inhabited` default answer for every query. -/
abbrev capQ₀ {α : Type} [∀ i, Inhabited (T.Range i)] (ps : Fin k → ι → Bool) (b : Fin k → ℕ)
    (X : OracleComp T α) : OracleComp T α :=
  capQ ps b (fun _ => default) X

end Cap

/-- Default answers of `unifSpec` (`0`). -/
instance instInhabitedUnifSpecRange (n : ℕ) : Inhabited (unifSpec.Range n) := ⟨(0 : Fin (n + 1))⟩

/-- Default answers of a summed oracle spec, componentwise. -/
instance instInhabitedAddSpecRange {ι₁ ι₂ : Type} {A : OracleSpec ι₁} {B : OracleSpec ι₂}
    [hA : ∀ i, Inhabited (A.Range i)] [hB : ∀ j, Inhabited (B.Range j)] :
    ∀ k, Inhabited ((A + B).Range k)
  | .inl i => hA i
  | .inr j => hB j

end MainSecurity
