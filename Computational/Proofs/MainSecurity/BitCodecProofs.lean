/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec

/-!
# `LawfulBitCodec` Round-Trip Theorems for the Canonical Boundary `BitCodec`s

**Checked by Lean.** Not in the trusted specification closure.

Proves prefix round-trip lawfulness (`LawfulBitCodec`) for all 14 canonical boundary `BitCodec`
instances of `Computational/Specifications/MainSecurity/BitCodec.lean`. Moved verbatim (§1) from
the retired `NativeOracleTMProofs.lean`.

## Attribution

Adapted in part from commit `b9e0b1a38a`
(`Computational/Proofs/MainSecurity/ComplexityProofs.lean`) by Charles Sutton (`@charlessutton`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec natToBits bitsToNat
  instBitCodecUnit instBitCodecBool instBitCodecNat
  instBitCodecFin instBitCodecBitVec instBitCodecUInt8 instBitCodecOption instBitCodecProd
  instBitCodecSum instBitCodecList instBitCodecVector instBitCodecUnifSigma
  instBitCodecSingleOracleSigma instBitCodecAddOracleSigma)

namespace Computational.Proofs.MainSecurity.BitCodecProofs

/-- Proof-side alias for `instBitCodecBitVec.decode`. -/
@[expose] def decodeBitVec (w : Nat) (bs : List Bool) : Option (BitVec w × List Bool) :=
  if bs.length < w then none else some (BitVec.ofNat w (bitsToNat (bs.take w)), bs.drop w)

/-- Proof-side alias for `instBitCodecList.encodeList`. -/
abbrev encodeList {α : Type} [BitCodec α] : List α → List Bool :=
  instBitCodecList.encodeList

/-- Proof-side alias for `instBitCodecList.decodeList`. -/
abbrev decodeList {α : Type} [BitCodec α] : Nat → List Bool → Option (List α × List Bool) :=
  instBitCodecList.decodeList

/-- Proof-side alias for `instBitCodecVector.decodeVector`. -/
abbrev decodeVector {α : Type} [BitCodec α] (n : Nat) (bs : List Bool) :
    Option (List.Vector α n × List Bool) :=
  instBitCodecVector.decodeVector n bs

/-! ## 1. `LawfulBitCodec` Round-Trip Theorems -/

/-- Any lawful `BitCodec α` yields an injective bit-string embedding `α ↪ List Bool`. -/
@[expose] def BitCodec.embedding {α : Type} [BitCodec α] (h : LawfulBitCodec α) : α ↪ List Bool where
  toFun := BitCodec.encode
  inj' x y hxy := by
    have hx := h x []
    have hy := h y []
    rw [List.append_nil] at hx hy
    rw [hxy, hy] at hx
    exact (Prod.mk.inj (Option.some.inj hx)).1.symm

@[simp]
theorem bitCodec_embedding_apply {α : Type} [BitCodec α] (h : LawfulBitCodec α) (x : α) :
    (BitCodec.embedding h) x = BitCodec.encode x := rfl

/-- Self-delimiting bit-frame encoder paired with `instBitCodecNat.decodeFramedBits`. -/
@[expose] def encodeRawBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Alias for `instBitCodecNat.decodeFramedBits`. -/
abbrev decodeRawBits : List Bool → Option (List Bool × List Bool) :=
  instBitCodecNat.decodeFramedBits

theorem decodeRawBits_encodeRawBits (bs rest : List Bool) :
    instBitCodecNat.decodeFramedBits (encodeRawBits bs ++ rest) = some (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hcons : encodeRawBits (b :: bs) ++ rest = true :: b :: (encodeRawBits bs ++ rest) := by
      simp [encodeRawBits]
    rw [hcons, instBitCodecNat.decodeFramedBits, ih]
    rfl

/-- Explicit self-delimiting codec on `List Bool` (`2 * bs.length + 2` bits; kept as a `def`
    rather than an `instance` so `instBitCodecList` remains canonical on `List Bool`). -/
@[instance_reducible, expose] def rawBitsCodec : BitCodec (List Bool) where
  encode := encodeRawBits
  decode := instBitCodecNat.decodeFramedBits

theorem lawfulBitCodec_rawBits : @LawfulBitCodec (List Bool) rawBitsCodec :=
  decodeRawBits_encodeRawBits

theorem bitsToNat_lt_two_pow (bs : List Bool) :
    bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b tail ih =>
    cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ k =>
      unfold natToBits bitsToNat
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      rw [ih ((k + 1) / 2) hdiv]
      by_cases hmod : (k + 1) % 2 = 1 <;> simp [hmod] <;> omega

theorem lawfulBitCodec_unit : LawfulBitCodec Unit := by
  intro u rest
  cases u
  rfl

@[simp]
theorem encode_unit_length (u : Unit) : (BitCodec.encode u).length = 0 := rfl

theorem lawfulBitCodec_bool : LawfulBitCodec Bool := by
  intro _ _
  rfl

@[simp]
theorem encode_bool_length (b : Bool) : (BitCodec.encode b).length = 1 := rfl

theorem lawfulBitCodec_nat : LawfulBitCodec Nat := by
  intro n rest
  change (instBitCodecNat.decodeFramedBits (encodeRawBits (natToBits n) ++ rest)).map
    (fun (bits, r) => (bitsToNat bits, r)) = some (n, rest)
  rw [decodeRawBits_encodeRawBits]
  simp [bitsToNat_natToBits]

theorem lawfulBitCodec_fin (n : Nat) : LawfulBitCodec (Fin n) := by
  intro i rest
  change (match BitCodec.decode (α := Nat) (BitCodec.encode i.val ++ rest) with
    | some (v, r) => if h : v < n then some (⟨v, h⟩, r) else none
    | none => none) = some (i, rest)
  rw [lawfulBitCodec_nat i.val rest]
  simp [i.isLt]

@[simp]
theorem encode_bitVec_length {w : Nat} (v : BitVec w) : (BitCodec.encode v).length = w := by
  simp [BitCodec.encode]

theorem bitsToNat_ofFn_testBit (w n : Nat) :
    bitsToNat (List.ofFn fun i : Fin w => n.testBit i.val) = n % 2 ^ w := by
  induction w generalizing n with
  | zero =>
    simp [bitsToNat, Nat.mod_one]
  | succ w ih =>
    have hbit : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      have hlt2 : n % 2 < 2 := Nat.mod_lt n (by omega)
      by_cases h : n % 2 = 1
      · simp [h]
      · have h0 : n % 2 = 0 := by omega
        simp [h0]
    have htail :
        (List.ofFn fun i : Fin w => n.testBit (i.val + 1)) =
          List.ofFn fun i : Fin w => (n / 2).testBit i.val := by
      congr 1
      funext i
      exact Nat.testBit_succ n i.val
    have hdiv : n % 2 + 2 * (n / 2 % 2 ^ w) = n % (2 ^ w * 2) := by
      set q := n / 2 / 2 ^ w
      set r := n / 2 % 2 ^ w
      have h1 : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have h2 : 2 ^ w * q + r = n / 2 := Nat.div_add_mod (n / 2) (2 ^ w)
      have hr : r < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      have hlt : n % 2 + 2 * r < 2 ^ w * 2 := by omega
      have hn : n = (n % 2 + 2 * r) + (2 ^ w * 2) * q := by
        calc n = 2 * (n / 2) + n % 2 := h1.symm
          _ = 2 * (2 ^ w * q + r) + n % 2 := by rw [← h2]
          _ = (n % 2 + 2 * r) + (2 ^ w * 2) * q := by ring
      conv_rhs => rw [hn]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [List.ofFn_succ, Fin.val_zero]
    simp only [Fin.val_succ, bitsToNat]
    rw [hbit, htail, ih (n / 2), Nat.pow_succ, hdiv]

theorem take_append_of_eq_length {α : Type*} {a b : List α} {n : Nat} (h : a.length = n) :
    (a ++ b).take n = a := by
  subst h
  exact List.take_left

theorem drop_append_of_eq_length {α : Type*} {a b : List α} {n : Nat} (h : a.length = n) :
    (a ++ b).drop n = b := by
  subst h
  exact List.drop_left

theorem lawfulBitCodec_bitVec (w : Nat) : LawfulBitCodec (BitVec w) := by
  intro v rest
  let encV : List Bool := List.ofFn fun i : Fin w => v.getLsbD i.val
  change decodeBitVec w (encV ++ rest) = some (v, rest)
  have hlen : encV.length = w := by simp [encV]
  unfold decodeBitVec
  have hnotlt : ¬ (encV ++ rest).length < w := by simp [hlen]
  simp only [hnotlt, ↓reduceIte]
  have henc : encV = List.ofFn fun i : Fin w => v.toNat.testBit i.val := rfl
  rw [take_append_of_eq_length hlen, drop_append_of_eq_length hlen, henc,
    bitsToNat_ofFn_testBit, Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

@[simp]
theorem encode_uint8_length (b : UInt8) : (BitCodec.encode b).length = 8 := by
  simp [BitCodec.encode]

theorem lawfulBitCodec_uint8 : LawfulBitCodec UInt8 := by
  intro b rest
  change (BitCodec.decode (α := BitVec 8) (BitCodec.encode b.toBitVec ++ rest)).map
    (fun (v, tail) => (UInt8.ofBitVec v, tail)) = some (b, rest)
  rw [lawfulBitCodec_bitVec 8 b.toBitVec rest]
  simp

theorem lawfulBitCodec_option {α : Type} [BitCodec α] (hα : LawfulBitCodec α) :
    LawfulBitCodec (Option α) := by
  intro o rest
  cases o with
  | none => rfl
  | some x =>
    change (BitCodec.decode (BitCodec.encode x ++ rest)).map
      (fun (y, tail) => (some y, tail)) = some (some x, rest)
    rw [hα x rest]
    rfl

@[simp]
theorem encode_prod_eq {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    BitCodec.encode (a, b) = BitCodec.encode a ++ BitCodec.encode b := rfl

@[simp]
theorem encode_prod_length {α β : Type} [BitCodec α] [BitCodec β] (p : α × β) :
    (BitCodec.encode p).length = (BitCodec.encode p.1).length + (BitCodec.encode p.2).length := by
  simp [BitCodec.encode]

theorem lawfulBitCodec_prod {α β : Type} [BitCodec α] [BitCodec β]
    (hα : LawfulBitCodec α) (hβ : LawfulBitCodec β) : LawfulBitCodec (α × β) := by
  intro ⟨a, b⟩ rest
  change (do
    let (a', r1) ← BitCodec.decode (BitCodec.encode a ++ BitCodec.encode b ++ rest)
    let (b', r2) ← BitCodec.decode r1
    some ((a', b'), r2)) = some ((a, b), rest)
  rw [List.append_assoc, hα a (BitCodec.encode b ++ rest)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hβ b rest]
  rfl

@[simp]
theorem encode_sum_inl {α β : Type} [BitCodec α] [BitCodec β] (a : α) :
    BitCodec.encode (Sum.inl a : α ⊕ β) = false :: BitCodec.encode a := rfl

@[simp]
theorem encode_sum_inr {α β : Type} [BitCodec α] [BitCodec β] (b : β) :
    BitCodec.encode (Sum.inr b : α ⊕ β) = true :: BitCodec.encode b := rfl

theorem lawfulBitCodec_sum {α β : Type} [BitCodec α] [BitCodec β]
    (hα : LawfulBitCodec α) (hβ : LawfulBitCodec β) : LawfulBitCodec (α ⊕ β) := by
  intro s rest
  cases s with
  | inl a =>
    change (BitCodec.decode (BitCodec.encode a ++ rest)).map
      (fun (a', tail) => (Sum.inl a', tail)) = some (Sum.inl a, rest)
    rw [hα a rest]
    rfl
  | inr b =>
    change (BitCodec.decode (BitCodec.encode b ++ rest)).map
      (fun (b', tail) => (Sum.inr b', tail)) = some (Sum.inr b, rest)
    rw [hβ b rest]
    rfl

theorem encodeList_length_ge_succ {α : Type} [BitCodec α] (xs : List α) :
    xs.length + 1 ≤ (encodeList xs).length := by
  induction xs with
  | nil => simp [encodeList, instBitCodecList.encodeList]
  | cons _ xs ih =>
    simp only [encodeList] at ih
    simp only [encodeList, instBitCodecList.encodeList, List.length_cons, List.length_append]
    omega

theorem decodeList_encodeList {α : Type} [BitCodec α] (hα : LawfulBitCodec α) :
    ∀ (xs : List α) (fuel : Nat) (rest : List Bool),
      xs.length + 1 ≤ fuel →
      decodeList fuel (encodeList xs ++ rest) = some (xs, rest)
  | [], _ + 1, _, _ => rfl
  | x :: xs, fuel + 1, rest, hfuel => by
      have hcons :
          encodeList (x :: xs) ++ rest =
            true :: (BitCodec.encode x ++ (encodeList xs ++ rest)) := by
        simp [encodeList, instBitCodecList.encodeList]
      rw [hcons]
      dsimp only [decodeList, instBitCodecList.decodeList]
      rw [hα x (encodeList xs ++ rest)]
      simp only [Option.bind_eq_bind, Option.bind_some]
      change (do let (ys, r2) ← decodeList fuel (encodeList xs ++ rest); some (x :: ys, r2)) =
        some (x :: xs, rest)
      rw [decodeList_encodeList hα xs fuel rest (by simp at hfuel; omega)]
      rfl

theorem lawfulBitCodec_list {α : Type} [BitCodec α] (hα : LawfulBitCodec α) :
    LawfulBitCodec (List α) := by
  intro xs rest
  have hfuel : xs.length + 1 ≤ (encodeList xs ++ rest).length := by
    have h1 := encodeList_length_ge_succ xs
    simp only [List.length_append]
    omega
  exact decodeList_encodeList hα xs (encodeList xs ++ rest).length rest hfuel

theorem lawfulBitCodec_vector {α : Type} [BitCodec α] (n : Nat) (hα : LawfulBitCodec α) :
    LawfulBitCodec (List.Vector α n) := by
  induction n with
  | zero =>
    intro v rest
    rw [List.Vector.eq_nil v]
    rfl
  | succ k ih =>
    intro v rest
    rw [← List.Vector.cons_head_tail v]
    set x := v.head
    set xs := v.tail
    have happ : BitCodec.encode (x ::ᵥ xs) ++ rest =
        BitCodec.encode x ++ (BitCodec.encode xs ++ rest) := by
      change ((x ::ᵥ xs).toList.flatMap BitCodec.encode) ++ rest =
        BitCodec.encode x ++ (xs.toList.flatMap BitCodec.encode ++ rest)
      rw [List.Vector.toList_cons, List.flatMap_cons, List.append_assoc]
    change decodeVector (k + 1) (BitCodec.encode (x ::ᵥ xs) ++ rest) = some (x ::ᵥ xs, rest)
    rw [happ]
    dsimp only [decodeVector, instBitCodecVector.decodeVector]
    rw [hα x (BitCodec.encode xs ++ rest)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change (do let (ys, r2) ← BitCodec.decode (BitCodec.encode xs ++ rest); some (x ::ᵥ ys, r2)) =
      some (x ::ᵥ xs, rest)
    rw [ih xs rest]
    rfl

theorem lawfulBitCodec_unifSigma :
    LawfulBitCodec (Σ q : unifSpec.Domain, unifSpec.Range q) := by
  intro ⟨q, r⟩ rest
  change (do
    let ((q', v), tail) ← BitCodec.decode (α := Nat × Nat) (BitCodec.encode (q, r.val) ++ rest)
    if h : v < q' + 1 then
      some (Sigma.mk (β := unifSpec.Range) q' (⟨v, h⟩ : Fin (q' + 1)), tail)
    else none) = some (Sigma.mk (β := unifSpec.Range) q r, rest)
  rw [lawfulBitCodec_prod lawfulBitCodec_nat lawfulBitCodec_nat (q, r.val) rest]
  simp [Nat.lt_succ_iff.mp r.isLt]

theorem lawfulBitCodec_singleOracleSigma {Q R : Type} [BitCodec Q] [BitCodec R]
    (hQ : LawfulBitCodec Q) (hR : LawfulBitCodec R) :
    LawfulBitCodec (Σ q : (Q →ₒ R).Domain, (Q →ₒ R).Range q) := by
  intro ⟨q, r⟩ rest
  change (BitCodec.decode (α := Q × R) (BitCodec.encode (q, r) ++ rest)).map
    (fun ((q', r'), tail) => (Sigma.mk (β := (Q →ₒ R).Range) q' r', tail)) =
    some (Sigma.mk (β := (Q →ₒ R).Range) q r, rest)
  rw [lawfulBitCodec_prod hQ hR (q, r) rest]
  rfl

theorem lawfulBitCodec_addOracleSigma {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    [BitCodec (Σ q : spec₂.Domain, spec₂.Range q)]
    (h₁ : LawfulBitCodec (Σ q : spec₁.Domain, spec₁.Range q))
    (h₂ : LawfulBitCodec (Σ q : spec₂.Domain, spec₂.Range q)) :
    LawfulBitCodec (Σ q : (spec₁ + spec₂).Domain, (spec₁ + spec₂).Range q) := by
  intro qr rest
  rcases qr with ⟨q₁ | q₂, r⟩
  · change (do
      let (s, tail) ← BitCodec.decode
        (α := (Σ q : spec₁.Domain, spec₁.Range q) ⊕ (Σ q : spec₂.Domain, spec₂.Range q))
        (BitCodec.encode (Sum.inl (⟨q₁, r⟩ : Σ q, spec₁.Range q) :
          (Σ q, spec₁.Range q) ⊕ (Σ q, spec₂.Range q)) ++ rest)
      match s with
      | .inl ⟨q₁', r₁'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inl q₁') r₁', tail)
      | .inr ⟨q₂', r₂'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inr q₂') r₂', tail)) =
      some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inl q₁) r, rest)
    rw [lawfulBitCodec_sum h₁ h₂ _ rest]
    rfl
  · change (do
      let (s, tail) ← BitCodec.decode
        (α := (Σ q : spec₁.Domain, spec₁.Range q) ⊕ (Σ q : spec₂.Domain, spec₂.Range q))
        (BitCodec.encode (Sum.inr (⟨q₂, r⟩ : Σ q, spec₂.Range q) :
          (Σ q, spec₁.Range q) ⊕ (Σ q, spec₂.Range q)) ++ rest)
      match s with
      | .inl ⟨q₁', r₁'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inl q₁') r₁', tail)
      | .inr ⟨q₂', r₂'⟩ => some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inr q₂') r₂', tail)) =
      some (Sigma.mk (β := (spec₁ + spec₂).Range) (.inr q₂) r, rest)
    rw [lawfulBitCodec_sum h₁ h₂ _ rest]
    rfl

/-- A lawful codec is canonical (`CanonBitCodec`, the D-8 range law of the RAM predicates). -/
theorem _root_.MainSecurity.LawfulBitCodec.canon {α : Type} [BitCodec α] (h : LawfulBitCodec α) :
    _root_.MainSecurity.CanonBitCodec α :=
  fun x rest => ⟨x, h x rest, rfl⟩

end Computational.Proofs.MainSecurity.BitCodecProofs
