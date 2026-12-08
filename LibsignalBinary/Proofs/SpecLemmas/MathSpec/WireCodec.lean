/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.MathSpec.WireCodec
import LibsignalBinary.Proofs.ProtoCodecRoundTrip

/-!
# Round-Trip & Wire-Codec Equivalence Proofs (`SpecLemmas.MathSpec.WireCodec`)

Proves:
1. Compositional `LawfulEnc` preservation for all combinators (`pure`, `elem`, `constBytes`,
   `fixedBytes`, `seq`, `bind`, `guard`);
2. `LawfulEnc` round-trip proofs for `protoVarint`, `spqrVarint`, `spqrNonEmptyPreamble`, and
   bounded-length `protoLengthDelimited` / `protoKey`;
3. Exact decoder equivalence between `spqrNonEmptyPreamble.decode` and
   `LibsignalSpqrV1.msg_preamble` on every non-empty wire message.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.SpecLemmas.MathSpec.WireCodec

open CryptoVerification.MathSpec.WireCodec (
  Enc LawfulEnc protoVarint protoKey protoLengthDelimited spqrVarint
  SpqrPreambleFields spqrNonEmptyPreamble
)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarintAux decodeVarint encodeVarintAux encodeVarint decodeKey encodeKey
  decodeVarint_encodeVarint decodeKey_encodeKey
)
open CryptoVerification.LibsignalSpqrV1 (
  MsgPreamble msg_preamble decode_varint decodeVarintLoop encode_varint encodeVarintLoop
)

/-! ## 1. Compositional `LawfulEnc` Combinator Laws -/

theorem lawfulEnc_pure {β : Type} : LawfulEnc (Enc.pure (β := β) ()) where
  decode_encode _ rest := by simp [Enc.pure]

theorem lawfulEnc_elem {β : Type} : LawfulEnc (Enc.elem (β := β)) where
  decode_encode _ _ := rfl

theorem lawfulEnc_constBytes {β : Type} [DecidableEq β] (tag : List β) :
    LawfulEnc (Enc.constBytes tag) where
  decode_encode _ rest := by
    simp [Enc.constBytes]

theorem lawfulEnc_fixedBytes {β : Type} (n : Nat) : LawfulEnc (Enc.fixedBytes (β := β) n) where
  decode_encode v rest := by
    unfold Enc.fixedBytes
    have hlen : v.toList.length = n := v.2
    have hle : n ≤ (v.toList ++ rest).length := by simp [hlen]
    simp only [hle, ↓reduceDIte]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      change (v.toList ++ rest).take n = v.toList
      simp [hlen]
    · simp [hlen]

theorem lawfulEnc_seq {β α₁ α₂ : Type} {E₁ : Enc β α₁} {E₂ : Enc β α₂}
    (h₁ : LawfulEnc E₁) (h₂ : LawfulEnc E₂) :
    LawfulEnc (Enc.seq E₁ E₂) where
  decode_encode p rest := by
    unfold Enc.seq
    dsimp only
    rw [List.append_assoc, h₁.decode_encode p.1 (E₂.encode p.2 ++ rest)]
    dsimp only [Bind.bind, Option.bind]
    rw [h₂.decode_encode p.2 rest]

theorem lawfulEnc_bind {β α : Type} {B : α → Type}
    {E₁ : Enc β α} {E₂ : (a : α) → Enc β (B a)}
    (h₁ : LawfulEnc E₁) (h₂ : ∀ a, LawfulEnc (E₂ a)) :
    LawfulEnc (Enc.bind E₁ E₂) where
  decode_encode s rest := by
    unfold Enc.bind
    dsimp only
    rw [List.append_assoc, h₁.decode_encode s.1 ((E₂ s.1).encode s.2 ++ rest)]
    dsimp only [Bind.bind, Option.bind]
    rw [(h₂ s.1).decode_encode s.2 rest]

theorem lawfulEnc_guard {β α : Type} {E : Enc β α} (hE : LawfulEnc E)
    (P : α → Prop) [DecidablePred P] :
    LawfulEnc (Enc.guard E P) where
  decode_encode s rest := by
    unfold Enc.guard
    dsimp only
    rw [hE.decode_encode s.val rest]
    simp [s.property]

/-! ## 2. Concrete Protobuf & SPQR Codec Round-Trips -/

/-- `protoVarint` satisfies `LawfulEnc` unconditionally for all `BitVec 64`. -/
theorem lawfulEnc_protoVarint : LawfulEnc protoVarint where
  decode_encode v rest := decodeVarint_encodeVarint v rest

/-- `protoKey` round-trips for every valid protobuf field tag `1 ≤ tag < 2^28`. -/
theorem protoKey_decode_encode (tag : Nat) (wt : WireType) (rest : List (BitVec 8))
    (h1 : 1 ≤ tag) (h2 : tag < 2 ^ 28) :
    protoKey.decode (protoKey.encode (tag, wt) ++ rest) = some ((tag, wt), rest) :=
  decodeKey_encodeKey tag wt rest h1 h2

/-- `protoLengthDelimited` round-trips for every payload whose byte length fits in `u64`. -/
theorem protoLengthDelimited_decode_encode (payload rest : List (BitVec 8))
    (hlen : payload.length < 2 ^ 64) :
    protoLengthDelimited.decode (protoLengthDelimited.encode payload ++ rest) =
      some (payload, rest) := by
  unfold protoLengthDelimited
  dsimp only
  rw [List.append_assoc, decodeVarint_encodeVarint]
  dsimp only [Bind.bind, Option.bind]
  have hnat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    simpa using Nat.mod_eq_of_lt hlen
  rw [hnat]
  simp

private theorem encodeVarintLoop_eq_encodeVarintAux :
    ∀ (fuel : Nat) (v : BitVec 64), encodeVarintLoop fuel v = encodeVarintAux fuel v
  | 0, _ => rfl
  | fuel + 1, v => by
    unfold encodeVarintLoop encodeVarintAux
    by_cases hlt : v.toNat < 0x80
    · have hbv : v < 0x80#64 := hlt
      simp only [hbv, hlt, ↓reduceIte, List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
      have hmask : v.toNat &&& (0x7f#64 : BitVec 64).toNat = v.toNat := by
        have hv128 : v.toNat < 128 := hlt
        change v.toNat &&& 127 = v.toNat
        rw [Nat.and_two_pow_sub_one_eq_mod _ 7]
        exact Nat.mod_eq_of_lt hv128
      rw [hmask]
    · have hbv : ¬ (v < 0x80#64) := hlt
      simp only [hbv, hlt, ↓reduceIte, List.cons.injEq]
      refine ⟨?_, encodeVarintLoop_eq_encodeVarintAux fuel (v >>> 7)⟩
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_and, hk, decide_true, Bool.true_and]
      have h1 : (0x80#8 : BitVec 8).getLsbD k = (0x80 : BitVec 64).getLsbD k := by
        revert k hk; decide
      have h2 : (0x7f#64 : BitVec 64).getLsbD k = (0x7F : BitVec 64).getLsbD k := rfl
      rw [h1, h2, Bool.or_comm]

theorem spqrVarint_encode_eq_proto (v : BitVec 64) :
    spqrVarint.encode v = protoVarint.encode v := by
  unfold spqrVarint protoVarint encode_varint encodeVarint
  simp only [List.nil_append]
  exact encodeVarintLoop_eq_encodeVarintAux 10 v

private theorem decodeVarintLoop_of_decodeVarintAux :
    ∀ (bs : List (BitVec 8)) (i : Nat) (acc v : BitVec 64) (rest : List (BitVec 8)),
      decodeVarintAux i acc bs = some (v, rest) →
      decodeVarintLoop i acc bs = some (v, rest)
  | [], _, _, _, _, h => by simp [decodeVarintAux] at h
  | b :: bs, i, acc, v, rest, h => by
    unfold decodeVarintAux at h
    unfold decodeVarintLoop
    have h7f : (0x7f#8 : BitVec 8) = 0x7F := rfl
    rw [h7f]
    by_cases hb : b.toNat ≤ 0x7F
    · have hand : b &&& 0x80#8 = 0#8 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        have hlt128 : b.toNat < 128 := by omega
        have hdiv : b.toNat / 128 = 0 := Nat.div_eq_of_lt hlt128
        change b.toNat &&& 128 = 0
        have hb7 : b.toNat.testBit 7 = false :=
          Nat.testBit_lt_two_pow (by omega : b.toNat < 2 ^ 7)
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk : k = 7
        · subst hk; simp [hb7]
        · have h128 : (128 : Nat).testBit k = false := by
            change (2 ^ 7 : Nat).testBit k = false
            rw [Nat.testBit_two_pow]
            simp [Ne.symm hk]
          simp [Nat.testBit_and, h128]
      simp only [hb, ↓reduceIte] at h
      simp only [hand, ↓reduceIte]
      by_cases hi9 : i = 9 ∧ 0x02 ≤ b.toNat
      · simp [hi9] at h
      · simpa [hi9] using h
    · have hand : b &&& 0x80#8 ≠ 0#8 := by
        intro h0
        have ht7 := congrArg (fun x : BitVec 8 => x.getLsbD 7) h0
        simp only [BitVec.getLsbD_and, show (0x80#8 : BitVec 8).getLsbD 7 = true by decide,
          Bool.and_true, BitVec.getLsbD_zero] at ht7
        have hbit : b.toNat.testBit 7 = false := ht7
        have hlt256 : b.toNat < 256 := b.isLt
        have hdiv : b.toNat / 128 % 2 = 0 := by
          simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hbit
        omega
      simp only [hb, ↓reduceIte] at h
      simp only [hand, ↓reduceIte]
      by_cases hi9 : i = 9
      · simp [hi9] at h
      · have hne10 : i + 1 ≠ CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN := by
          unfold CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN; omega
        simp only [hi9, ↓reduceIte] at h
        simp only [hne10, ↓reduceIte]
        exact decodeVarintLoop_of_decodeVarintAux bs (i + 1) _ v rest h

/-- `spqrVarint` satisfies `LawfulEnc` unconditionally for all `BitVec 64`. -/
theorem lawfulEnc_spqrVarint : LawfulEnc spqrVarint where
  decode_encode v rest := by
    unfold spqrVarint
    dsimp only
    rw [show encode_varint v [] = encodeVarint v from spqrVarint_encode_eq_proto v]
    exact decodeVarintLoop_of_decodeVarintAux _ 0 0#64 v rest (decodeVarint_encodeVarint v rest)

/-- `spqrNonEmptyPreamble` satisfies `LawfulEnc` by pure combinator composition. -/
theorem lawfulEnc_spqrNonEmptyPreamble : LawfulEnc spqrNonEmptyPreamble where
  decode_encode p rest := by
    have hraw : LawfulEnc
        (Enc.seq Enc.elem
          (Enc.seq (Enc.guard spqrVarint (fun e => e ≠ 0#64))
                   (Enc.guard spqrVarint (fun i => i.toNat < 2 ^ 32)))) :=
      lawfulEnc_seq lawfulEnc_elem
        (lawfulEnc_seq (lawfulEnc_guard lawfulEnc_spqrVarint _)
                       (lawfulEnc_guard lawfulEnc_spqrVarint _))
    unfold spqrNonEmptyPreamble
    dsimp only
    rw [hraw.decode_encode (p.version, (p.epoch, p.index)) rest]
    rfl

/-! ## 3. Exact Equivalence Between `spqrNonEmptyPreamble` and `LibsignalSpqrV1.msg_preamble` -/

/-- On every non-empty byte stream `b :: bs`, the compositional sealed decoder
`spqrNonEmptyPreamble.decode` agrees identically with `LibsignalSpqrV1.msg_preamble` (succeeding
on the exact same inputs with the exact same `(version, epoch, index, remaining)` fields). -/
theorem spqrNonEmptyPreamble_decode_eq_msgPreamble (b : BitVec 8) (bs : List (BitVec 8)) :
    (spqrNonEmptyPreamble.decode (b :: bs)).map
      (fun (p, rest) =>
        ({ version := p.version, epoch := p.epoch.val,
           index := p.index.val.setWidth 32, remaining := rest } : MsgPreamble)) =
    (msg_preamble (b :: bs)).toOption := by
  unfold spqrNonEmptyPreamble msg_preamble Enc.seq Enc.elem Enc.guard spqrVarint decode_varint
  dsimp only [Bind.bind, Option.bind, Except.bind]
  cases h1 : decodeVarintLoop 0 0#64 bs with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨epoch, rest1⟩
    by_cases he : epoch = 0#64
    · simp [he, Except.toOption]
    · simp only [he, ↓reduceIte, ne_eq, not_false_eq_true, ↓reduceDIte]
      cases h2 : decodeVarintLoop 0 0#64 rest1 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨idx, rest2⟩
        by_cases hi : idx.toNat < 4294967296 <;> simp [hi, Except.toOption]

end LibsignalBinary.Proofs.SpecLemmas.MathSpec.WireCodec
