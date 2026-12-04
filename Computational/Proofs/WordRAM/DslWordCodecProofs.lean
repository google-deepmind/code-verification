/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Spec.WordCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import

/-!
# Lawfulness and length bounds for the word-aligned DSL codecs

Proofs for `Computational/Specifications/MainSecurity/DslWordCodec.lean`.

* Packing: `packBits_spec` (unpacking `packBits W bs` gives `bs` plus `< W` zero bits),
  `packBits_length`, `packBits_lt`, `packBits_flatMap` (`packBits` inverts `flatMap wordBits` on
  words `< 2^W`).
* `Ty.WFits W t v`: the length words of `t.wordEnc W v` fit (`< 2^W`); `wFits_of_valFitsW` derives
  it from the compiler's `ValFitsW`.
* `Ty.LooseWordEnc W t v ws`: `ws` is a word image of `v` up to padding bits of blobs (and the
  one-limb form `[1, n]` of a fitting `nat`); `looseWordEnc_wordEnc` (the canonical encoding is
  one).
* **Lawfulness**: `wordDec_loose` (decoding any loose image), `wordDec_wordEnc`,
  `wordCodec_decode_encode` (the codec round-trips on `WFits` values of `NoTbl` types), the tagged
  codecs `wordSigma_decode_loose` / `wordSigma_decode_encode` / `wordAns_decode_encode`.
  An unconditional `LawfulBitCodec` is impossible for any length-word layout (a length `≥ 2^W`
  does not fit a word), so lawfulness is stated under `WFits`.
* `wordEnc_lt`, `packBits_encode`: the RAM's `packBits` of the codec's bits is `wordEnc`.
* **Length**: `wordEnc_length_le` (`words ≤ tyNodes t * (bits + 1)`, bits of the structural
  `Ty.bitCodec`), `wordEnc_length_le_fits` (with `Ty.encode_length_le`: linear in the block bound).
* Macro tables: `opMacros_run`, `sampMacros_run`, `opSampMacros_run_op`, `opSampMacros_run_samp`
  and the cost lemmas.
-/

public section

set_option autoImplicit false

open ReductionDsl (Sig Ty SigCodec Ops Samplers readWord readWordsBits decodeN wordSigmaCodec
  wordAnsCodec opMacros sampMacros opSampMacros)
open MainSecurity (BitCodec LawfulBitCodec RAMMacros natToBits bitsToNat packBits packBitsAux
  wordBits wordsFor)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_natToBits bitsToNat_lt_two_pow
  bitsToNat_ofFn_testBit take_append_of_eq_length drop_append_of_eq_length encodeList)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open OracleComp OracleSpec

namespace Computational.Proofs.WordRAM.DslWordCodecProofs

variable {S : Sig}

/-! ## Predicates on word images (declared in `ReductionDsl`, for dot notation) -/

/-- The length words of `t.wordEnc W v` fit a `W`-bit word. -/
@[expose] def _root_.ReductionDsl.Ty.WFits (W : Nat) [SigCodec S] : (t : Ty S) → t.denote → Prop
  | .base b, v => ((SigCodec.codec b).encode v).length < 2 ^ W
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => (packBits W (natToBits n)).length < 2 ^ W
  | .opt _, Option.none => True
  | .opt t, Option.some a => t.WFits W a
  | .prod t u, v => t.WFits W v.1 ∧ u.WFits W v.2
  | .sum t _, Sum.inl a => t.WFits W a
  | .sum _ u, Sum.inr b => u.WFits W b
  | .list t, l => l.length < 2 ^ W ∧ ∀ x ∈ l, t.WFits W x
  | .tbl _, _ => True

/-- `ws` is a word image of `v`: the canonical `wordEnc` except that blob payload words may carry
arbitrary padding bits beyond the blob's length and a fitting `nat` may use the one-limb form
`[1, n]`. -/
@[expose] def _root_.ReductionDsl.Ty.LooseWordEnc (W : Nat) [SigCodec S] : (t : Ty S) → t.denote → List Nat → Prop
  | .base b, v, ws =>
      ∃ pw, ws = ((SigCodec.codec b).encode v).length :: pw ∧
        pw.length = wordsFor W ((SigCodec.codec b).encode v).length ∧
        (pw.flatMap (wordBits W)).take ((SigCodec.codec b).encode v).length =
          (SigCodec.codec b).encode v
  | .unit, _, ws => ws = []
  | .bool, v, ws => ws = [if v then 1 else 0]
  | .nat, n, ws =>
      ws = (packBits W (natToBits n)).length :: packBits W (natToBits n) ∨
        (n < 2 ^ W ∧ ws = [1, n])
  | .opt _, Option.none, ws => ws = [0]
  | .opt t, Option.some a, ws => ∃ ws', ws = 1 :: ws' ∧ t.LooseWordEnc W a ws'
  | .prod t u, v, ws =>
      ∃ w₁ w₂, ws = w₁ ++ w₂ ∧ t.LooseWordEnc W v.1 w₁ ∧ u.LooseWordEnc W v.2 w₂
  | .sum t _, Sum.inl a, ws => ∃ ws', ws = 0 :: ws' ∧ t.LooseWordEnc W a ws'
  | .sum _ u, Sum.inr b, ws => ∃ ws', ws = 1 :: ws' ∧ u.LooseWordEnc W b ws'
  | .list t, l, ws =>
      ∃ cs : List (List Nat), ws = l.length :: cs.flatten ∧ List.Forall₂ (t.LooseWordEnc W) l cs
  | .tbl _, _, _ => False

/-! ## 1. Words and packing -/

theorem wordBits_length (W v : Nat) : (wordBits W v).length = W := by
  simp [wordBits]

theorem bitsToNat_wordBits {W v : Nat} (hv : v < 2 ^ W) : bitsToNat (wordBits W v) = v := by
  unfold wordBits
  rw [bitsToNat_ofFn_testBit, Nat.mod_eq_of_lt hv]

theorem readWord_append {W v : Nat} (hv : v < 2 ^ W) (rest : List Bool) :
    readWord W (wordBits W v ++ rest) = some (v, rest) := by
  have hl := wordBits_length W v
  unfold readWord
  rw [ite_eq_right (by rw [List.length_append, hl]; omega), take_append_of_eq_length hl,
    drop_append_of_eq_length hl, bitsToNat_wordBits hv]

theorem flatMap_wordBits_length (W : Nat) (ws : List Nat) :
    (ws.flatMap (wordBits W)).length = ws.length * W := by
  induction ws with
  | nil => simp
  | cons v ws ih =>
    rw [List.flatMap_cons, List.length_append, wordBits_length, ih, List.length_cons, Nat.succ_mul]
    omega

theorem readWordsBits_append {W n : Nat} {bs : List Bool} (h : bs.length = n * W)
    (rest : List Bool) : readWordsBits W n (bs ++ rest) = some (bs, rest) := by
  unfold readWordsBits
  rw [ite_eq_right (by rw [List.length_append, h]; omega), take_append_of_eq_length h,
    drop_append_of_eq_length h]

theorem bitsToNat_replicate_false (k : Nat) : bitsToNat (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToNat, ih]

theorem bitsToNat_append_replicate (bs : List Bool) (k : Nat) :
    bitsToNat (bs ++ List.replicate k false) = bitsToNat bs := by
  induction bs with
  | nil => simp [bitsToNat_replicate_false, bitsToNat]
  | cons b bs ih => simp [bitsToNat, ih]

theorem testBit_bitsToNat_cons_zero (c : Bool) (cs : List Bool) :
    (bitsToNat (c :: cs)).testBit 0 = c := by
  rw [Nat.testBit_zero]
  cases c
  · simp only [bitsToNat, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]; omega
  · simp only [bitsToNat, ite_true, decide_eq_true_eq]; omega

theorem bitsToNat_cons_div_two (c : Bool) (cs : List Bool) :
    bitsToNat (c :: cs) / 2 = bitsToNat cs := by
  cases c <;> simp only [bitsToNat, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- The word of a chunk of `≤ W` bits expands back to the chunk, zero-padded to `W` bits. -/
theorem wordBits_bitsToNat : ∀ {W : Nat} (cs : List Bool), cs.length ≤ W →
    wordBits W (bitsToNat cs) = cs ++ List.replicate (W - cs.length) false
  | W, [], _ => by
      simp only [bitsToNat, wordBits, Nat.zero_testBit, List.nil_append, List.length_nil,
        Nat.sub_zero]
      exact List.ext_get (by simp) (by simp)
  | 0, _ :: _, h => by simp at h
  | W + 1, c :: cs, h => by
      have ih := wordBits_bitsToNat (W := W) cs (by simp at h; omega)
      have hs : wordBits (W + 1) (bitsToNat (c :: cs)) =
          (bitsToNat (c :: cs)).testBit 0 :: wordBits W (bitsToNat (c :: cs) / 2) := by
        simp only [wordBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
      rw [hs, testBit_bitsToNat_cons_zero, bitsToNat_cons_div_two, ih]
      simp

/-- Unpacking `packBitsAux` gives the bits plus fewer than `W` zero bits. -/
theorem packBitsAux_spec {W : Nat} (hW : 0 < W) : ∀ (fuel : Nat) (bs : List Bool),
    bs.length ≤ fuel * W →
    ∃ k, k < W ∧ (packBitsAux W fuel bs).flatMap (wordBits W) = bs ++ List.replicate k false
  | 0, bs, h => ⟨0, hW, by
      have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this; rfl⟩
  | fuel + 1, [], _ => ⟨0, hW, by simp [packBitsAux]⟩
  | fuel + 1, b :: bs, h => by
      have hp : packBitsAux W (fuel + 1) (b :: bs) =
          bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W) := rfl
      rw [hp, List.flatMap_cons, wordBits_bitsToNat _ (List.length_take_le _ _)]
      by_cases hle : (b :: bs).length ≤ W
      · rw [List.drop_eq_nil_of_le hle, List.take_of_length_le hle]
        refine ⟨W - (b :: bs).length, ?_, ?_⟩
        · simp only [List.length_cons] at hle ⊢; omega
        · cases fuel <;> simp [packBitsAux]
      · have hd : ((b :: bs).drop W).length ≤ fuel * W := by
          rw [List.length_drop]; rw [Nat.succ_mul] at h; omega
        obtain ⟨k, hk, he⟩ := packBitsAux_spec hW fuel ((b :: bs).drop W) hd
        refine ⟨k, hk, ?_⟩
        rw [he, List.length_take, show min W (b :: bs).length = W by omega, Nat.sub_self,
          List.replicate_zero, List.append_nil, ← List.append_assoc, List.take_append_drop]

theorem le_wordsFor_mul {W : Nat} (hW : 0 < W) (n : Nat) : n ≤ wordsFor W n * W := by
  unfold wordsFor
  rw [ite_eq_right (by omega)]
  have h1 := Nat.div_add_mod (n + W - 1) W
  have h2 := Nat.mod_lt (n + W - 1) hW
  rw [Nat.mul_comm]
  omega

theorem packBits_spec {W : Nat} (hW : 0 < W) (bs : List Bool) :
    ∃ k, k < W ∧ (packBits W bs).flatMap (wordBits W) = bs ++ List.replicate k false :=
  packBitsAux_spec hW _ bs (le_wordsFor_mul hW _)

theorem packBits_length {W : Nat} (hW : 0 < W) (bs : List Bool) :
    (packBits W bs).length = wordsFor W bs.length := by
  obtain ⟨k, hk, he⟩ := packBits_spec hW bs
  have hl := congrArg List.length he
  rw [flatMap_wordBits_length, List.length_append, List.length_replicate] at hl
  unfold wordsFor
  rw [ite_eq_right (by omega)]
  symm
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul]; omega

theorem packBitsAux_lt (W : Nat) :
    ∀ (fuel : Nat) (bs : List Bool), ∀ x ∈ packBitsAux W fuel bs, x < 2 ^ W
  | 0, _ => by simp [packBitsAux]
  | _ + 1, [] => by simp [packBitsAux]
  | fuel + 1, b :: bs => by
      intro x hx
      change x ∈ bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W) at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact lt_of_lt_of_le (bitsToNat_lt_two_pow _)
          (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
      · exact packBitsAux_lt W fuel _ x hx

theorem packBits_lt (W : Nat) (bs : List Bool) : ∀ x ∈ packBits W bs, x < 2 ^ W :=
  packBitsAux_lt W _ bs

theorem packBitsAux_length_le {W : Nat} (hW : 0 < W) :
    ∀ (fuel : Nat) (bs : List Bool), (packBitsAux W fuel bs).length ≤ bs.length
  | 0, _ => by simp [packBitsAux]
  | _ + 1, [] => by simp [packBitsAux]
  | fuel + 1, b :: bs => by
      change (bitsToNat _ :: packBitsAux W fuel ((b :: bs).drop W)).length ≤ _
      have := packBitsAux_length_le hW fuel ((b :: bs).drop W)
      simp only [List.length_cons, List.length_drop] at this ⊢
      omega

theorem packBits_length_le {W : Nat} (hW : 0 < W) (bs : List Bool) :
    (packBits W bs).length ≤ bs.length :=
  packBitsAux_length_le hW _ bs

theorem packBitsAux_flatMap {W : Nat} (hW : 0 < W) : ∀ (ws : List Nat) (fuel : Nat),
    ws.length ≤ fuel → (∀ x ∈ ws, x < 2 ^ W) → packBitsAux W fuel (ws.flatMap (wordBits W)) = ws
  | [], fuel, _, _ => by cases fuel <;> simp [packBitsAux]
  | _ :: _, 0, hl, _ => by simp at hl
  | v :: ws, fuel + 1, hl, hv => by
      have hlen := wordBits_length W v
      obtain ⟨b, bs, hbs⟩ : ∃ b bs, wordBits W v ++ ws.flatMap (wordBits W) = b :: bs := by
        cases h : wordBits W v with
        | nil => rw [h] at hlen; simp at hlen; omega
        | cons b bs => exact ⟨b, bs ++ _, rfl⟩
      rw [List.flatMap_cons, hbs]
      change bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W) = _
      rw [← hbs, take_append_of_eq_length hlen, drop_append_of_eq_length hlen,
        bitsToNat_wordBits (hv v List.mem_cons_self),
        packBitsAux_flatMap hW ws fuel (by simp at hl; omega)
          (fun x hx => hv x (List.mem_cons_of_mem _ hx))]

/-- `packBits` inverts `flatMap wordBits` on words `< 2^W`. -/
theorem packBits_flatMap {W : Nat} (hW : 0 < W) (ws : List Nat) (hv : ∀ x ∈ ws, x < 2 ^ W) :
    packBits W (ws.flatMap (wordBits W)) = ws := by
  unfold packBits
  apply packBitsAux_flatMap hW ws _ _ hv
  rw [flatMap_wordBits_length]
  unfold wordsFor
  rw [ite_eq_right (by omega)]
  apply (Nat.le_div_iff_mul_le hW).mpr
  omega

/-! ## 2. Lawfulness -/

theorem one_lt_two_pow {W : Nat} (hW : 0 < W) : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)

theorem decodeN_loose {α : Type} (dec : List Bool → Option (α × List Bool))
    (R : α → List Nat → Prop) (P : α → Prop) (W : Nat)
    (hdec : ∀ x ws rest, P x → R x ws → dec (ws.flatMap (wordBits W) ++ rest) = some (x, rest)) :
    ∀ (l : List α) (cs : List (List Nat)) (rest : List Bool), (∀ x ∈ l, P x) →
      List.Forall₂ R l cs →
      decodeN dec l.length (cs.flatten.flatMap (wordBits W) ++ rest) = some (l, rest)
  | [], [], rest, _, _ => by simp [decodeN]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, c :: cs, rest, hP, h => by
      rcases List.forall₂_cons.mp h with ⟨hx, hxs⟩
      have h1 := hdec x c (cs.flatten.flatMap (wordBits W) ++ rest) (hP x List.mem_cons_self) hx
      have ih := decodeN_loose dec R P W hdec xs cs rest
        (fun y hy => hP y (List.mem_cons_of_mem _ hy)) hxs
      simp only [List.length_cons, decodeN, List.flatten_cons, List.flatMap_append,
        List.append_assoc, h1, Option.bind_eq_bind, Option.bind_some, ih]

/-- **Decoding a loose word image** recovers the value (for `NoTbl` types whose length words
fit). -/
theorem wordDec_loose {W : Nat} [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (hW : 0 < W) : ∀ (t : Ty S), t.NoTbl → ∀ (v : t.denote) (ws : List Nat) (rest : List Bool),
      t.WFits W v → t.LooseWordEnc W v ws →
      t.wordDec W (ws.flatMap (wordBits W) ++ rest) = some (v, rest)
  | .base b, _, v, ws, rest, hfit, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      simp only [ReductionDsl.Ty.WFits] at hfit
      obtain ⟨pw, rfl, hpl, htake⟩ := hloose
      have hlen : (pw.flatMap (wordBits W)).length =
          wordsFor W ((SigCodec.codec b).encode v).length * W := by
        rw [flatMap_wordBits_length, hpl]
      have hdec := hS b v []
      rw [List.append_nil] at hdec
      simp [ReductionDsl.Ty.wordDec, List.append_assoc, readWord_append hfit,
        readWordsBits_append hlen, htake, hdec]
  | .unit, _, v, ws, rest, _, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      subst hloose
      cases v
      simp [ReductionDsl.Ty.wordDec]
  | .bool, _, v, ws, rest, _, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      subst hloose
      cases v
      · simp [ReductionDsl.Ty.wordDec, readWord_append (show 0 < 2 ^ W by positivity)]
      · simp [ReductionDsl.Ty.wordDec, readWord_append (one_lt_two_pow hW)]
  | .nat, _, n, ws, rest, hfit, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      rcases hloose with rfl | ⟨hn, rfl⟩
      · simp only [ReductionDsl.Ty.WFits] at hfit
        obtain ⟨k, _, he⟩ := packBits_spec hW (natToBits n)
        have hlen : ((packBits W (natToBits n)).flatMap (wordBits W)).length =
            (packBits W (natToBits n)).length * W := flatMap_wordBits_length _ _
        simp only [ReductionDsl.Ty.wordDec, List.flatMap_cons, List.append_assoc,
          readWord_append hfit, readWordsBits_append hlen, Option.bind_eq_bind, Option.bind_some]
        rw [he, bitsToNat_append_replicate, bitsToNat_natToBits]
      · have hl1 : (wordBits W n).length = 1 * W := by rw [wordBits_length, Nat.one_mul]
        simp only [ReductionDsl.Ty.wordDec, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.append_assoc, readWord_append (one_lt_two_pow hW), readWordsBits_append hl1,
          Option.bind_eq_bind, Option.bind_some, bitsToNat_wordBits hn]
  | .opt t, _, Option.none, ws, rest, _, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      subst hloose
      simp [ReductionDsl.Ty.wordDec, readWord_append (show 0 < 2 ^ W by positivity)]
  | .opt t, h, Option.some a, ws, rest, hfit, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      obtain ⟨ws', rfl, hl⟩ := hloose
      have ih := wordDec_loose hS hW t h a ws' rest hfit hl
      simp [ReductionDsl.Ty.wordDec, readWord_append (one_lt_two_pow hW), ih]
  | .prod t u, h, v, ws, rest, hfit, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := hloose
      have ih₂ := wordDec_loose hS hW u h.2 v.2 w₂ rest hfit.2 h₂
      have ih₁ := wordDec_loose hS hW t h.1 v.1 w₁ (w₂.flatMap (wordBits W) ++ rest) hfit.1 h₁
      simp [ReductionDsl.Ty.wordDec, List.flatMap_append, ih₁, ih₂]
  | .sum t u, h, Sum.inl a, ws, rest, hfit, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      obtain ⟨ws', rfl, hl⟩ := hloose
      have ih := wordDec_loose hS hW t h.1 a ws' rest hfit hl
      simp [ReductionDsl.Ty.wordDec, readWord_append (show 0 < 2 ^ W by positivity), ih]
  | .sum t u, h, Sum.inr b, ws, rest, hfit, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      obtain ⟨ws', rfl, hl⟩ := hloose
      have ih := wordDec_loose hS hW u h.2 b ws' rest hfit hl
      simp [ReductionDsl.Ty.wordDec, readWord_append (one_lt_two_pow hW), ih]
  | .list t, h, l, ws, rest, hfit, hloose => by
      simp only [ReductionDsl.Ty.LooseWordEnc] at hloose
      obtain ⟨cs, rfl, hcs⟩ := hloose
      have hdec := decodeN_loose (t.wordDec W) (t.LooseWordEnc W) (t.WFits W) W
        (fun x ws rest hx hl => wordDec_loose hS hW t h x ws rest hx hl) l cs rest hfit.2 hcs
      simp [ReductionDsl.Ty.wordDec, readWord_append hfit.1, hdec]
  | .tbl _, h, _, _, _, _, _ => h.elim

theorem forall₂_map_self {α β : Type} (R : α → β → Prop) (f : α → β) :
    ∀ l : List α, (∀ x ∈ l, R x (f x)) → List.Forall₂ R l (l.map f)
  | [], _ => List.Forall₂.nil
  | x :: xs, h => List.Forall₂.cons (h x List.mem_cons_self)
      (forall₂_map_self R f xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- The canonical word encoding is a loose word image. -/
theorem looseWordEnc_wordEnc {W : Nat} [SigCodec S] (hW : 0 < W) :
    ∀ (t : Ty S), t.NoTbl → ∀ v : t.denote, t.LooseWordEnc W v (t.wordEnc W v)
  | .base b, _, v => by
      obtain ⟨k, _, he⟩ := packBits_spec hW ((SigCodec.codec b).encode v)
      exact ⟨_, rfl, packBits_length hW _, by rw [he]; exact take_append_of_eq_length rfl⟩
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .nat, _, _ => Or.inl rfl
  | .opt _, _, Option.none => rfl
  | .opt t, h, Option.some a => ⟨_, rfl, looseWordEnc_wordEnc hW t h a⟩
  | .prod t u, h, v =>
      ⟨_, _, rfl, looseWordEnc_wordEnc hW t h.1 v.1, looseWordEnc_wordEnc hW u h.2 v.2⟩
  | .sum t _, h, Sum.inl a => ⟨_, rfl, looseWordEnc_wordEnc hW t h.1 a⟩
  | .sum _ u, h, Sum.inr b => ⟨_, rfl, looseWordEnc_wordEnc hW u h.2 b⟩
  | .list t, h, l => ⟨l.map (t.wordEnc W), rfl,
      forall₂_map_self _ _ l (fun x _ => looseWordEnc_wordEnc hW t h x)⟩
  | .tbl _, h, _ => h.elim

theorem wordDec_wordEnc {W : Nat} [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (hW : 0 < W) (t : Ty S) (h : t.NoTbl) (v : t.denote) (rest : List Bool)
    (hfit : t.WFits W v) :
    t.wordDec W ((t.wordEnc W v).flatMap (wordBits W) ++ rest) = some (v, rest) :=
  wordDec_loose hS hW t h v _ rest hfit (looseWordEnc_wordEnc hW t h v)

theorem max_one_pos (w : Nat) : 0 < max w 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right w 1)

/-- **The word codec round-trips** on `WFits` values of `NoTbl` types. -/
theorem wordCodec_decode_encode (w : Nat) [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (t : Ty S) (h : t.NoTbl) (v : t.denote) (rest : List Bool) (hfit : t.WFits (max w 1) v) :
    @BitCodec.decode _ (t.wordCodec w) (@BitCodec.encode _ (t.wordCodec w) v ++ rest) =
      some (v, rest) :=
  wordDec_wordEnc hS (max_one_pos w) t h v rest hfit

/-- Tagged queries: decoding a loose image. -/
theorem wordSigma_decode_loose (w : Nat) [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    {Tag : Type} (dom : Tag → Ty S) (tagEnc : Tag → Nat) (tagDec : Nat → Option Tag) (g : Tag)
    (x : (dom g).denote) (ws : List Nat) (rest : List Bool)
    (htag : tagDec (tagEnc g) = some g) (hlt : tagEnc g < 2 ^ max w 1) (hno : (dom g).NoTbl)
    (hfit : (dom g).WFits (max w 1) x) (hl : (dom g).LooseWordEnc (max w 1) x ws) :
    @BitCodec.decode _ (wordSigmaCodec w dom tagEnc tagDec)
        (wordBits (max w 1) (tagEnc g) ++ ws.flatMap (wordBits (max w 1)) ++ rest) =
      some (⟨g, x⟩, rest) := by
  have hd := wordDec_loose hS (max_one_pos w) (dom g) hno x ws rest hfit hl
  delta wordSigmaCodec
  dsimp only
  rw [List.append_assoc, readWord_append hlt]
  simp [htag, hd]

theorem wordSigma_decode_encode (w : Nat) [SigCodec S]
    (hS : DslBitCodecProofs.SigCodec.Lawful S) {Tag : Type} (dom : Tag → Ty S)
    (tagEnc : Tag → Nat) (tagDec : Nat → Option Tag) (q : Σ g : Tag, (dom g).denote)
    (rest : List Bool) (htag : tagDec (tagEnc q.1) = some q.1) (hlt : tagEnc q.1 < 2 ^ max w 1)
    (hno : (dom q.1).NoTbl) (hfit : (dom q.1).WFits (max w 1) q.2) :
    @BitCodec.decode _ (wordSigmaCodec w dom tagEnc tagDec)
        (@BitCodec.encode _ (wordSigmaCodec w dom tagEnc tagDec) q ++ rest) = some (q, rest) := by
  obtain ⟨g, x⟩ := q
  exact wordSigma_decode_loose w hS dom tagEnc tagDec g x _ rest htag hlt hno hfit
    (looseWordEnc_wordEnc (max_one_pos w) (dom g) hno x)

/-- Query/answer pairs round-trip. -/
theorem wordAns_decode_encode (w : Nat) [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    {Tag : Type} (dom cod : Tag → Ty S) (tagEnc : Tag → Nat) (tagDec : Nat → Option Tag)
    (qa : Σ q : (Σ g : Tag, (dom g).denote), (cod q.1).denote) (rest : List Bool)
    (htag : tagDec (tagEnc qa.1.1) = some qa.1.1) (hlt : tagEnc qa.1.1 < 2 ^ max w 1)
    (hnoD : (dom qa.1.1).NoTbl) (hnoC : (cod qa.1.1).NoTbl)
    (hfitD : (dom qa.1.1).WFits (max w 1) qa.1.2) (hfitC : (cod qa.1.1).WFits (max w 1) qa.2) :
    @BitCodec.decode _ (wordAnsCodec w dom cod tagEnc tagDec)
        (@BitCodec.encode _ (wordAnsCodec w dom cod tagEnc tagDec) qa ++ rest) =
      some (qa, rest) := by
  obtain ⟨⟨g, x⟩, a⟩ := qa
  have hq := wordSigma_decode_encode w hS dom tagEnc tagDec ⟨g, x⟩
    (@BitCodec.encode _ ((cod g).wordCodec w) a ++ rest) htag hlt hnoD hfitD
  have ha := wordCodec_decode_encode w hS (cod g) hnoC a rest hfitC
  have ha' : (cod g).wordDec (max w 1) (@BitCodec.encode _ ((cod g).wordCodec w) a ++ rest) =
      some (a, rest) := ha
  delta wordAnsCodec
  dsimp only
  rw [List.append_assoc, hq]
  simp [ha']

/-! ## 3. Words of the codec fit; `packBits` of the codec is `wordEnc` -/

theorem wordEnc_lt {W : Nat} [SigCodec S] (hW : 0 < W) :
    ∀ (t : Ty S) (v : t.denote), t.WFits W v → ∀ x ∈ t.wordEnc W v, x < 2 ^ W
  | .base b, v, hfit, x, hx => by
      simp only [ReductionDsl.Ty.wordEnc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hfit
      · exact packBits_lt W _ x hx
  | .unit, _, _, x, hx => by simp [ReductionDsl.Ty.wordEnc] at hx
  | .bool, v, _, x, hx => by
      cases v <;> simp [ReductionDsl.Ty.wordEnc] at hx <;> subst hx
      · positivity
      · exact one_lt_two_pow hW
  | .nat, n, hfit, x, hx => by
      simp only [ReductionDsl.Ty.wordEnc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hfit
      · exact packBits_lt W _ x hx
  | .opt _, Option.none, _, x, hx => by
      simp [ReductionDsl.Ty.wordEnc] at hx; subst hx; positivity
  | .opt t, Option.some a, hfit, x, hx => by
      simp only [ReductionDsl.Ty.wordEnc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact one_lt_two_pow hW
      · exact wordEnc_lt hW t a hfit x hx
  | .prod t u, v, hfit, x, hx => by
      simp only [ReductionDsl.Ty.wordEnc, List.mem_append] at hx
      rcases hx with hx | hx
      · exact wordEnc_lt hW t v.1 hfit.1 x hx
      · exact wordEnc_lt hW u v.2 hfit.2 x hx
  | .sum t _, Sum.inl a, hfit, x, hx => by
      simp only [ReductionDsl.Ty.wordEnc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · positivity
      · exact wordEnc_lt hW t a hfit x hx
  | .sum _ u, Sum.inr b, hfit, x, hx => by
      simp only [ReductionDsl.Ty.wordEnc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact one_lt_two_pow hW
      · exact wordEnc_lt hW u b hfit x hx
  | .list t, l, hfit, x, hx => by
      simp only [ReductionDsl.Ty.wordEnc, List.mem_cons, List.mem_flatMap] at hx
      rcases hx with rfl | ⟨y, hy, hx⟩
      · exact hfit.1
      · exact wordEnc_lt hW t y (hfit.2 y hy) x hx
  | .tbl _, _, _, x, hx => by simp [ReductionDsl.Ty.wordEnc] at hx

/-- The RAM's packing of the codec's bits is the word encoding. -/
theorem packBits_encode (w : Nat) [SigCodec S] (t : Ty S) (v : t.denote)
    (hfit : t.WFits (max w 1) v) :
    packBits (max w 1) (@BitCodec.encode _ (t.wordCodec w) v) = t.wordEnc (max w 1) v :=
  packBits_flatMap (max_one_pos w) _ (wordEnc_lt (max_one_pos w) t v hfit)

theorem encode_length (w : Nat) [SigCodec S] (t : Ty S) (v : t.denote) :
    (@BitCodec.encode _ (t.wordCodec w) v).length = (t.wordEnc (max w 1) v).length * max w 1 :=
  flatMap_wordBits_length _ _

/-! ## 4. `WFits` from the compiler's `ValFitsW` -/

theorem natToBits_length_le_of_lt : ∀ (w n : Nat), n < 2 ^ w → (natToBits n).length ≤ w
  | _, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by simp at h
  | w + 1, n + 1, h => by
      have ih := natToBits_length_le_of_lt w ((n + 1) / 2) (by rw [Nat.pow_succ] at h; omega)
      simp only [natToBits, List.length_cons]
      omega

theorem wFits_of_valFitsW {w : Nat} [SigCodec S] (hw : 1 ≤ w) :
    ∀ (t : Ty S) (v : t.denote),
      ValFitsW w (fun b => (SigCodec.codec b).encode) t v → t.WFits w v
  | .base _, _, h => h
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, n, h => by
      change (packBits w (natToBits n)).length < 2 ^ w
      have h1 := natToBits_length_le_of_lt w n h
      have h2 := packBits_length_le (by omega : 0 < w) (natToBits n)
      have h3 : w < 2 ^ w := Nat.lt_two_pow_self
      omega
  | .opt _, Option.none, _ => trivial
  | .opt t, Option.some a, h => wFits_of_valFitsW hw t a h
  | .prod t u, v, h => ⟨wFits_of_valFitsW hw t v.1 h.1, wFits_of_valFitsW hw u v.2 h.2⟩
  | .sum t _, Sum.inl a, h => wFits_of_valFitsW hw t a h
  | .sum _ u, Sum.inr b, h => wFits_of_valFitsW hw u b h
  | .list t, l, h => ⟨h.1, fun x hx => wFits_of_valFitsW hw t x (h.2 x hx)⟩
  | .tbl _, _, _ => trivial

/-! ## 5. Length -/

theorem flatMap_len_le_encodeList {α : Type} [BitCodec α] (f : α → List Nat) (N : Nat)
    (hf : ∀ x, (f x).length ≤ N * ((BitCodec.encode x).length + 1)) :
    ∀ l : List α, l.length + (l.flatMap f).length ≤ (N + 1) * (encodeList l).length
  | [] => by simp [encodeList, MainSecurity.instBitCodecList.encodeList]
  | x :: xs => by
      have ih := flatMap_len_le_encodeList f N hf xs
      have hx := hf x
      change (x :: xs).length + ((x :: xs).flatMap f).length ≤
        (N + 1) * (true :: (BitCodec.encode x ++ encodeList xs)).length
      rw [List.flatMap_cons]
      simp only [List.length_cons, List.length_append]
      nlinarith

/-- **Word count ≤ `tyNodes t * (bits + 1)`**, `bits` the length of the structural bit codec. -/
theorem wordEnc_length_le {W : Nat} [SigCodec S] (hW : 0 < W) :
    ∀ (t : Ty S) (h : t.NoTbl) (v : t.denote),
      (t.wordEnc W v).length ≤
        DslBitCodecProofs.tyNodes t * ((@BitCodec.encode _ (t.bitCodec h) v).length + 1)
  | .base b, _, v => by
      have := packBits_length_le hW ((SigCodec.codec b).encode v)
      change (_ :: packBits W _).length ≤ 1 * (((SigCodec.codec b).encode v).length + 1)
      simp only [List.length_cons]
      omega
  | .unit, _, _ => Nat.zero_le _
  | .bool, _, v => by
      change ([if v then 1 else 0] : List Nat).length ≤ 1 * (([v] : List Bool).length + 1)
      simp
  | .nat, _, n => by
      have := packBits_length_le hW (natToBits n)
      change (_ :: packBits W (natToBits n)).length ≤ 1 * ((BitCodec.encode n).length + 1)
      rw [DslBitCodecProofs.encode_nat_length]
      simp only [List.length_cons]
      omega
  | .opt t, _, Option.none => by
      change ([0] : List Nat).length ≤
        (DslBitCodecProofs.tyNodes t + 1) * (([false] : List Bool).length + 1)
      simp only [List.length_cons, List.length_nil]
      nlinarith
  | .opt t, h, Option.some a => by
      have ih := wordEnc_length_le hW t h a
      change (1 :: t.wordEnc W a).length ≤ (DslBitCodecProofs.tyNodes t + 1) *
        ((true :: @BitCodec.encode _ (t.bitCodec h) a).length + 1)
      simp only [List.length_cons]
      nlinarith
  | .prod t u, h, v => by
      have ih₁ := wordEnc_length_le hW t h.1 v.1
      have ih₂ := wordEnc_length_le hW u h.2 v.2
      change (t.wordEnc W v.1 ++ u.wordEnc W v.2).length ≤
        (DslBitCodecProofs.tyNodes t + DslBitCodecProofs.tyNodes u + 1) *
          ((@BitCodec.encode _ (t.bitCodec h.1) v.1 ++
            @BitCodec.encode _ (u.bitCodec h.2) v.2).length + 1)
      simp only [List.length_append]
      nlinarith
  | .sum t u, h, Sum.inl a => by
      have ih := wordEnc_length_le hW t h.1 a
      change (0 :: t.wordEnc W a).length ≤
        (DslBitCodecProofs.tyNodes t + DslBitCodecProofs.tyNodes u + 1) *
          ((false :: @BitCodec.encode _ (t.bitCodec h.1) a).length + 1)
      simp only [List.length_cons]
      nlinarith
  | .sum t u, h, Sum.inr b => by
      have ih := wordEnc_length_le hW u h.2 b
      change (1 :: u.wordEnc W b).length ≤
        (DslBitCodecProofs.tyNodes t + DslBitCodecProofs.tyNodes u + 1) *
          ((true :: @BitCodec.encode _ (u.bitCodec h.2) b).length + 1)
      simp only [List.length_cons]
      nlinarith
  | .list t, h, l => by
      have hl := @flatMap_len_le_encodeList _ (t.bitCodec h) (t.wordEnc W)
        (DslBitCodecProofs.tyNodes t) (fun x => wordEnc_length_le hW t h x) l
      change (l.length :: l.flatMap (t.wordEnc W)).length ≤
        (DslBitCodecProofs.tyNodes t + 1) * ((@encodeList _ (t.bitCodec h) l).length + 1)
      simp only [List.length_cons]
      nlinarith
  | .tbl _, h, _ => h.elim

/-- **Linear word count** for list-free types: with `Ty.encode_length_le`, a value fitting the
block bound `B` has at most `tyNodes t * (tyNodes t * ((K + 2) * (B + 1)) + 1)` words. -/
theorem wordEnc_length_le_fits {W : Nat} [SigCodec S] (hW : 0 < W) (K B : Nat) (t : Ty S)
    (h : t.NoTbl) (hf : DslBitCodecProofs.tyFlat t)
    (hK : DslBitCodecProofs.tyAllBase (DslBitCodecProofs.SortLenLe K) t) (x : t.denote)
    (hx : t.Fits B x) :
    (t.wordEnc W x).length ≤
      DslBitCodecProofs.tyNodes t * (DslBitCodecProofs.tyNodes t * ((K + 2) * (B + 1)) + 1) :=
  le_trans (wordEnc_length_le hW t h x)
    (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (DslBitCodecProofs.Ty.encode_length_le K B t h hf hK x hx) 1))

/-! ## 6. Macro tables -/

theorem opMacros_run (w : Nat) [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (O : Ops S) (enc : O.Op → Nat) (dec : Nat → Option O.Op) (o : O.Op)
    (hdec : dec (enc o) = some o) (hno : (O.dom o).NoTbl) (x : (O.dom o).denote) (ws : List Nat)
    (rest : List Bool) (hfit : (O.dom o).WFits (max w 1) x)
    (hl : (O.dom o).LooseWordEnc (max w 1) x ws) :
    (opMacros w O enc dec).run (enc o) (ws.flatMap (wordBits (max w 1)) ++ rest) =
      pure (some (@BitCodec.encode _ ((O.cod o).wordCodec w) (O.eval o x))) := by
  have hd := wordDec_loose hS (max_one_pos w) (O.dom o) hno x ws rest hfit hl
  simp only [ReductionDsl.opMacros, MainSecurity.RAMMacros.ofTable, hdec]
  split
  · rename_i h; exact absurd (h.symm.trans hd) (by simp)
  · rename_i x' r h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hd))
    simp

theorem opMacros_cost (w : Nat) [SigCodec S] (O : Ops S) (enc : O.Op → Nat)
    (dec : Nat → Option O.Op) (o : O.Op) (hdec : dec (enc o) = some o) :
    (opMacros w O enc dec).cost (enc o) = O.cost o := by
  simp [ReductionDsl.opMacros, MainSecurity.RAMMacros.ofTable, hdec]

theorem sampMacros_run (w : Nat) [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (X : Samplers S) (enc : X.Samp → Nat) (dec : Nat → Option X.Samp) (s : X.Samp)
    (hdec : dec (enc s) = some s) (hno : (X.sDom s).NoTbl) (x : (X.sDom s).denote)
    (ws : List Nat) (rest : List Bool) (hfit : (X.sDom s).WFits (max w 1) x)
    (hl : (X.sDom s).LooseWordEnc (max w 1) x ws) :
    (sampMacros w X enc dec).run (enc s) (ws.flatMap (wordBits (max w 1)) ++ rest) =
      (fun y => some (@BitCodec.encode _ ((X.sTy s).wordCodec w) y)) <$> X.samp s x := by
  have hd := wordDec_loose hS (max_one_pos w) (X.sDom s) hno x ws rest hfit hl
  simp only [ReductionDsl.sampMacros, MainSecurity.RAMMacros.ofTable, hdec]
  split
  · rename_i h; exact absurd (h.symm.trans hd) (by simp)
  · rename_i x' r h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hd))
    rfl

theorem sampMacros_cost (w : Nat) [SigCodec S] (X : Samplers S) (enc : X.Samp → Nat)
    (dec : Nat → Option X.Samp) (s : X.Samp) (hdec : dec (enc s) = some s) :
    (sampMacros w X enc dec).cost (enc s) = X.sCost s := by
  simp [ReductionDsl.sampMacros, MainSecurity.RAMMacros.ofTable, hdec]

theorem opSampMacros_run_op (w : Nat) [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (O : Ops S) (X : Samplers S) (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (o : O.Op) (hdec : dec (enc (Sum.inl o)) = some (Sum.inl o)) (hno : (O.dom o).NoTbl)
    (x : (O.dom o).denote) (ws : List Nat) (rest : List Bool)
    (hfit : (O.dom o).WFits (max w 1) x) (hl : (O.dom o).LooseWordEnc (max w 1) x ws) :
    (opSampMacros w O X enc dec).run (enc (Sum.inl o)) (ws.flatMap (wordBits (max w 1)) ++ rest) =
      pure (some (@BitCodec.encode _ ((O.cod o).wordCodec w) (O.eval o x))) := by
  have hd := wordDec_loose hS (max_one_pos w) (O.dom o) hno x ws rest hfit hl
  simp only [ReductionDsl.opSampMacros, MainSecurity.RAMMacros.ofTable, hdec]
  split
  · rename_i h; exact absurd (h.symm.trans hd) (by simp)
  · rename_i x' r h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hd))
    simp
    rfl

theorem opSampMacros_run_samp (w : Nat) [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (O : Ops S) (X : Samplers S) (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (s : X.Samp) (hdec : dec (enc (Sum.inr s)) = some (Sum.inr s)) (hno : (X.sDom s).NoTbl)
    (x : (X.sDom s).denote) (ws : List Nat) (rest : List Bool)
    (hfit : (X.sDom s).WFits (max w 1) x) (hl : (X.sDom s).LooseWordEnc (max w 1) x ws) :
    (opSampMacros w O X enc dec).run (enc (Sum.inr s)) (ws.flatMap (wordBits (max w 1)) ++ rest) =
      (fun y => some (@BitCodec.encode _ ((X.sTy s).wordCodec w) y)) <$> X.samp s x := by
  have hd := wordDec_loose hS (max_one_pos w) (X.sDom s) hno x ws rest hfit hl
  simp only [ReductionDsl.opSampMacros, MainSecurity.RAMMacros.ofTable, hdec]
  split
  · rename_i h; exact absurd (h.symm.trans hd) (by simp)
  · rename_i x' r h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hd))
    rfl

theorem opSampMacros_cost (w : Nat) [SigCodec S] (O : Ops S) (X : Samplers S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp)) (i : O.Op ⊕ X.Samp)
    (hdec : dec (enc i) = some i) :
    (opSampMacros w O X enc dec).cost (enc i) = Sum.elim O.cost X.sCost i := by
  simp [ReductionDsl.opSampMacros, MainSecurity.RAMMacros.ofTable, hdec]

end Computational.Proofs.WordRAM.DslWordCodecProofs
