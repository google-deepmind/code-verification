/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import PrefixSessMPrimLinker, CompiledHaltedPrefixForNative, SessLeafMPrimBoundB, SessionPrefixChainInLeafClasses appear in public theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc

/-!
# `PrefixCtx` & `BhG` Codecs, Defaults, and Query-Kind Bit-Mask (`PrefixSessLinker`, SC6)

Untrusted, proofs only (`Computational/Proofs/`). Provides `PrefixCtx` length/take codecs,
`BhG`/`SessG` canonical defaults (`sessNoneDflt`, `bhDfltWF`), `bhQueryKind_mask_iff`, and
`bhAnsBudgetTight_le_sessionGameAnsBound`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker

open _root_.MainSecurity (BitCodec OracleRangeCodec ShortAnsAt instBitCodecAddOracleSigma
  instBitCodecBitVec instBitCodecIdentityKey instBitCodecOption instBitCodecProd
  instBitCodecSingleOracleSigma instBitCodecSum instBitCodecVector natToBits unpackWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse Setup)
open _root_.SignalPqxdh.NativeCodecs (enc instBitCodecKeyIndResponse)
open _root_.CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (BhG PrefixCtx SessG)
open CryptoVerification.E2E.Abstract (sessionGameAnsBound)
open Computational.Proofs.MainSecurity.BitCodecProofs (drop_append_of_eq_length
  take_append_of_eq_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetBit0_le_sessionGameAnsBound bhAnsBudgetTight bhAnsBudgetTight_le_bit0)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessHonestAns)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (unpackWords_getElem unpackWords_length)

private theorem encode_publicKey_length (pk : PublicKey) : (BitCodec.encode pk).length = 256 := by
  rcases pk with ⟨⟨l, hl⟩⟩; change (l.flatMap BitCodec.encode).length = 256
  have hAux : ∀ xs : List (BitVec 8), (xs.flatMap BitCodec.encode).length = 8 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons _ _ ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        change (List.ofFn _).length + _ = _; rw [List.length_ofFn]; omega
  rw [hAux l, hl]

public theorem encode_prefixCtx_length (ctx : PrefixCtx) : (BitCodec.encode ctx).length = 768 := by
  rcases ctx with ⟨idA, idB, s⟩
  change (BitCodec.encode idA.publicKey ++
    (BitCodec.encode idB.publicKey ++ BitCodec.encode s)).length = 768
  simp only [List.length_append, encode_publicKey_length]
  change 256 + (256 + (List.ofFn _).length) = 768; rw [List.length_ofFn]

private abbrev FixedDecode {α : Type} [BitCodec α] (n : ℕ) : Prop :=
  ∀ {bs rem : List Bool} {a : α}, BitCodec.decode bs = some (a, rem) →
    n ≤ bs.length ∧ rem = bs.drop n ∧
      ∀ tail, BitCodec.decode (bs.take n ++ tail) = some (a, tail)

private theorem decodeBitVec_take (w : ℕ) : FixedDecode (α := BitVec w) w := by
  intro bs rem v h
  unfold BitCodec.decode instBitCodecBitVec at h ⊢; dsimp only at h ⊢
  split at h
  · simp at h
  · rename_i hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hv, rfl⟩
    have hle : w ≤ bs.length := Nat.le_of_not_lt hlt
    refine ⟨hle, rfl, fun tail => ?_⟩
    have hlenTake : (bs.take w).length = w := List.length_take_of_le hle
    have hNotLt : ¬ (bs.take w ++ tail).length < w := by
      rw [List.length_append, hlenTake]; omega
    simp only [hNotLt, ↓reduceIte, take_append_of_eq_length hlenTake,
      drop_append_of_eq_length hlenTake, hv]

private theorem decodeVector_bitVec8_take :
    ∀ (m : ℕ) {bs rem : List Bool} {v : List.Vector (BitVec 8) m},
      instBitCodecVector.decodeVector (α := BitVec 8) m bs = some (v, rem) →
      8 * m ≤ bs.length ∧ rem = bs.drop (8 * m) ∧
      ∀ tail : List Bool,
        instBitCodecVector.decodeVector (α := BitVec 8) m (bs.take (8 * m) ++ tail) = some (v, tail)
  | 0, _, _, _, h => by
      simp only [instBitCodecVector.decodeVector, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by omega, by simp, fun _ => by simp [instBitCodecVector.decodeVector]⟩
  | m + 1, bs, _, _, h => by
      simp only [instBitCodecVector.decodeVector] at h
      rcases hx : BitCodec.decode (α := BitVec 8) bs with _ | ⟨x, r1⟩
      · simp [hx] at h
      rw [hx] at h; dsimp only [Bind.bind, Option.bind] at h
      rcases hxs : instBitCodecVector.decodeVector (α := BitVec 8) m r1 with _ | ⟨xs, r2⟩
      · simp [hxs] at h
      rw [hxs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      obtain ⟨hlx, rfl, hTx⟩ := decodeBitVec_take 8 hx
      obtain ⟨hlxs, rfl, hTxs⟩ := decodeVector_bitVec8_take m hxs
      have hMul : 8 * (m + 1) = 8 + 8 * m := by omega
      refine ⟨by simp only [List.length_drop] at hlxs; omega,
        by rw [List.drop_drop, hMul, Nat.add_comm 8], fun tail => ?_⟩
      rw [show bs.take (8 * (m + 1)) ++ tail = bs.take 8 ++ ((bs.drop 8).take (8 * m) ++ tail) by
        rw [hMul, List.take_add, List.append_assoc]]
      simp only [instBitCodecVector.decodeVector, hTx _, Bind.bind, Option.bind, hTxs tail]

private theorem decode_publicKey_take : FixedDecode (α := PublicKey) 256 := by
  intro bs rem pk h
  change ((instBitCodecVector.decodeVector (α := BitVec 8) 32 bs).map
    fun (a, rest) => (PublicKey.mk a, rest)) = some (pk, rem) at h
  obtain ⟨⟨vec, r1⟩, hv, heq⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  obtain ⟨hle, hdrop, hT⟩ := decodeVector_bitVec8_take 32 hv
  refine ⟨hle, hdrop, fun tail => ?_⟩
  change ((instBitCodecVector.decodeVector (α := BitVec 8) 32 (bs.take (8 * 32) ++ tail)).map _) = _
  rw [hT tail]; rfl

private theorem decode_identityKey_take : FixedDecode (α := IdentityKey) 256 := by
  intro bs rem ik h
  unfold BitCodec.decode instBitCodecIdentityKey MainSecurity.BitCodec.via at h ⊢
  dsimp only at h ⊢
  obtain ⟨⟨pk, r1⟩, hpk, heq⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  obtain ⟨hle, hdrop, hT⟩ := decode_publicKey_take hpk
  exact ⟨hle, hdrop, fun tail => by rw [hT tail]; rfl⟩

private theorem decode_prod_take {α β : Type} [BitCodec α] [BitCodec β] {n m : ℕ}
    (hα : FixedDecode (α := α) n) (hβ : FixedDecode (α := β) m) :
    FixedDecode (α := α × β) (n + m) := by
  intro bs rem p h
  unfold BitCodec.decode instBitCodecProd at h ⊢; dsimp only at h ⊢
  rcases h1 : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩
  · simp [h1] at h
  rw [h1] at h; dsimp only [Bind.bind, Option.bind] at h
  rcases h2 : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩
  · simp [h2] at h
  rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  obtain ⟨hl1, rfl, hT1⟩ := hα h1; obtain ⟨hl2, rfl, hT2⟩ := hβ h2
  refine ⟨by simp only [List.length_drop] at hl2; omega, by rw [List.drop_drop], fun tail => ?_⟩
  rw [List.take_add, List.append_assoc, hT1]
  change (BitCodec.decode (α := β) (List.take m (List.drop n bs) ++ tail)).bind _ = _
  rw [hT2 tail]; rfl

public theorem decode_prefixCtx_take_768 {bs rem : List Bool} {ctx : PrefixCtx}
    (h : BitCodec.decode (α := PrefixCtx) bs = some (ctx, rem)) :
    768 ≤ bs.length ∧ BitCodec.decode (α := PrefixCtx) (bs.take 768) = some (ctx, []) := by
  obtain ⟨hlen, _, hT⟩ := decode_prod_take decode_identityKey_take
    (decode_prod_take decode_identityKey_take (decodeBitVec_take 256)) h
  exact ⟨hlen, by simpa using hT []⟩

private theorem encode_bhSigma_eq (S : Setup) (ℓ : ℕ)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    BitCodec.encode (⟨gq, a⟩ : Σ q : (BhG S ℓ).Domain, (BhG S ℓ).Range q) =
      BitCodec.encode gq ++ BitCodec.encode (α := (BhG S ℓ).Range gq) a := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  rcases gq with (_ | _) | ⟨i, (((_ | _) | _) | _) | _⟩
  · rfl
  · rfl
  all_goals (simp only [BitCodec.encode, List.cons_append, List.append_assoc]; try rfl)

private theorem shortAnsAt_bh_iff (S : Setup) (ℓ : ℕ) (B : (BhG S ℓ).Domain → ℕ)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    ShortAnsAt (BhG S ℓ) B gq a ↔
      (BitCodec.encode (α := (BhG S ℓ).Range gq) a).length ≤ B gq := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  unfold ShortAnsAt; rw [encode_bhSigma_eq S ℓ gq a, List.length_append]; omega

private theorem encode_option_pos {β : Type} [BitCodec β] (o : Option β) :
    1 ≤ (BitCodec.encode o).length := by
  cases o <;> simp only [BitCodec.encode, List.length_cons] <;> omega

public theorem encode_bhRange_pos (S : Setup) (ℓ : ℕ)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    1 ≤ (BitCodec.encode (α := (BhG S ℓ).Range gq) a).length := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
  · change 1 ≤ (instBitCodecKeyIndResponse.encode a).length
    have hNatPos : ∀ n : ℕ, 1 ≤ (enc n).length := fun n => by
      change 1 ≤ ((natToBits n).flatMap (fun b => [true, b]) ++ [false, false]).length
      rw [List.length_append]; simp
    have hApp : ∀ (n : ℕ) (xs : List Bool), 1 ≤ (enc n ++ xs).length := fun n xs => by
      rw [List.length_append]; have := hNatPos n; omega
    cases a <;>
    · unfold instBitCodecKeyIndResponse; dsimp only
      try simp only [List.append_assoc]
      first | exact hNatPos _ | exact hApp _ _
  all_goals exact encode_option_pos a

/-- Canonical `none` default on `SessG ℓ` satisfying `SessHonestAns ℓ`. -/
@[expose] public def sessNoneDflt (ℓ : ℕ) : (smq : (SessG ℓ).Domain) → (SessG ℓ).Range smq
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

public theorem sessNoneDflt_honest (ℓ : ℕ) (smq : (SessG ℓ).Domain) :
    SessHonestAns ℓ smq (sessNoneDflt ℓ smq) := by
  rcases smq with (((_ | _) | _) | _) | _ <;> refine ⟨?_, ?_⟩
  any_goals
    unfold ShortAnsAt sessNoneDflt
    dsimp only [ModelSessLeafLink.sessHonestAnsBudget, BitCodec.encode, instBitCodecAddOracleSigma,
      instBitCodecSingleOracleSigma, instBitCodecProd, instBitCodecSum, instBitCodecOption]
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · trivial
  · trivial
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ h; cases h

/-- Canonical short, word-well-formed default response on `BhG S ℓ`. -/
@[expose] public def bhDfltWF (S : Setup) (ℓ : ℕ) : (gq : (BhG S ℓ).Domain) → (BhG S ℓ).Range gq
  | .inl (.inl _) => KeyIndResponse.noneResp
  | .inl (.inr _) => none
  | .inr ⟨_, smq⟩ => sessNoneDflt ℓ smq

public theorem bhDfltWF_short_and_wf (w : ℕ) (S : Setup) (ℓ : ℕ) (gq : (BhG S ℓ).Domain) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq (bhDfltWF S ℓ gq) ∧
      BhAnsWordWFSat w S ℓ gq (bhDfltWF S ℓ gq) := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  rw [shortAnsAt_bh_iff]
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact ⟨by change (enc (0 : Nat)).length ≤ 2 ^ 17; simp [enc, BitCodec.encode, natToBits], trivial⟩
  · exact ⟨by change 1 ≤ 2 ^ 17; decide, fun _ h => by cases h⟩
  · exact ⟨by change 1 ≤ 18 * ℓ + 2 ^ 26; omega, trivial⟩
  · exact ⟨by change 1 ≤ 18 * ℓ + 2 ^ 26; omega, trivial⟩
  · exact ⟨by change 1 ≤ 8 * ℓ + 1024; omega, fun _ _ _ h => by cases h⟩
  · exact ⟨by change 1 ≤ 8 * ℓ + 1024; omega, fun _ _ _ h => by cases h⟩
  · exact ⟨by change 1 ≤ 18 * ℓ + 2 ^ 26; omega, fun _ h => by cases h⟩

private theorem and_eq_iff_testBit_lt {w0 M V K : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K) :
    w0 &&& M = V ↔ ∀ i : Fin K, (w0.testBit i.val && M.testBit i.val) = V.testBit i.val := by
  refine ⟨by rintro rfl i; exact (Nat.testBit_and w0 M i.val).symm,
    fun h => Nat.eq_of_testBit_eq fun j => ?_⟩
  by_cases hj : j < K
  · rw [Nat.testBit_and]; exact h ⟨j, hj⟩
  · have hpow : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hV hpow), Bool.and_false]

private theorem testBit_mem_of_unpackWords_eq {w : ℕ} {mem : ℕ → ℕ} {addr len i : ℕ}
    {bs : List Bool} (hbs : unpackWords w mem addr len = bs) (hiw : i < w) (hil : i < bs.length) :
    (mem addr).testBit i = bs[i] := by
  have hw0 : 0 < w := by omega
  have hlen : (unpackWords w mem addr len).length = len := unpackWords_length hw0 mem addr len
  have hil' : i < len := by rw [← hlen, hbs]; exact hil
  have hget : (unpackWords w mem addr len)[i]'(by rw [hlen]; exact hil') = bs[i] := by simp [hbs]
  rw [unpackWords_getElem hw0 mem addr len i hil', Nat.div_eq_of_lt hiw,
    Nat.add_zero, Nat.mod_eq_of_lt hiw] at hget
  exact hget

private theorem mask_iff_of_prefix_ne {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) {gq : (BhG S ℓ).Domain} (hbs : unpackWords w mem addr len = BitCodec.encode gq)
    (hne : bhQueryKind gq ≠ 1) {p rest : List Bool} (hEq : BitCodec.encode gq = p ++ rest)
    (idx : ℕ) (hidx : idx < 12) (hp : idx < p.length)
    (hdiff : (p[idx] && (4095 : ℕ).testBit idx) ≠ (860 : ℕ).testBit idx) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 := by
  refine ⟨fun h => False.elim ?_, fun h => absurd h hne⟩
  have ht := (and_eq_iff_testBit_lt (K := 12) (by decide) (by decide)).1 h ⟨idx, hidx⟩
  have hb : (mem addr).testBit idx = p[idx] := by
    have h1 := testBit_mem_of_unpackWords_eq (hbs.trans hEq) (i := idx) (by omega)
      (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hp] at h1
  rw [hb] at ht; exact hdiff ht

private theorem mask_iff_ki_tag_ne {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) {kq : KeyIndQuery S}
    (hbs : unpackWords w mem addr len = BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain))
    (hne : bhQueryKind (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain) ≠ 1)
    (tag : ℕ) (rest : List Bool) (hEq : BitCodec.encode kq = enc tag ++ rest)
    (idx : ℕ) (hidx : idx < 12) (hp : idx < (false :: false :: enc tag).length)
    (hdiff : ((false :: false :: enc tag)[idx] && (4095 : ℕ).testBit idx) ≠ (860 : ℕ).testBit idx) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain) = 1 :=
  mask_iff_of_prefix_ne hw hbs hne (p := false :: false :: enc tag) (rest := rest)
    (by change false :: false :: BitCodec.encode kq = _; rw [hEq]; rfl) idx hidx hp hdiff

/-- Exact `w ≥ 12` bit-mask classification of `bhQueryKind gq = 1` (`.inl (.inl (.roQuery _))`)
on any canonical `BhG S ℓ` query `BitCodec.encode gq` unpacked from `(addr, len)`. -/
public theorem bhQueryKind_mask_iff {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) (gq : (BhG S ℓ).Domain)
    (hbs : unpackWords w mem addr len = BitCodec.encode gq) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 := by
  have kiTag {kq : KeyIndQuery S} (tag idx : ℕ) {rest : List Bool}
      (hEq : BitCodec.encode kq = enc tag ++ rest)
      (h : unpackWords w mem addr len = BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain))
      (hne : bhQueryKind (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain) ≠ 1 := by simp [bhQueryKind])
      (h12 : idx < 12 := by decide)
      (hp : idx < (false :: false :: enc tag).length := by simp [enc, BitCodec.encode, natToBits])
      (hd : ((false :: false :: enc tag)[idx]'hp && (4095 : ℕ).testBit idx) ≠ (860 : ℕ).testBit idx := by
        simp [enc, BitCodec.encode, natToBits]; decide) :
      mem addr &&& 4095 = 860 ↔ bhQueryKind (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain) = 1 :=
    mask_iff_ki_tag_ne hw h hne tag rest hEq idx h12 hp hd
  rcases gq with (kq | ctl) | smq
  · cases kq with
    | initPrin _ => exact kiTag 0 2 rfl hbs
    | corruptIK _ => exact kiTag 1 4 rfl hbs
    | genSPK _ _ => exact kiTag 2 6 (by change (enc 2 ++ _) ++ _ = _; simp only [List.append_assoc]; rfl) hbs
    | genOPK _ _ _ => exact kiTag 3 6 (by change ((enc 3 ++ _) ++ _) ++ _ = _; simp only [List.append_assoc]; rfl) hbs
    | initiateOPK _ _ _ => exact kiTag 4 8 (by change ((enc 4 ++ _) ++ _) ++ _ = _; simp only [List.append_assoc]; rfl) hbs
    | initiateNoOPK _ _ _ => exact kiTag 5 8 (by change ((enc 5 ++ _) ++ _) ++ _ = _; simp only [List.append_assoc]; rfl) hbs
    | acceptOPK _ _ _ _ => exact kiTag 6 8 (by change (((enc 6 ++ _) ++ _) ++ _) ++ _ = _; simp only [List.append_assoc]; rfl) hbs
    | acceptNoOPK _ _ _ _ => exact kiTag 7 8 (by change (((enc 7 ++ _) ++ _) ++ _) ++ _ = _; simp only [List.append_assoc]; rfl) hbs
    | testSession _ => exact kiTag 8 3 rfl hbs
    | roQuery s =>
        refine ⟨fun _ => rfl, fun _ =>
          (and_eq_iff_testBit_lt (K := 12) (by decide) (by decide)).2 fun ⟨idx, hidx⟩ => ?_⟩
        let p9 : List Bool :=
          [false, false, true, true, true, false, true, false, true, true, false, false]
        have hEq : BitCodec.encode (Sum.inl (Sum.inl (KeyIndQuery.roQuery s)) : (BhG S ℓ).Domain) = p9 ++ enc s := by
          change false :: false :: (enc (9 : Nat) ++ enc s) = _
          simp [p9, enc, BitCodec.encode, natToBits]
        have hb : (mem addr).testBit idx = p9[idx] := by
          have h1 := testBit_mem_of_unpackWords_eq (hbs.trans hEq) (i := idx) (by omega)
            (by rw [List.length_append]; change idx < 12 + _; omega)
          rwa [List.getElem_append_left hidx] at h1
        rw [hb]; clear hb hEq hbs; revert idx hidx; decide
    | revealDhSecrets => exact kiTag 10 3 (by change enc (10 : Nat) = _; rw [List.append_nil]) hbs
    | revealSessionKey _ => exact kiTag 11 5 rfl hbs
    | registerKey _ => exact kiTag 12 3 rfl hbs
    | revealSpkSk _ _ => exact kiTag 13 7 (by change (enc 13 ++ _) ++ _ = _; simp only [List.append_assoc]; rfl) hbs
  · exact mask_iff_of_prefix_ne hw hbs (by simp [bhQueryKind]) (p := [false, true])
      (rest := BitCodec.encode ctl) rfl 1 (by decide) (by decide) (by decide)
  · exact mask_iff_of_prefix_ne hw hbs (by simp [bhQueryKind]) (p := [true])
      (rest := BitCodec.encode smq) rfl 0 (by decide) (by decide) (by decide)

public theorem bhAnsBudgetTight_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ)
    (gq : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ gq ≤ sessionGameAnsBound ℓ qep n :=
  (bhAnsBudgetTight_le_bit0 S ℓ gq).trans (bhAnsBudgetBit0_le_sessionGameAnsBound S ℓ qep n gq)

end Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
