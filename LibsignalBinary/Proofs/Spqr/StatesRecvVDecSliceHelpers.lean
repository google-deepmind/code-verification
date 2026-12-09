/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase -- proof-setup: allow-public-import

set_option autoImplicit false

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open AtomSep (SepProp Entails ptsTo ptsToU64 subPState)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (PolyEncoderOwn AuthenticatorOwn SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable relocatable_polyEncoderOwn
  relocatable_authenticatorOwn relocatable_spqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (epilogueStateBytes slice_append_contig
  slice_take_all ptsTo_join_u64 ptsTo_join_u128)

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers

public section

/-! ## 1. Rust `Ord::cmp` 64-bit unsigned comparison helpers (`csinc32 LS` + `csinv32 CS` + `&&& 0xff`) -/

/-- Evaluate the Rust `Ord::cmp(a, b)` byte `(csinv32 CS (csinc32 LS 0 0 f) 0 f) &&& 0xff`. -/
theorem rustOrd64_eval (a b : BitVec 64) :
    ((if Arm64.ConditionHolds .CS (subPState a b) then
        if Arm64.ConditionHolds .LS (subPState a b) then 0#32 else 0#32 + 1#32
      else ~~~0#32) &&& 0xff#32) =
    (if a.toNat < b.toNat then 0xff#32 else if a = b then 0#32 else 1#32) := by
  by_cases hlt : a.toNat < b.toNat
  · have h1 : ¬(b.toNat ≤ a.toNat) := by omega
    simp [BitVec.le_def, hlt, h1]
  · have h1 : b.toNat ≤ a.toNat := by omega
    by_cases heq : a = b
    · subst heq; simp
    · have h2 : ¬(a.toNat ≤ b.toNat) := by
        intro hle; exact heq (BitVec.eq_of_toNat_eq (by omega))
      simp [BitVec.le_def, hlt, h1, heq, h2]

/-! ## 2. Fast right-associated byte-slice reassembly -/

theorem take_append_left {α : Type*} (a b : List α) {n m k : Nat}
    (ha : a.length = n) (h : n + m = k) : (a ++ b).take k = a ++ b.take m := by
  rw [List.take_append, ha, List.take_of_length_le (by omega), show k - n = m by omega]

theorem slice_cons_right (bs : List (BitVec 8)) {o1 n1 o2 n2 : Nat} {tl : List (BitVec 8)}
    (heq : o1 + n1 = o2) (hle : o1 + n1 + n2 ≤ bs.length) :
    (bs.drop o1).take n1 ++ ((bs.drop o2).take n2 ++ tl) = (bs.drop o1).take (n1 + n2) ++ tl := by
  rw [← List.append_assoc, slice_append_contig bs heq (by omega)]

theorem leBytes64_take_drop (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (List.take 8 (List.drop off bs)) 0) = (bs.drop off).take 8 := by
  have hl : (List.take 8 (List.drop off bs)).length = 8 := by simp; omega
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_take_drop (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (List.take 16 (List.drop off bs)) 0) = (bs.drop off).take 16 := by
  have hl : (List.take 16 (List.drop off bs)).length = 16 := by simp; omega
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

/-- Join/split the lower `16` word/qword cells at `base + 0 .. base + 192` (`192` B) of a `448`-byte slice. -/
theorem ptsTo_of_cells448_lo (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 448) :
    (ptsToU64 base .full (word64OfBytesLE (List.take 8 bs) 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE (List.take 8 (List.drop 48 bs)) 0) ∗
      ptsTo (base + 56#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 56 bs)) 0)) ∗
      ptsToU64 (base + 72#64) .full (word64OfBytesLE (List.take 8 (List.drop 72 bs)) 0) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 80 bs)) 0)) ∗
      ptsToU64 (base + 96#64) .full (word64OfBytesLE (List.take 8 (List.drop 96 bs)) 0) ∗
      ptsTo (base + 104#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 104 bs)) 0)) ∗
      ptsToU64 (base + 120#64) .full (word64OfBytesLE (List.take 8 (List.drop 120 bs)) 0) ∗
      ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 128 bs)) 0)) ∗
      ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 144 bs)) 0)) ∗
      ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 160 bs)) 0)) ∗
      ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 176 bs)) 0))) =
      ptsTo base .full (List.take 192 bs) := by
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  rw [h0bs]
  rw [ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  have h0join : ∀ (w : BitVec 64) (tl : List (BitVec 8)),
      tl.length = 184 →
      (ptsToU64 base .full w ∗ ptsTo (base + 8#64) .full tl) =
      ptsTo base .full (leBytes64 w ++ tl) := fun w tl htl => by
    have h := ptsTo_join_u64 base (o1 := 0#64) (o2 := 8#64) (bs := tl) w (by decide) (by omega)
    simpa only [BitVec.add_zero] using h
  rw [h0join _ _ (by simp)]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]
  rfl

/-- Join/split the upper `16` qword cells at `base + 192 .. base + 448` (`256` B) of a `448`-byte slice. -/
theorem ptsTo_of_cells448_hi (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 448) :
    (ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 192 bs)) 0)) ∗
      ptsTo (base + 208#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 208 bs)) 0)) ∗
      ptsTo (base + 224#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 224 bs)) 0)) ∗
      ptsTo (base + 240#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 240 bs)) 0)) ∗
      ptsTo (base + 256#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 256 bs)) 0)) ∗
      ptsTo (base + 272#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 272 bs)) 0)) ∗
      ptsTo (base + 288#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 288 bs)) 0)) ∗
      ptsTo (base + 304#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 304 bs)) 0)) ∗
      ptsTo (base + 320#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 320 bs)) 0)) ∗
      ptsTo (base + 336#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 336 bs)) 0)) ∗
      ptsTo (base + 352#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 352 bs)) 0)) ∗
      ptsTo (base + 368#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 368 bs)) 0)) ∗
      ptsTo (base + 384#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 384 bs)) 0)) ∗
      ptsTo (base + 400#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 400 bs)) 0)) ∗
      ptsTo (base + 416#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 416 bs)) 0)) ∗
      ptsTo (base + 432#64) .full (leBytes128 (word128OfBytesLE (List.drop 432 bs) 0))) =
      ptsTo (base + 192#64) .full (List.drop 192 bs) := by
  have h432 : List.drop 432 bs = List.take 16 (List.drop 432 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  rw [h432]
  rw [ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes128_take_drop bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]
  congr 1
  exact List.take_of_length_le (by simp [hbs])

/-- Rejoin `List.take 192 bs` and `List.drop 192 bs` into `ptsTo base .full bs` (`448` B). -/
theorem ptsTo_join_448_split (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 448) :
    (ptsTo base .full (List.take 192 bs) ∗ ptsTo (base + 192#64) .full (List.drop 192 bs)) =
      ptsTo base .full bs := by
  have h := AtomSep.ptsTo_append (addr := base) (dq := .full)
    (bs1 := List.take 192 bs) (bs2 := List.drop 192 bs) (by simp [hbs])
  have hlen : (List.take 192 bs).length = 192 := by simp [hbs]
  simpa only [hlen, List.take_append_drop] using h.symm

/-- Join the 32 word/qword cells at `base + 0 .. base + 448` back into `ptsTo base .full bs`
for any `448`-byte slice `bs`. -/
theorem ptsTo_of_cells448 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 448) :
    (ptsToU64 base .full (word64OfBytesLE (List.take 8 bs) 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE (List.take 8 (List.drop 48 bs)) 0) ∗
      ptsTo (base + 56#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 56 bs)) 0)) ∗
      ptsToU64 (base + 72#64) .full (word64OfBytesLE (List.take 8 (List.drop 72 bs)) 0) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 80 bs)) 0)) ∗
      ptsToU64 (base + 96#64) .full (word64OfBytesLE (List.take 8 (List.drop 96 bs)) 0) ∗
      ptsTo (base + 104#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 104 bs)) 0)) ∗
      ptsToU64 (base + 120#64) .full (word64OfBytesLE (List.take 8 (List.drop 120 bs)) 0) ∗
      ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 128 bs)) 0)) ∗
      ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 144 bs)) 0)) ∗
      ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 160 bs)) 0)) ∗
      ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 176 bs)) 0)) ∗
      ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 192 bs)) 0)) ∗
      ptsTo (base + 208#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 208 bs)) 0)) ∗
      ptsTo (base + 224#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 224 bs)) 0)) ∗
      ptsTo (base + 240#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 240 bs)) 0)) ∗
      ptsTo (base + 256#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 256 bs)) 0)) ∗
      ptsTo (base + 272#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 272 bs)) 0)) ∗
      ptsTo (base + 288#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 288 bs)) 0)) ∗
      ptsTo (base + 304#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 304 bs)) 0)) ∗
      ptsTo (base + 320#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 320 bs)) 0)) ∗
      ptsTo (base + 336#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 336 bs)) 0)) ∗
      ptsTo (base + 352#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 352 bs)) 0)) ∗
      ptsTo (base + 368#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 368 bs)) 0)) ∗
      ptsTo (base + 384#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 384 bs)) 0)) ∗
      ptsTo (base + 400#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 400 bs)) 0)) ∗
      ptsTo (base + 416#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 416 bs)) 0)) ∗
      ptsTo (base + 432#64) .full (leBytes128 (word128OfBytesLE (List.drop 432 bs) 0))) =
      ptsTo base .full bs := by
  have h432 : List.drop 432 bs = List.take 16 (List.drop 432 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  rw [h432, h0bs]
  rw [ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  have h0join : ∀ (w : BitVec 64) (tl : List (BitVec 8)),
      tl.length = 440 →
      (ptsToU64 base .full w ∗ ptsTo (base + 8#64) .full tl) =
      ptsTo base .full (leBytes64 w ++ tl) := fun w tl htl => by
    have h := ptsTo_join_u64 base (o1 := 0#64) (o2 := 8#64) (bs := tl) w (by decide) (by omega)
    simpa only [BitVec.add_zero] using h
  rw [h0join _ _ (by simp)]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega), slice_take_all bs hbs]

/-- Join/split the 6 word/qword cells at `base + 0 .. base + 56` (`56` B, `UnchunkedKeysUnsampledOwn`). -/
theorem ptsTo_of_cells56 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 56) :
    (ptsToU64 base .full (word64OfBytesLE (List.take 8 bs) 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE (List.drop 48 bs) 0)) =
      ptsTo base .full bs := by
  have h48 : List.drop 48 bs = List.take 8 (List.drop 48 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  rw [h48, h0bs]
  have h48_pts : ptsToU64 (base + 48#64) .full (word64OfBytesLE (List.take 8 (List.drop 48 bs)) 0) =
      ptsTo (base + 48#64) .full (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 48 bs)) 0)) := rfl
  rw [h48_pts,
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  have h0join : ∀ (w : BitVec 64) (tl : List (BitVec 8)),
      tl.length = 48 →
      (ptsToU64 base .full w ∗ ptsTo (base + 8#64) .full tl) =
      ptsTo base .full (leBytes64 w ++ tl) := fun w tl htl => by
    have h := ptsTo_join_u64 base (o1 := 0#64) (o2 := 8#64) (bs := tl) w (by decide) (by omega)
    simpa only [BitVec.add_zero] using h
  rw [h0join _ _ (by simp)]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega), slice_take_all bs hbs]

/-- Join/split the 7 word/qword cells at `base + 448 .. base + 520` (`72` B tail of `520`-byte prefix). -/
theorem ptsTo_of_cells72_tail (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 520) :
    (ptsToU64 (base + 448#64) .full (word64OfBytesLE (List.take 8 (List.drop 448 bs)) 0) ∗
      ptsToU64 (base + 456#64) .full (word64OfBytesLE (List.take 8 (List.drop 456 bs)) 0) ∗
      ptsToU64 (base + 464#64) .full (word64OfBytesLE (List.take 8 (List.drop 464 bs)) 0) ∗
      ptsToU64 (base + 472#64) .full (word64OfBytesLE (List.take 8 (List.drop 472 bs)) 0) ∗
      ptsTo (base + 480#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs)) 0)) ∗
      ptsToU64 (base + 496#64) .full (word64OfBytesLE (List.take 8 (List.drop 496 bs)) 0) ∗
      ptsTo (base + 504#64) .full (leBytes128 (word128OfBytesLE (List.drop 504 bs) 0))) =
      ptsTo (base + 448#64) .full (List.drop 448 bs) := by
  have h504 : List.drop 504 bs = List.take 16 (List.drop 504 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  rw [h504]
  rw [ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]
  congr 1
  exact List.take_of_length_le (by simp [hbs])

/-- `epilogueStateBytes.take 464 = leBytes64 tag ++ bs448 ++ leBytes64 w448` (`ct2Sampled`). -/
theorem epilogueStateBytes_take464_of_slice
    (p1 tag w448 p7 p8 p37 p39 : BitVec 64) (bs : List (BitVec 8)) (b448 b496 b880 : List (BitVec 8))
    (hbs : bs.length = 448) :
    (epilogueStateBytes p1
      (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0)
      tag
      (word64OfBytesLE (List.take 8 bs) 0)
      (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 48 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 96 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 120 bs)) 0)
      p7 p8
      (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 56 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 80 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 104 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 128 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 144 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 160 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 176 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 192 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 208 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 224 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 240 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 256 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 272 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 288 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 304 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 320 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 336 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 352 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 368 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 384 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 400 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 416 bs)) 0)
      (word128OfBytesLE (List.drop 432 bs) 0)
      p37
      (word64OfBytesLE (List.take 8 (List.drop 72 bs)) 0)
      w448
      (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0)
      p39 b448 b496 b880).take 464 =
    leBytes64 tag ++ (bs ++ leBytes64 w448) := by
  have h432 : List.drop 432 bs = List.take 16 (List.drop 432 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  unfold epilogueStateBytes
  rw [h432, h0bs]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 456 = 464)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [take_append_left _ _ (by simp [hbs]) (by rfl : 448 + 8 = 456)]
  rw [slice_take_all bs hbs, take_append_left (leBytes64 w448) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

/-- `epilogueStateBytes.take 64 = leBytes64 tag ++ bs56` (`keysUnsampled` from `ct2Sampled`). -/
theorem epilogueStateBytes_take64_of_slice
    (p1 tag p5 p6 p7 p8 : BitVec 64)
    (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 : BitVec 128)
    (p37 p38 p39 p40 : BitVec 64) (bs : List (BitVec 8)) (b448 b496 b880 : List (BitVec 8))
    (hbs : bs.length = 56) :
    (epilogueStateBytes p1
      (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0)
      tag
      (word64OfBytesLE (List.take 8 bs) 0)
      (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0)
      (word64OfBytesLE (List.drop 48 bs) 0)
      p5 p6 p7 p8
      (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)
      q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
      p37 p38 p39
      (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0)
      p40 b448 b496 b880).take 64 =
    leBytes64 tag ++ bs := by
  have h48 : List.drop 48 bs = List.take 8 (List.drop 48 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  unfold epilogueStateBytes
  rw [h48, h0bs]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 56 = 64)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [take_append_left _ _ (by simp [hbs]) (by rfl : 56 + 0 = 56), List.take_zero, List.append_nil]
  exact slice_take_all bs hbs

/-- `epilogueStateBytes.take 536 = leBytes64 tag ++ bs520 ++ leBytes64 w520` (`ekReceivedCt1Sampled`). -/
theorem epilogueStateBytes_take536_of_slice
    (tag w520 p39 : BitVec 64) (bs : List (BitVec 8)) (b448 b496 : List (BitVec 8))
    (hbs : bs.length = 520) :
    (epilogueStateBytes
      (word64OfBytesLE (List.take 8 (List.drop 496 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0)
      tag
      (word64OfBytesLE (List.take 8 bs) 0)
      (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 48 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 96 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 120 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 464 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 472 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 56 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 80 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 104 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 128 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 144 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 160 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 176 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 192 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 208 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 224 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 240 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 256 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 272 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 288 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 304 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 320 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 336 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 352 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 368 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 384 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 400 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 416 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 432 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 456 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 72 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 448 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0)
      p39 b448
      (leBytes128 (word128OfBytesLE (List.drop 504 bs) 0) ++
        (leBytes64 w520 ++ b496))
      (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs)) 0))).take 536 =
    leBytes64 tag ++ (bs ++ leBytes64 w520) := by
  have h504 : List.drop 504 bs = List.take 16 (List.drop 504 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  unfold epilogueStateBytes
  rw [h504, h0bs]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 528 = 536)]
  congr 1
  simp only [List.append_assoc]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [take_append_left _ _ (by simp [hbs]) (by rfl : 520 + 8 = 528)]
  rw [slice_take_all bs hbs, take_append_left (leBytes64 w520) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

/-! ## 3. Split `Relocatable` lemmas keeping `epoch` explicit -/

/-- `ChunkedCt2SampledOwn` split into flat `448`-byte prefix (`PolyEncoderOwn + AuthenticatorOwn`)
plus explicit `u64` `s.uc.epoch` at `+0x1c0`. -/
theorem relocatable_chunkedCt2Sampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 448 (fun p =>
      PolyEncoderOwn block p .full s.sending_ct2 ∗
      AuthenticatorOwn block (p + 0x190#64) .full s.uc.auth) :=
  ((relocatable_polyEncoderOwn block s.sending_ct2).seq
    (relocatable_authenticatorOwn block s.uc.auth)).congr (fun _ _ => ⟨Entails.rfl, Entails.rfl⟩)

/-- `ChunkedEkReceivedCt1SampledOwn` split into flat `520`-byte prefix
(`PolyEncoderOwn + AuthenticatorOwn + es + ek + ct1`) plus explicit `u64` `s.uc.epoch` at `+0x208`. -/
theorem relocatable_chunkedEkRecvCt1Sampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 520 (fun p =>
      PolyEncoderOwn block p .full s.sending_ct1 ∗
      AuthenticatorOwn block (p + 0x190#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 0x1c0#64) .full s.uc.es ∗
      SpqrByteVecOwn block (p + 0x1d8#64) .full s.uc.ek ∗
      SpqrByteVecOwn block (p + 0x1f0#64) .full s.uc.ct1) := by
  have h1 := (relocatable_polyEncoderOwn block s.sending_ct1).seq
    (relocatable_authenticatorOwn block s.uc.auth)
  have h2 := h1.seq (relocatable_spqrByteVecOwn block s.uc.es)
  have h3 := h2.seq (relocatable_spqrByteVecOwn block s.uc.ek)
  have h4 := h3.seq (relocatable_spqrByteVecOwn block s.uc.ct1)
  refine h4.congr (fun _ _ => ?_)
  constructor <;> (simp only [AtomSep.sepConj_assoc]; exact Entails.rfl)

end

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers
