/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers

/-!
# SPQR v1.6.0 `States::recv` Additional VDec Slice Helpers (`StatesRecvVDecSliceHelpers2`)

Byte-slice decomposition, `epilogueStateBytes` prefix lemmas (`512` B and `888` B),
prefix relocatability (`496` B), and `u8` tag-inequality lemmas for the `send_ek` and
`send_ct` VDec arms.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open AtomSep (
  SepProp Dfrac Entails
  ptsTo ptsToU64
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (PolyEncoderOwn SpqrByteVecOwn AuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_polyEncoderOwn relocatable_authenticatorOwn relocatable_spqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  ptsTo_join_off epilogueStateBytes slice_append_contig
  ptsTo_join_u64 ptsTo_join_u128
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers (
  take_append_left slice_cons_right leBytes64_take_drop leBytes128_take_drop
)

/-- Join `48` B of tail cells (`448..496`: 4 u64 + 1 u128) into `ptsTo (base + 448) .full (bs.drop 448)`. -/
theorem ptsTo_of_cells48_tail (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 496) :
    (ptsToU64 (base + 448#64) .full (word64OfBytesLE (List.take 8 (List.drop 448 bs)) 0) ∗
     ptsToU64 (base + 456#64) .full (word64OfBytesLE (List.take 8 (List.drop 456 bs)) 0) ∗
     ptsToU64 (base + 464#64) .full (word64OfBytesLE (List.take 8 (List.drop 464 bs)) 0) ∗
     ptsToU64 (base + 472#64) .full (word64OfBytesLE (List.take 8 (List.drop 472 bs)) 0) ∗
     ptsTo (base + 480#64) .full (leBytes128 (word128OfBytesLE (List.drop 480 bs) 0))) =
    ptsTo (base + 448#64) .full (bs.drop 448) := by
  have h480 : List.drop 480 bs = List.take 16 (List.drop 480 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  rw [h480]
  rw [ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]
  congr 1
  exact List.take_of_length_le (by simp [hbs])

/-- Split/join `496` B `ptsTo` into `448` B prefix + `48` B tail. -/
theorem ptsTo_split_496_448 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 496) :
    (ptsTo base .full (bs.take 448) ∗ ptsTo (base + 448#64) .full (bs.drop 448)) =
      ptsTo base .full bs := by
  have h := ptsTo_join_off base (o1 := 0#64) (o2 := 448#64)
    (bs1 := bs.take 448) (bs2 := bs.drop 448) (by simp [hbs]) (by simp [hbs])
  simp only [BitVec.add_zero, List.take_append_drop] at h
  exact h

/-- Join `56` B of tail cells (`448..504`: 4 u64 + 1 u128 + 1 u64) into `ptsTo (base + 448) .full (bs.drop 448)`. -/
theorem ptsTo_of_cells56_tail (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 504) :
    (ptsToU64 (base + 448#64) .full (word64OfBytesLE (List.take 8 (List.drop 448 bs)) 0) ∗
     ptsToU64 (base + 456#64) .full (word64OfBytesLE (List.take 8 (List.drop 456 bs)) 0) ∗
     ptsToU64 (base + 464#64) .full (word64OfBytesLE (List.take 8 (List.drop 464 bs)) 0) ∗
     ptsToU64 (base + 472#64) .full (word64OfBytesLE (List.take 8 (List.drop 472 bs)) 0) ∗
     ptsTo (base + 480#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs)) 0)) ∗
     ptsToU64 (base + 496#64) .full (word64OfBytesLE (List.drop 496 bs) 0)) =
    ptsTo (base + 448#64) .full (bs.drop 448) := by
  have h496 : List.drop 496 bs = List.take 8 (List.drop 496 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  rw [h496]
  have hlast : ptsToU64 (base + 496#64) .full (word64OfBytesLE (List.take 8 (List.drop 496 bs)) 0) =
      ptsTo (base + 496#64) .full (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 496 bs)) 0)) := rfl
  rw [hlast]
  rw [ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]
  congr 1
  exact List.take_of_length_le (by simp [hbs])

/-- Split/join `504` B `ptsTo` into `448` B prefix + `56` B tail. -/
theorem ptsTo_split_504_448 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 504) :
    (ptsTo base .full (bs.take 448) ∗ ptsTo (base + 448#64) .full (bs.drop 448)) =
      ptsTo base .full bs := by
  have h := ptsTo_join_off base (o1 := 0#64) (o2 := 448#64)
    (bs1 := bs.take 448) (bs2 := bs.drop 448) (by simp [hbs]) (by simp [hbs])
  simp only [BitVec.add_zero, List.take_append_drop] at h
  exact h

/-- Split/join `880` B `ptsTo` into `504` B prefix + `376` B tail (for `memcpy`). -/
theorem ptsTo_split_880_504 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 880) :
    (ptsTo base .full (bs.take 504) ∗ ptsTo (base + 504#64) .full (bs.drop 504)) =
      ptsTo base .full bs := by
  have h := ptsTo_join_off base (o1 := 0#64) (o2 := 504#64)
    (bs1 := bs.take 504) (bs2 := bs.drop 504) (by simp [hbs]) (by simp [hbs])
  simp only [BitVec.add_zero, List.take_append_drop] at h
  exact h

/-- The first `512` bytes of `epilogueStateBytes` built from `tag`, a `496`-byte slice `bs`,
and trailing word `w496` equal `leBytes64 tag ++ (bs ++ leBytes64 w496)`. -/
theorem epilogueStateBytes_take512_of_slice
    (tag w496 p39 : BitVec 64) (bs b448 b496 : List (BitVec 8))
    (hbs : bs.length = 496) :
    (epilogueStateBytes w496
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
      p39 b448 b496
      (leBytes128 (word128OfBytesLE (List.drop 480 bs) 0))).take 512 =
    leBytes64 tag ++ (bs ++ leBytes64 w496) := by
  have h480 : List.drop 480 bs = List.take 16 (List.drop 480 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  unfold epilogueStateBytes
  rw [h480, h0bs]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 504 = 512)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  have h496 : List.take 496 (List.drop 0 bs) = bs := by
    simpa using List.take_of_length_le (by simp [hbs])
  rw [h496]
  rw [take_append_left bs _ (by omega) (by rfl : 496 + 8 = 504)]
  congr 1

/-- The first `512` bytes of `epilogueStateBytes` built from `tag` and a `504`-byte slice `bs`
equal `leBytes64 tag ++ bs`. -/
theorem epilogueStateBytes_take512_of_slice504
    (tag p39 : BitVec 64) (bs b448 b496 : List (BitVec 8))
    (hbs : bs.length = 504) :
    (epilogueStateBytes (word64OfBytesLE (List.drop 496 bs) 0)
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
      p39 b448 b496
      (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs)) 0))).take 512 =
    leBytes64 tag ++ bs := by
  have h496 : List.drop 496 bs = List.take 8 (List.drop 496 bs) :=
    (List.take_of_length_le (by simp [hbs])).symm
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  unfold epilogueStateBytes
  rw [h496, h0bs]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 504 = 512)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  have h504 : List.take 504 (List.drop 0 bs) = bs := by
    simpa using List.take_of_length_le (by simp [hbs])
  rw [h504]
  exact List.take_left' (by omega)

/-- The first `888` bytes of `epilogueStateBytes` built from `tag` and an `880`-byte slice `bs`
(`504` B prefix + `376` B `memcpy` tail) equal `leBytes64 tag ++ bs`. -/
theorem epilogueStateBytes_take888_of_slice880
    (tag p39 : BitVec 64) (bs b448 : List (BitVec 8))
    (hbs : bs.length = 880) :
    (epilogueStateBytes (word64OfBytesLE (List.take 8 (List.drop 496 bs)) 0)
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
      p39 b448 (List.drop 504 bs)
      (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs)) 0))).take 888 =
    leBytes64 tag ++ bs := by
  have h0bs : List.take 8 bs = List.take 8 (List.drop 0 bs) := rfl
  unfold epilogueStateBytes
  rw [h0bs]
  simp (discharger := omega) only [leBytes64_take_drop bs, leBytes128_take_drop bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 880 = 888)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  have h504 : List.take 504 (List.drop 0 bs) = List.take 504 bs := rfl
  rw [h504, ← List.append_assoc, List.take_append_drop]
  exact List.take_left' (by omega)

/-- Relocatability of the `496`-byte prefix (`PolyEncoderOwn + AuthenticatorOwn + ek + dk`)
of `Chunked.SendEk.KeysSampled` (excluding the trailing `epoch` word at `+496`). -/
theorem relocatable_chunkedKeysSampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full s.sending_hdr ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.ek ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.dk) := by
  have h1 := Relocatable.seq (relocatable_polyEncoderOwn block s.sending_hdr)
    (relocatable_authenticatorOwn block s.uc.auth)
  have h2 := Relocatable.seq h1 (relocatable_spqrByteVecOwn block s.uc.ek)
  have h3 := Relocatable.seq h2 (relocatable_spqrByteVecOwn block s.uc.dk)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h3
  · change (((PolyEncoderOwn block p .full s.sending_hdr ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth) ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.ek) ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.dk) ⊢ _
    sep_perm
  · change _ ⊢ (((PolyEncoderOwn block p .full s.sending_hdr ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth) ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.ek) ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.dk)
    sep_perm

/-- Relocatability of the `496`-byte prefix (`PolyEncoderOwn + AuthenticatorOwn + dk + ct1`)
of `Chunked.SendEk.Ct1Received` (excluding the trailing `epoch` word at `+496`). -/
theorem relocatable_chunkedCt1Received_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full s.sending_ek ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.dk ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.ct1) := by
  have h1 := Relocatable.seq (relocatable_polyEncoderOwn block s.sending_ek)
    (relocatable_authenticatorOwn block s.uc.auth)
  have h2 := Relocatable.seq h1 (relocatable_spqrByteVecOwn block s.uc.dk)
  have h3 := Relocatable.seq h2 (relocatable_spqrByteVecOwn block s.uc.ct1)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h3
  · change (((PolyEncoderOwn block p .full s.sending_ek ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth) ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.dk) ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.ct1) ⊢ _
    sep_perm
  · change _ ⊢ (((PolyEncoderOwn block p .full s.sending_ek ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth) ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.dk) ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.ct1)
    sep_perm

/-- `subPState (zext32 tag) (zext32 c)` has `NE = true` whenever `tag ≠ c` (`BitVec 8`). -/
theorem subPState_u8_ne_true (tag c : BitVec 8) (hne : tag ≠ c) :
    Arm64.ConditionHolds .NE
      (AtomSep.subPState (BitVec.zeroExtend 32 tag) (BitVec.zeroExtend 32 c)) = true := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  apply hne
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  have ht : tag.toNat < 256 := tag.isLt
  have hc : c.toNat < 256 := c.isLt
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_not] at h1
  omega

/-- `subPState (zext32 tag) (zext32 c)` has `EQ = false` whenever `tag ≠ c` (`BitVec 8`). -/
theorem subPState_u8_eq_false (tag c : BitVec 8) (hne : tag ≠ c) :
    Arm64.ConditionHolds .EQ
      (AtomSep.subPState (BitVec.zeroExtend 32 tag) (BitVec.zeroExtend 32 c)) = false := by
  have h := subPState_u8_ne_true tag c hne
  simp only [Arm64.ConditionHolds, Bool.not_eq_true'] at h ⊢
  exact h

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2
