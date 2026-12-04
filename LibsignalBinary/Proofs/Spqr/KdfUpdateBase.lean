/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `kdf::hkdf_to_slice` Spec & Slice Helpers (`KdfUpdateBase`)

Defines `hkdfToSliceAtom`, `hkdfToSliceSpec` (with `FrameX16`/`FrameX30`), and shared `readSlice`
helpers for `spqr::kdf::hkdf_to_slice` and `Authenticator::update` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfUpdateBase

open Arm64
open Carbon (AbiSpec SepProp Dfrac ptsTo ptsToUninit)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (hkdfMaxOkmLen hkdfToSliceUnchecked)
open LibsignalBinary.Generated.Spqr (
  rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom
)

abbrev hkdfToSliceAtom := rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom

/-- `AbiSpec` for `spqr::kdf::hkdf_to_slice(salt_ptr @ x0, salt_len @ x1, ikm_ptr @ x2,
ikm_len @ x3, info_ptr @ x4, info_len @ x5, okm_ptr @ x6, okm_len @ x7)`. -/
@[expose] def hkdfToSliceSpec (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen compressStackNeed : Nat) : AbiSpec where
  stackNeed := 1232 + compressStackNeed
  pre := fun rb =>
    ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
      rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
      rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
      rb.x6 = okmPtr ∧ rb.x7 = BitVec.ofNat 64 okmLen ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ salt.length < 2 ^ 60 ∧
      ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 60 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ info.length < 2 ^ 60 ∧
      okmPtr.toNat + okmLen ≤ 2 ^ 64 ∧ okmLen ≤ hkdfMaxOkmLen⌝ ∗
    shaInv ∗
    ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗
    ptsToUninit okmPtr okmLen
  post := fun _ _ =>
    shaInv ∗
    ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗
    ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen)

theorem hkdfToSliceSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen csn : Nat) :
    (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hkdfToSliceSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen csn : Nat) :
    (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen csn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem leBytes128_readSlice32_0 {bs : List (BitVec 8)} {off : Nat} (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) =
      Carbon.Pure.readSlice bs off 16 := by
  have hl : (Carbon.Pure.readSlice bs off 32).length = 32 := by
    rw [Carbon.Pure.readSlice, List.length_take, List.length_drop]; omega
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    Carbon.Pure.readSlice, List.take_take, show min 16 32 = 16 from rfl, Carbon.Pure.readSlice]

theorem leBytes128_readSlice32_16 {bs : List (BitVec 8)} {off : Nat} (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) =
      Carbon.Pure.readSlice bs (off + 16) 16 := by
  have hl : (Carbon.Pure.readSlice bs off 32).length = 32 := by
    rw [Carbon.Pure.readSlice, List.length_take, List.length_drop]; omega
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), Carbon.Pure.readSlice,
    List.drop_take, List.drop_drop, List.take_take, show min 16 (32 - 16) = 16 from rfl,
    Carbon.Pure.readSlice]

theorem readSlice_append_adj {bs : List (BitVec 8)} {off m n : Nat}
    (_h : off + m + n ≤ bs.length) :
    Carbon.Pure.readSlice bs off m ++ Carbon.Pure.readSlice bs (off + m) n =
      Carbon.Pure.readSlice bs off (m + n) := by
  rw [Carbon.Pure.readSlice, Carbon.Pure.readSlice, Carbon.Pure.readSlice]
  have hdt : ((bs.drop off).take (m + n)).drop m = (bs.drop (off + m)).take n := by
    rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
  rw [← hdt]
  conv => rhs; rw [← List.take_append_drop m ((bs.drop off).take (m + n))]
  rw [List.take_take, Nat.min_eq_left (by omega)]

theorem readSlice_zero_full {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    Carbon.Pure.readSlice bs 0 n = bs := by
  rw [Carbon.Pure.readSlice, List.drop_zero, List.take_of_length_le (by omega)]

end LibsignalBinary.Proofs.Spqr.KdfUpdateBase
