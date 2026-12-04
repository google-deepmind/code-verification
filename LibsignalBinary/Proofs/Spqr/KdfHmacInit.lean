/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Hmac<Sha256>::new_from_slice` Specification & Pure Helpers (`KdfHmacInit`)

Defines `hmacNewFromSliceSpec` and shared pure bitvector/register helpers for SPQR KDF proofs
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfHmacInit

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec SepProp Dfrac MachineRegs ptsTo ptsToU64 ptsToUninit regsOwn Reaches
)
open CryptoGames.HMAC (ShaState sha256IV)
open LibsignalBinary.Proofs.Spqr.KdfPure (hmacIpad hmacOpad HmacSha256Own)
open LibsignalBinary.Generated.Spqr (
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCs9vWyNfiRYgx_4spqrAtom
)

abbrev hmacNewFromSliceAtom :=
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCs9vWyNfiRYgx_4spqrAtom

/-! ## 1. Pure Byte & Bitvector Helpers -/

theorem readSlice_exact32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    Carbon.Pure.readSlice bs 0 32 = bs := by
  rw [Carbon.Pure.readSlice, List.drop_zero, List.take_of_length_le (by omega)]

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ r : MachineRegs, r = rb → Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  h rb rfl

theorem lsr6_of_lt61 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n >>> 6 = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n / 64 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem mask64_lo6 : ∀ k : Fin 64, k.val < 6 →
    (0x7fffffffffffffc0#64 : BitVec 64)[k.val] = false := by decide

private theorem mask64_mid : ∀ k : Fin 64, ¬ k.val < 6 → k.val ≠ 63 →
    (0x7fffffffffffffc0#64 : BitVec 64)[k.val] = true := by decide

theorem and_mask64_of_lt61 {n : Nat} (hn : n < 2 ^ 61) :
    (BitVec.ofNat 64 n &&& 0x7fffffffffffffc0#64) = BitVec.ofNat 64 (64 * (n / 64)) := by
  have hlt : n < 2 ^ 63 := by omega
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n &&& 0x7fffffffffffffc0#64) =
      (BitVec.ofNat 64 n >>> 6) <<< 6 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    by_cases h63 : i = 63
    · subst h63
      have hn63 : (BitVec.ofNat 64 n)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.testBit_lt_two_pow hlt]
      have hr63 : ((BitVec.ofNat 64 n >>> 6) <<< 6)[63] = (BitVec.ofNat 64 n)[63] := by
        simp [BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
      rw [BitVec.getElem_and, hn63, hr63, hn63]; rfl
    · by_cases h6 : i < 6
      · simp [BitVec.getElem_and, BitVec.getElem_shiftLeft, mask64_lo6 ⟨i, hi⟩ h6, h6]
      · have hidx : 6 + (i - 6) = i := by omega
        simp [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
          BitVec.getLsbD_eq_getElem hi, mask64_mid ⟨i, hi⟩ h6 h63, h6, hidx]
  rw [h1, lsr6_of_lt61 hn, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n / 64 < 2 ^ 64), Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * (n / 64) < 2 ^ 64),
    Nat.mul_comm (n / 64) 64, Nat.mod_eq_of_lt (by omega)]

theorem and_63_of_lt64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 0x3f#64) = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (0x3f#64 : BitVec 64).toNat = 63 from rfl,
    show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 64 < 2 ^ 64)]

/-! ## 2. `Hmac<Sha256>::new_from_slice` Specification -/

/-- `AbiSpec` for `<Hmac<Sha256> as KeyInit>::new_from_slice(sret @ x0, key_ptr @ x1, key_len @ x2)`:
writes `Result::Ok` (`0#64`) at `sret` and initialized `HmacSha256Own` at `sret + 8#64`
(with no alignment requirement on `keyPtr`). -/
@[expose] def hmacNewFromSliceSpec (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (sret keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (compressStackNeed : Nat) : AbiSpec where
  stackNeed := 544 + compressStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sret ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 key.length ∧
      sret.toNat % 8 = 0 ∧ sret.toNat + 152 ≤ 2 ^ 64 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 61⌝ ∗
    shaInv ∗
    ptsToUninit sret 152 ∗
    ptsTo keyPtr dqKey key
  post := fun _ _ =>
    shaInv ∗
    ptsToU64 sret .full 0#64 ∗
    HmacSha256Own (sret + 8#64) .full []
      (F sha256IV (hmacIpad F key)) 1 (F sha256IV (hmacOpad F key)) ∗
    ptsTo keyPtr dqKey key

theorem hmacNewFromSliceSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (sret keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (csn : Nat) :
    (hmacNewFromSliceSpec F shaInv sret keyPtr dqKey key csn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hmacNewFromSliceSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (sret keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (csn : Nat) :
    (hmacNewFromSliceSpec F shaInv sret keyPtr dqKey key csn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Spqr.KdfHmacInit
