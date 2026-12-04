/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import

/-!
# `byteDecodeRaw` Coefficient Bound (`Poly.Serialize.Decode1`)

- **Role**: `Role::Proof` (untrusted).
- **Contents**: Shared `byteDecodeRaw_lt_two_pow` bound (`< 2 ^ d`) for FIPS 203 bit-unpacking.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  bytesToBits byteDecodeRaw
)

private theorem array_getD_ofFn {α : Type _} {n : Nat} (f : Fin n → α) (i : Nat) (d : α)
    (hi : i < n) : (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  unfold Array.getD
  split
  · rename_i h; change (Array.ofFn f)[i]'h = f ⟨i, hi⟩; exact Array.getElem_ofFn h
  · rename_i h; exact False.elim (h (by simp [hi]))

theorem byteDecodeRaw_lt_two_pow (d : Nat) (_hd : d < 16) (bs : List (BitVec 8))
    (idx : Nat) (hidx : idx < 256) :
    (byteDecodeRaw d bs).getD idx 0 < 2 ^ d := by
  unfold byteDecodeRaw
  rw [array_getD_ofFn _ _ _ hidx]; dsimp only
  have hfold : ∀ (xs : List Nat) (init : Nat), init < 2 ^ d → (∀ k ∈ xs, k < d) →
      xs.foldl (fun acc k => acc ||| ((bytesToBits bs).getD (idx * d + k) 0 <<< k)) init < 2 ^ d := by
    intro xs; induction xs with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hm
      apply ih
      · dsimp only
        apply Nat.or_lt_two_pow hi
        have hxd : x < d := hm x List.mem_cons_self
        have hbit : (bytesToBits bs).getD (idx * d + x) 0 ≤ 1 := by
          unfold bytesToBits
          by_cases hb : idx * d + x < 8 * bs.length
          · rw [array_getD_ofFn _ _ _ hb]; dsimp only
            rw [Nat.and_one_is_mod]; omega
          · unfold Array.getD; split
            · rename_i h; simp at h; omega
            · omega
        rcases (show (bytesToBits bs).getD (idx * d + x) 0 = 0 ∨
            (bytesToBits bs).getD (idx * d + x) 0 = 1 by omega) with hb0 | hb1
        · rw [hb0, Nat.zero_shiftLeft]; exact Nat.two_pow_pos d
        · rw [hb1, Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) hxd
      · intro k hk; exact hm k (List.mem_cons_of_mem x hk)
  exact hfold (List.range d) 0 (Nat.two_pow_pos d) (fun k hk => List.mem_range.mp hk)

end LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
