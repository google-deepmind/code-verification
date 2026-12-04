/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import

/-!
# Pure Encapsulation State Serialization (`Layer0.EncapsStateToBytes`)

Pure `encapsStateBytes` (`1536`B `rHat` + `512`B `e2` + `32`B `m` = `2080`B) and slice extraction
lemmas matching `mlkem768Encaps1With` and `mlkem768Encaps2List`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly
  compressAndEncode
  mlkem768Encaps1With
  polyAdd
  polyInvNtt
  polyNtt
  polyToCenteredI16Bytes
  sampleMatrixWith
  samplePolyCbd2
  sampleVecCbd2
  sha3_512List
  shake256List
  toByteVec
  vecDotNtt
  zeroPoly
)

@[expose] def encapsStateBytes (rHat : Array Poly) (e2 : Poly) (m : List (BitVec 8)) :
    List (BitVec 8) :=
  ((List.range 3).map fun i => polyToCenteredI16Bytes (rHat.getD i zeroPoly)).flatten ++
  polyToCenteredI16Bytes e2 ++
  m

private theorem flatten_map_pair_len {α β : Type _} (xs : List α) (f g : α → β) :
    (xs.map fun x => [f x, g x]).flatten.length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

@[simp] theorem polyToCenteredI16Bytes_length (p : Poly) :
    (polyToCenteredI16Bytes p).length = 512 := by
  unfold polyToCenteredI16Bytes
  have h := flatten_map_pair_len (List.range 256)
    (fun i => (BitVec.ofInt 16
      (if p.getD i 0 % 3329 ≤ 1664 then ((p.getD i 0 % 3329 : Nat) : Int)
       else ((p.getD i 0 % 3329 : Nat) : Int) - 3329)).truncate 8)
    (fun i => ((BitVec.ofInt 16
      (if p.getD i 0 % 3329 ≤ 1664 then ((p.getD i 0 % 3329 : Nat) : Int)
       else ((p.getD i 0 % 3329 : Nat) : Int) - 3329)) >>> 8).truncate 8)
  simpa [List.length_range] using h

theorem encapsStateBytes_eq_append (rHat : Array Poly) (e2 : Poly) (m : List (BitVec 8)) :
    encapsStateBytes rHat e2 m =
      polyToCenteredI16Bytes (rHat.getD 0 zeroPoly) ++
      polyToCenteredI16Bytes (rHat.getD 1 zeroPoly) ++
      polyToCenteredI16Bytes (rHat.getD 2 zeroPoly) ++
      polyToCenteredI16Bytes e2 ++
      m := by
  unfold encapsStateBytes
  have hr : List.range 3 = [0, 1, 2] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

@[simp] theorem encapsStateBytes_length (rHat : Array Poly) (e2 : Poly) {m : List (BitVec 8)}
    (hm : m.length = 32) :
    (encapsStateBytes rHat e2 m).length = 2080 := by
  rw [encapsStateBytes_eq_append]
  simp only [List.length_append, polyToCenteredI16Bytes_length, hm]

theorem toByteVec_eq_of_length {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (toByteVec n bs).toList = bs := by
  change ((List.range n).map fun i => bs.getD i 0#8) = bs
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem mlkem768Encaps1With_eq (sampler : List (BitVec 8) → Poly)
    (hdr rand32 : List (BitVec 8)) (hhdr : 64 ≤ hdr.length) :
    mlkem768Encaps1With sampler hdr rand32 =
      let seed := hdr.take 32
      let pkHash := (hdr.drop 32).take 32
      let m := rand32.take 32
      let hashed := sha3_512List (m ++ pkHash)
      let ss := hashed.take 32
      let coins := (hashed.drop 32).take 32
      let aTrans := sampleMatrixWith sampler 3 seed false
      let rHat := (sampleVecCbd2 3 coins 0).map polyNtt
      let e1 := sampleVecCbd2 3 coins 3
      let e2 := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
      let uVec : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (polyInvNtt (vecDotNtt 3 (aTrans.getD i #[]) rHat)) (e1.getD i zeroPoly)
      let ct1 := ((List.range 3).map fun i => compressAndEncode 10 (uVec.getD i zeroPoly)).flatten
      some (ct1, encapsStateBytes rHat e2 m, ss) := by
  have hlt : ¬(hdr.length < 64) := by omega
  unfold mlkem768Encaps1With encapsStateBytes
  simp only [hlt, ite_false]

private theorem drop_append_exact {α : Type _} {a b : List α} {k : Nat} (ha : a.length = k) :
    (a ++ b).drop k = b := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), ha, Nat.sub_self,
    List.nil_append, List.drop_zero]

private theorem drop_add_append {α : Type _} {a b : List α} {k : Nat}
    (ha : a.length = k) (m : Nat) :
    (a ++ b).drop (k + m) = b.drop m := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), ha, Nat.add_sub_cancel_left,
    List.nil_append]

private theorem take_append_exact {α : Type _} {a b : List α} {k : Nat} (ha : a.length = k) :
    (a ++ b).take k = a := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem encapsStateBytes_rHat_slice (rHat : Array Poly) (e2 : Poly) (m : List (BitVec 8))
    (i : Nat) (hi : i < 3) :
    ((encapsStateBytes rHat e2 m).drop (512 * i)).take 512 =
      polyToCenteredI16Bytes (rHat.getD i zeroPoly) := by
  rw [encapsStateBytes_eq_append]
  have h0 : (polyToCenteredI16Bytes (rHat.getD 0 zeroPoly)).length = 512 :=
    polyToCenteredI16Bytes_length _
  have h1 : (polyToCenteredI16Bytes (rHat.getD 1 zeroPoly)).length = 512 :=
    polyToCenteredI16Bytes_length _
  have h2 : (polyToCenteredI16Bytes (rHat.getD 2 zeroPoly)).length = 512 :=
    polyToCenteredI16Bytes_length _
  match i, hi with
  | 0, _ =>
    simp only [Nat.mul_zero, List.drop_zero, List.append_assoc]
    exact take_append_exact h0
  | 1, _ =>
    simp only [Nat.mul_one, List.append_assoc]
    rw [drop_append_exact h0, take_append_exact h1]
  | 2, _ =>
    have hm2 : 512 * 2 = 512 + 512 := rfl
    rw [hm2]
    simp only [List.append_assoc]
    rw [drop_add_append h0, drop_append_exact h1, take_append_exact h2]
  | _ + 3, h => exact absurd h (by omega)

theorem encapsStateBytes_e2_slice (rHat : Array Poly) (e2 : Poly) (m : List (BitVec 8)) :
    ((encapsStateBytes rHat e2 m).drop 1536).take 512 = polyToCenteredI16Bytes e2 := by
  rw [encapsStateBytes_eq_append]
  have h012 :
      (polyToCenteredI16Bytes (rHat.getD 0 zeroPoly) ++
        polyToCenteredI16Bytes (rHat.getD 1 zeroPoly) ++
        polyToCenteredI16Bytes (rHat.getD 2 zeroPoly)).length = 1536 := by
    simp only [List.length_append, polyToCenteredI16Bytes_length]
  have he2 : (polyToCenteredI16Bytes e2).length = 512 := polyToCenteredI16Bytes_length _
  rw [List.append_assoc _ (polyToCenteredI16Bytes e2) m, drop_append_exact h012,
    take_append_exact he2]

theorem encapsStateBytes_m_slice (rHat : Array Poly) (e2 : Poly) {m : List (BitVec 8)}
    (hm : m.length = 32) :
    ((encapsStateBytes rHat e2 m).drop 2048).take 32 = m := by
  rw [encapsStateBytes_eq_append]
  have h012e :
      (polyToCenteredI16Bytes (rHat.getD 0 zeroPoly) ++
        polyToCenteredI16Bytes (rHat.getD 1 zeroPoly) ++
        polyToCenteredI16Bytes (rHat.getD 2 zeroPoly) ++
        polyToCenteredI16Bytes e2).length = 2048 := by
    simp only [List.length_append, polyToCenteredI16Bytes_length]
  rw [drop_append_exact h012e]
  exact List.take_of_length_le (by omega)

end LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes
