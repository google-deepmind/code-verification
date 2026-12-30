/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import

/-!
# `libsignal-cli` `main` Pure Slice-Descriptor & `ArgvShapeOk` Helpers (`Cli.MainExecParse2`)

Pure byte-list decomposition lemmas for `sliceDescsBytes`, geometric growth capacity
(`rawVecGrowCapGen_argv`), and `ArgvShapeOk` classification lemmas used by V5 `main` proofs in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse2

open Arm64 ProofLib
open VerifiedLibraries.RustStd (rawVecGrowCapGen)
open CryptoVerification.SignalSession (ArgvShapeOk)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  sliceDescsBytes sliceDescsBytes_append sliceDescsBytes_cons
)

theorem sliceDescsBytes_split_at (pairs : List (BitVec 64 × List (BitVec 8)))
    {k : Nat} (hk : k < pairs.length) :
    sliceDescsBytes pairs =
      sliceDescsBytes (pairs.take k) ++
        (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ++
        sliceDescsBytes (pairs.drop (k + 1)) := by
  have hsplit : pairs = pairs.take k ++ pairs[k] :: pairs.drop (k + 1) := by
    have h1 := (List.take_append_drop k pairs).symm
    rw [List.drop_eq_getElem_cons hk] at h1
    exact h1
  have hcons := sliceDescsBytes_cons pairs[k].1 pairs[k].2 (pairs.drop (k + 1))
  exact (congrArg sliceDescsBytes hsplit).trans
    (by rw [sliceDescsBytes_append]; simp only [hcons, List.append_assoc])

theorem sliceDescsBytes_head_drop1 {pairs : List (BitVec 64 × List (BitVec 8))}
    (h0 : 0 < pairs.length) :
    sliceDescsBytes pairs =
      leBytes64 pairs[0].1 ++
        (leBytes64 (BitVec.ofNat 64 pairs[0].2.length) ++ sliceDescsBytes (pairs.drop 1)) := by
  cases pairs with
  | nil => cases h0
  | cons p rest => rfl

theorem sliceDescsBytes_take1 {pairs : List (BitVec 64 × List (BitVec 8))}
    (h0 : 0 < pairs.length) :
    leBytes64 pairs[0].1 ++ leBytes64 (BitVec.ofNat 64 pairs[0].2.length) =
      sliceDescsBytes (pairs.take 1) := by
  cases pairs with
  | nil => cases h0
  | cons p rest => simp [sliceDescsBytes]

theorem sliceDescsBytes_two (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    sliceDescsBytes [(p1, bs1), (p2, bs2)] =
      (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ++
      (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length)) := by
  simp [sliceDescsBytes]

theorem rawVecGrowCapGen_argv {cap : Nat} (h4 : 4 ≤ cap) :
    rawVecGrowCapGen 16 cap (cap + 1) = 2 * cap := by
  unfold rawVecGrowCapGen
  have hmin : VerifiedLibraries.RustStd.rawVecMinNonZeroCap 16 = 4 := by decide
  rw [hmin]
  simp only [Nat.max_def]
  split <;> split <;> omega

theorem mal_len2 {args : List String} (hlen : args.length = 2)
    (hmal : ArgvShapeOk args = false) (h0 : 0 < args.length) :
    args[0] ≠ "send" ∧ args[0] ≠ "recv" := by
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  unfold ArgvShapeOk at hmal
  simp only [List.getElem_cons_zero]
  constructor <;> intro h <;> subst h <;> simp at hmal

theorem mal_len3 {args : List String} (hlen : args.length = 3)
    (hmal : ArgvShapeOk args = false) (h0 : 0 < args.length) :
    args[0] ≠ "init" ∧ args[0] ≠ "keygen" := by
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
  unfold ArgvShapeOk at hmal
  simp only [List.getElem_cons_zero]
  constructor <;> intro h <;> subst h <;> simp at hmal

theorem list_eq_of_len4 {α : Type} {l : List α} (h : l.length = 4) :
    ∃ b0 b1 b2 b3, l = [b0, b1, b2, b3] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp_all

theorem list_eq_of_len6 {α : Type} {l : List α} (h : l.length = 6) :
    ∃ b0 b1 b2 b3 b4 b5, l = [b0, b1, b2, b3, b4, b5] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp_all

end LibsignalBinary.Proofs.Cli.MainExecParse2
