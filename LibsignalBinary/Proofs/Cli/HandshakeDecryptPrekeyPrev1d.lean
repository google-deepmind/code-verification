/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import

/-!
# `Chain::merge` Cursor Segment & BitVec Helpers (`Cli.HandshakeDecryptPrekeyPrev1d`)

Provides `mem_recomb_seg`, `reaches_cursor_bd`, and 64-bit unsigned comparison/subtraction lemmas
shared by `Chain::merge` and `SessionStructure::merge` proofs in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails ptsTo Reaches
  sepConj_assoc sepConj_mono_left
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)

theorem mem_recomb_seg {dq : Dfrac} {curPtr dataPtr : BitVec 64}
    {preMem : SepProp} {seg rem bs : List (BitVec 8)}
    (hbnd : curPtr.toNat + (seg ++ rem).length ≤ 2 ^ 64)
    (hrecomb : (preMem ∗ ptsTo curPtr dq (seg ++ rem)) ⊢ ptsTo dataPtr dq bs) :
    ((preMem ∗ ptsTo curPtr dq seg) ∗
      ptsTo (curPtr + BitVec.ofNat 64 seg.length) dq rem) ⊢
      ptsTo dataPtr dq bs := by
  rw [sepConj_assoc, ← ptsTo_append (by rw [List.length_append] at hbnd; omega)]
  exact hrecomb

theorem reaches_cursor_bd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bufPtrPtr slicePtr curPtr : BitVec 64} {cur : List (BitVec 8)}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗ F)
    (hk : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 → slicePtr.toNat + 16 ≤ 2 ^ 64 →
      curPtr.toNat + cur.length ≤ 2 ^ 64 →
      Reaches onExit pc (CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        curPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr curPtr cur := by
    unfold CliProstBufCursorOwn
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (Entails.of_eq (sepConj_assoc _ _ _))))
    (Reaches.pure_left fun h => hk h.1 h.2.1 h.2.2)

theorem bv64_ule_ofNat_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  omega

theorem bv64_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hle_bv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha]; exact hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
