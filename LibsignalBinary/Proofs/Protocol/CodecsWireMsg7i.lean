/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import

/-!
# `P035` (`SignalMessage::try_from`) None-Packing & Slice Helpers (`CodecsWireMsg7i`)

Exports `pack_optU32_none`, `pack_optVecU8_none` (shared with `CodecsPksm3`), and
`slice_split_proto` (used by `CodecsWireMsg7`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i

open Arm64
open AtomSep (SepProp Dfrac Entails ptsTo ptsToU8 ptsToU32 ptsToU64 ptsTo_append sepExists_intro)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)

theorem pack_optU32_none {slot : BitVec 64} {tail4 : List (BitVec 8)}
    (hbnd : slot.toNat + 8 ≤ 2 ^ 64) (ht4 : tail4.length = 4) :
    (ptsTo slot .full (leBytes32 0#32) ∗ ptsTo (slot + 4#64) .full tail4) ⊢
      OptU32WordAt slot .full none := by
  unfold OptU32WordAt
  dsimp only
  refine Entails.trans ?_ (sepExists_intro _ tail4)
  have hp : slot.toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4 := ⟨hbnd, ht4⟩
  dsimp [ptsToU32]; sep_frame

theorem pack_optVecU8_none (block : BitVec 64 → Nat → SepProp)
    {slot : BitVec 64} {tail16 : List (BitVec 8)}
    (hbnd : slot.toNat + 24 ≤ 2 ^ 64) (ht16 : tail16.length = 16) :
    (ptsTo slot .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (slot + 8#64) .full tail16) ⊢
      OptVecU8Own block slot .full none := by
  unfold OptVecU8Own
  dsimp only
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  have hp : slot.toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16 := ⟨hbnd, ht16⟩
  dsimp [ptsToU64]; sep_frame

theorem slice_split_proto {slicePtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbs9 : 9 ≤ bs.length) (hbd : slicePtr.toNat + bs.length ≤ 2 ^ 64) :
    let verByte := bs.headD 0
    let protoBs := (bs.take (bs.length - 8)).drop 1
    let macBs := bs.drop (bs.length - 8)
    bs = verByte :: (protoBs ++ macBs) ∧
    protoBs.length = bs.length - 9 ∧
    (ptsTo (slicePtr + 1#64) dq protoBs ∗
      (ptsToU8 slicePtr dq verByte ∗
        ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 protoBs.length) dq macBs)) =
      ptsTo slicePtr dq bs := by
  cases bs with
  | nil => simp at hbs9
  | cons v tl =>
    dsimp only [List.headD_cons]
    have htl8 : 8 ≤ tl.length := by simp at hbs9; omega
    have hsub : (v :: tl).length - 8 = (tl.length - 8) + 1 := by simp; omega
    have htake : (v :: tl).take ((v :: tl).length - 8) = v :: tl.take (tl.length - 8) := by
      rw [hsub, List.take_succ_cons]
    have hdrop_mac : (v :: tl).drop ((v :: tl).length - 8) = tl.drop (tl.length - 8) := by
      rw [hsub, List.drop_succ_cons]
    rw [htake, hdrop_mac, List.drop_succ_cons, List.drop_zero]
    have hplen : (tl.take (tl.length - 8)).length = (v :: tl).length - 9 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]; simp
    have hcat : v :: tl = [v] ++ (tl.take (tl.length - 8) ++ tl.drop (tl.length - 8)) := by
      rw [List.take_append_drop]; rfl
    refine ⟨by rw [List.take_append_drop], hplen, ?_⟩
    conv => rhs; rw [hcat]
    rw [ptsTo_append (by simp at hbd ⊢; omega),
        show ([v] : List (BitVec 8)).length = 1 from rfl,
        ptsTo_append (by rw [List.length_take, List.length_drop]; simp at hbd; omega),
        hplen]
    dsimp [ptsToU8]
    sep_perm

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i
