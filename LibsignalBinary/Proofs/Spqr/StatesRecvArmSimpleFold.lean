/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` Bounded-Budget `Words448` Folding (`StatesRecvArmSimpleFold`)

Small (`<= 5`-atom) spatial group definitions, entailments, and macros for folding `32`-slot
`Words448OwnOff` and `22`-slot `Words448LdpQOwnOff` regions within `pullAtomsToFront`'s `512`-step
search budget for `StatesRecvArmSimple*` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold

open Arm64
open Carbon (SepProp Entails ptsTo)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux (
  Words448 Words448OwnOff Words448LdpQOwnOff
)

@[expose] def W448G0 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 u.w0) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x08)) .full (leBytes64 u.w8) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes64 u.w16) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x18)) .full (leBytes64 u.w24)

@[expose] def W448G1 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 u.q32) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes64 u.w48) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x38)) .full (leBytes128 u.q56) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x48)) .full (leBytes64 u.w72)

@[expose] def W448G2 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 u.q80) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes64 u.w96) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x68)) .full (leBytes128 u.q104) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x78)) .full (leBytes64 u.w120)

@[expose] def W448G3 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 u.q128) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 u.q144) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 u.q160) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 u.q176)

@[expose] def W448G4 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 u.q192) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 u.q208) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xe0)) .full (leBytes128 u.q224) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xf0)) .full (leBytes128 u.q240)

@[expose] def W448G5 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x100)) .full (leBytes128 u.q256) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x110)) .full (leBytes128 u.q272) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x120)) .full (leBytes128 u.q288) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x130)) .full (leBytes128 u.q304)

@[expose] def W448G6 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x140)) .full (leBytes128 u.q320) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x150)) .full (leBytes128 u.q336) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x160)) .full (leBytes128 u.q352) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x170)) .full (leBytes128 u.q368)

@[expose] def W448G7 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x180)) .full (leBytes128 u.q384) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x190)) .full (leBytes128 u.q400) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x1a0)) .full (leBytes128 u.q416) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x1b0)) .full (leBytes128 u.q432)

@[expose] def W448Lo16 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  W448G0 base off u ∗ W448G1 base off u ∗ W448G2 base off u ∗ W448G3 base off u

@[expose] def W448Hi16 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  W448G4 base off u ∗ W448G5 base off u ∗ W448G6 base off u ∗ W448G7 base off u

@[expose] def LdpQHi0 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 u.q128 ++ leBytes128 u.q144) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 u.q160 ++ leBytes128 u.q176) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 u.q192 ++ leBytes128 u.q208) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xe0)) .full (leBytes128 u.q224 ++ leBytes128 u.q240) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x100)) .full (leBytes128 u.q256 ++ leBytes128 u.q272)

@[expose] def LdpQHi1 (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (off + 0x120)) .full (leBytes128 u.q288 ++ leBytes128 u.q304) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x140)) .full (leBytes128 u.q320 ++ leBytes128 u.q336) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x160)) .full (leBytes128 u.q352 ++ leBytes128 u.q368) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x180)) .full (leBytes128 u.q384 ++ leBytes128 u.q400) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x1a0)) .full (leBytes128 u.q416 ++ leBytes128 u.q432)

theorem fold_w448_g0 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 u.w0) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x08)) .full (leBytes64 u.w8) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes64 u.w16) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x18)) .full (leBytes64 u.w24)) ⊢ W448G0 base off u :=
  Entails.rfl

theorem fold_w448_g1 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 u.q32) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes64 u.w48) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x38)) .full (leBytes128 u.q56) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x48)) .full (leBytes64 u.w72)) ⊢ W448G1 base off u :=
  Entails.rfl

theorem fold_w448_g2 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 u.q80) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes64 u.w96) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x68)) .full (leBytes128 u.q104) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x78)) .full (leBytes64 u.w120)) ⊢ W448G2 base off u :=
  Entails.rfl

theorem fold_w448_g3 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 u.q128) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 u.q144) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 u.q160) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 u.q176)) ⊢ W448G3 base off u :=
  Entails.rfl

theorem fold_w448_g4 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 u.q192) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 u.q208) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xe0)) .full (leBytes128 u.q224) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xf0)) .full (leBytes128 u.q240)) ⊢ W448G4 base off u :=
  Entails.rfl

theorem fold_w448_g5 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x100)) .full (leBytes128 u.q256) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x110)) .full (leBytes128 u.q272) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x120)) .full (leBytes128 u.q288) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x130)) .full (leBytes128 u.q304)) ⊢ W448G5 base off u :=
  Entails.rfl

theorem fold_w448_g6 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x140)) .full (leBytes128 u.q320) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x150)) .full (leBytes128 u.q336) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x160)) .full (leBytes128 u.q352) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x170)) .full (leBytes128 u.q368)) ⊢ W448G6 base off u :=
  Entails.rfl

theorem fold_w448_g7 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x180)) .full (leBytes128 u.q384) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x190)) .full (leBytes128 u.q400) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x1a0)) .full (leBytes128 u.q416) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x1b0)) .full (leBytes128 u.q432)) ⊢ W448G7 base off u :=
  Entails.rfl

theorem fold_w448_lo16 (base : BitVec 64) (off : Nat) (u : Words448) :
    (W448G0 base off u ∗ W448G1 base off u ∗ W448G2 base off u ∗ W448G3 base off u) ⊢
      W448Lo16 base off u := Entails.rfl

theorem fold_w448_hi16 (base : BitVec 64) (off : Nat) (u : Words448) :
    (W448G4 base off u ∗ W448G5 base off u ∗ W448G6 base off u ∗ W448G7 base off u) ⊢
      W448Hi16 base off u := Entails.rfl

theorem fold_w448_own (base : BitVec 64) (off : Nat) (u : Words448) :
    (W448Lo16 base off u ∗ W448Hi16 base off u) ⊢ Words448OwnOff base off u := by
  unfold W448Lo16 W448Hi16 W448G0 W448G1 W448G2 W448G3 W448G4 W448G5 W448G6 W448G7 Words448OwnOff
  simp only [Carbon.sepConj_assoc]; exact Entails.rfl

theorem fold_ldpQ_hi0 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 u.q128 ++ leBytes128 u.q144) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 u.q160 ++ leBytes128 u.q176) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 u.q192 ++ leBytes128 u.q208) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0xe0)) .full (leBytes128 u.q224 ++ leBytes128 u.q240) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x100)) .full (leBytes128 u.q256 ++ leBytes128 u.q272)) ⊢
      LdpQHi0 base off u := Entails.rfl

theorem fold_ldpQ_hi1 (base : BitVec 64) (off : Nat) (u : Words448) :
    (ptsTo (base + BitVec.ofNat 64 (off + 0x120)) .full (leBytes128 u.q288 ++ leBytes128 u.q304) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x140)) .full (leBytes128 u.q320 ++ leBytes128 u.q336) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x160)) .full (leBytes128 u.q352 ++ leBytes128 u.q368) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x180)) .full (leBytes128 u.q384 ++ leBytes128 u.q400) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x1a0)) .full (leBytes128 u.q416 ++ leBytes128 u.q432)) ⊢
      LdpQHi1 base off u := Entails.rfl

theorem fold_ldpQ_own (base : BitVec 64) (off : Nat) (u : Words448) :
    (W448G0 base off u ∗ W448G1 base off u ∗ W448G2 base off u ∗
     LdpQHi0 base off u ∗ LdpQHi1 base off u) ⊢ Words448LdpQOwnOff base off u := by
  unfold W448G0 W448G1 W448G2 LdpQHi0 LdpQHi1 Words448LdpQOwnOff
  simp only [Carbon.sepConj_assoc]; exact Entails.rfl

macro "fold_words448 " base:term:max off:term:max u:term:max : tactic => `(tactic| (
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g0 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g1 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g2 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g3 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g4 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g5 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g6 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g7 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_lo16 $base $off $u]
  sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_hi16 $base $off $u]
  sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_own $base $off $u]))

macro "fold_words448_ldpQ " base:term:max off:term:max u:term:max : tactic => `(tactic| (
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g0 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g1 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_w448_g2 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_ldpQ_hi0 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  have _fg := LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_ldpQ_hi1 $base $off $u
  (try simp only [Nat.reduceAdd] at _fg); sep_rw [_fg]; clear _fg
  sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold.fold_ldpQ_own $base $off $u]))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold
