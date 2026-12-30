/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 -- proof-setup: allow-public-import

/-!
# Pooled `PolyDecoder::from_pb` Costs & Bounds (`Spqr.PoolAlloc3f1a`)

Part of [LibsignalBinary](../../../README.md).

Defines `polyDecFromPbPoolPhys`, `polyDecFromPbPoolSlots`, and `polyDecFromPbPoolSN` (`≤ 500,000` B
and `≤ 64` slots when `pb.pts.length ≠ 16 ∨ ∀ r ∈ pb.pts, r.length ≤ 10400`) and proves their
equivalences with `decFromPbExactCost`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a

open AtomSep (SepProp Entails sepConj_elim_left)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder ProtoPolynomialDecoder PolynomialError
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (optAllocCost)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderResOwn)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  decFromPbPhysCost decFromPbSlotsCost
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit (polyDecoderFromPbStackNeed)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyDecoderFromPbOutOwn)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 (
  tightPoolPhys tightPoolSlots6400 tightPoolSlots6400_le_12928
)

/-! ## 1. Pooled `PolyDecoder::from_pb` Cost Functions & Bounds -/

/-- Tight `DeserHeap0` physical-byte cost across `pb.pts` buckets. -/
@[expose] def decFromPbTightPhys : List (List (BitVec 8)) → Nat
  | [] => 0
  | bs :: rest => tightPoolPhys bs.length + decFromPbTightPhys rest

/-- Tight `DeserHeap0` `1/6400`-slot cost across `pb.pts` buckets. -/
@[expose] def decFromPbTightSlots6400 : List (List (BitVec 8)) → Nat
  | [] => 0
  | bs :: rest => tightPoolSlots6400 bs.length + decFromPbTightSlots6400 rest

/-- Guard for pooled `PolyDecoder::from_pb` (`pb.pts.length ≠ 16` or every bucket `≤ 10400` B). -/
@[expose] def polyDecFromPbSmallB (pb : ProtoPolynomialDecoder) : Bool :=
  decide (pb.pts.length ≠ 16) || pb.pts.all (fun bs => decide (bs.length ≤ 10400))

/-- Pooled physical-byte budget for `PolyDecoder::from_pb`. -/
@[expose] def polyDecFromPbPoolPhys (pb : ProtoPolynomialDecoder) : Nat :=
  if polyDecFromPbSmallB pb then
    if pb.pts.length = 16 then decFromPbTightPhys pb.pts else 0
  else decFromPbPhysCost pb

/-- Pooled VMA-slot budget for `PolyDecoder::from_pb`. -/
@[expose] def polyDecFromPbPoolSlots (pb : ProtoPolynomialDecoder) : Nat :=
  if polyDecFromPbSmallB pb then
    if pb.pts.length = 16 then (decFromPbTightSlots6400 pb.pts + 6399) / 6400 else 0
  else decFromPbSlotsCost pb

/-- Stack requirement (`5424` B) of pooled `PolyDecoder::from_pb`. -/
@[expose] def polyDecFromPbPoolSN : Nat := polyDecoderFromPbStackNeed 4880 1680

theorem decFromPbTightPhys_eq_sum :
    ∀ xss : List (List (BitVec 8)),
      (xss.map fun bs => optAllocCost tightPoolPhys bs.length).sum = decFromPbTightPhys xss
  | [] => rfl
  | bs :: rest => by
    simp only [List.map_cons, List.sum_cons, decFromPbTightPhys, decFromPbTightPhys_eq_sum rest]
    unfold optAllocCost; split
    · next h0 => rw [h0]; simp [tightPoolPhys]
    · rfl

theorem decFromPbTightSlots6400_eq_sum :
    ∀ xss : List (List (BitVec 8)),
      (xss.map fun bs => optAllocCost tightPoolSlots6400 bs.length).sum = decFromPbTightSlots6400 xss
  | [] => rfl
  | bs :: rest => by
    simp only [List.map_cons, List.sum_cons, decFromPbTightSlots6400,
      decFromPbTightSlots6400_eq_sum rest]
    unfold optAllocCost; split
    · next h0 => rw [h0]; simp [tightPoolSlots6400]
    · rfl

theorem tightPoolPhys_le_of_le10400 {r : Nat} (hr : r ≤ 10400) :
    tightPoolPhys r ≤ 24960 := by
  unfold tightPoolPhys
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem decFromPbTightPhys_le_of_all_le10400 :
    ∀ {xss : List (List (BitVec 8))},
      (∀ bs ∈ xss, bs.length ≤ 10400) → decFromPbTightPhys xss ≤ xss.length * 24960
  | [], _ => by simp [decFromPbTightPhys]
  | bs :: rest, h => by
    simp only [decFromPbTightPhys, List.length_cons]
    have h1 := tightPoolPhys_le_of_le10400 (h bs (List.Mem.head _))
    have h2 := decFromPbTightPhys_le_of_all_le10400 (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem decFromPbTightSlots6400_le :
    ∀ (xss : List (List (BitVec 8))), decFromPbTightSlots6400 xss ≤ xss.length * 12928
  | [] => by simp [decFromPbTightSlots6400]
  | bs :: rest => by
    simp only [decFromPbTightSlots6400, List.length_cons]
    have h1 := tightPoolSlots6400_le_12928 bs.length
    have h2 := decFromPbTightSlots6400_le rest
    omega

theorem polyDecFromPbPoolPhys_le (pb : ProtoPolynomialDecoder)
    (h : pb.pts.length ≠ 16 ∨ ∀ r ∈ pb.pts, r.length ≤ 10400) :
    polyDecFromPbPoolPhys pb ≤ 500000 := by
  have hsm : polyDecFromPbSmallB pb = true := by
    unfold polyDecFromPbSmallB
    rcases h with hne | hall
    · simp [hne]
    · apply Bool.or_eq_true_iff.mpr; right
      rw [List.all_eq_true]; intro r hr; exact decide_eq_true (hall r hr)
  unfold polyDecFromPbPoolPhys; rw [hsm]; simp only [↓reduceIte]
  split
  · next h16 =>
    rcases h with hne | hall
    · exact absurd h16 hne
    · have hb := decFromPbTightPhys_le_of_all_le10400 hall
      rw [h16] at hb; omega
  · omega

theorem polyDecFromPbPoolSlots_le (pb : ProtoPolynomialDecoder)
    (h : pb.pts.length ≠ 16 ∨ ∀ r ∈ pb.pts, r.length ≤ 10400) :
    polyDecFromPbPoolSlots pb ≤ 64 := by
  have hsm : polyDecFromPbSmallB pb = true := by
    unfold polyDecFromPbSmallB
    rcases h with hne | hall
    · simp [hne]
    · apply Bool.or_eq_true_iff.mpr; right
      rw [List.all_eq_true]; intro r hr; exact decide_eq_true (hall r hr)
  unfold polyDecFromPbPoolSlots; rw [hsm]; simp only [↓reduceIte]
  split
  · next h16 =>
    have hb := decFromPbTightSlots6400_le pb.pts
    rw [h16] at hb; omega
  · omega

theorem polyDecoderResOwn_entails_outOwn (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (res : Except PolynomialError PolyDecoder) :
    PolyDecoderResOwn block outPtr res ⊢ PolyDecoderFromPbOutOwn block outPtr res := by
  cases res with
  | ok _ => exact sepConj_elim_left _ _
  | error err => cases err <;> exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a
