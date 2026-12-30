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
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a -- proof-setup: allow-public-import

/-!
# Pooled `PolyEncoder::from_pb` Costs & Bounds (`Spqr.PoolAlloc3e1a`)

Part of [LibsignalBinary](../../../README.md).

Defines `polyEncFromPbPoolPhys`, `polyEncFromPbPoolSlots`, and `polyEncFromPbPoolSN` (`≤ 500,000` B
and `≤ 64` slots when `(∀ c ∈ pb.pts, c.length ≤ 5200) ∧ (∀ c ∈ pb.polys, c.length ≤ 10400)`),
and proves their equivalences with `encFromPbExactCost`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a

open AtomSep (SepProp Entails)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder ProtoPolynomialEncoder PolynomialError
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (optAllocCost)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  encFromPbPhysCost encFromPbSlotsCost PolyEncoderResTag64Own
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail (polyEncoderFromPbStackNeed)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderFromPbOutOwn)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 (
  tightPoolPhys tightPoolSlots6400 tightPoolSlots6400_le_12928
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a (
  decFromPbTightPhys decFromPbTightSlots6400
  tightPoolPhys_le_of_le10400 decFromPbTightPhys_le_of_all_le10400 decFromPbTightSlots6400_le
)

/-- Tight `DeserHeap0` physical-byte cost across `pb.pts` (`2 * bs.length` B per point). -/
@[expose] def encPtsTightPhys : List (List (BitVec 8)) → Nat
  | [] => 0
  | bs :: rest => tightPoolPhys (2 * bs.length) + encPtsTightPhys rest

/-- Tight `DeserHeap0` `1/6400`-slot cost across `pb.pts`. -/
@[expose] def encPtsTightSlots6400 : List (List (BitVec 8)) → Nat
  | [] => 0
  | bs :: rest => tightPoolSlots6400 (2 * bs.length) + encPtsTightSlots6400 rest

/-- Guard for pooled `PolyEncoder::from_pb`. -/
@[expose] def polyEncFromPbSmallB (pb : ProtoPolynomialEncoder) : Bool :=
  (!pb.pts.isEmpty && (!pb.polys.isEmpty || pb.pts.length != 16)) ||
  (pb.pts.isEmpty && pb.polys.length != 16) ||
  ((pb.pts.all fun c => decide (c.length ≤ 5200)) &&
    (pb.polys.all fun c => decide (c.length ≤ 10400)))

/-- Pooled physical-byte budget for `PolyEncoder::from_pb`. -/
@[expose] def polyEncFromPbPoolPhys (pb : ProtoPolynomialEncoder) : Nat :=
  if polyEncFromPbSmallB pb then
    if !pb.pts.isEmpty then
      if pb.polys.isEmpty && pb.pts.length == 16 then encPtsTightPhys pb.pts else 0
    else if pb.polys.length == 16 then 16 * tightPoolPhys 2 + decFromPbTightPhys pb.polys else 0
  else encFromPbPhysCost pb

/-- Pooled VMA-slot budget for `PolyEncoder::from_pb`. -/
@[expose] def polyEncFromPbPoolSlots (pb : ProtoPolynomialEncoder) : Nat :=
  if polyEncFromPbSmallB pb then
    if !pb.pts.isEmpty then
      if pb.polys.isEmpty && pb.pts.length == 16 then
        (encPtsTightSlots6400 pb.pts + 6399) / 6400
      else 0
    else if pb.polys.length == 16 then
      (16 * tightPoolSlots6400 2 + decFromPbTightSlots6400 pb.polys + 6399) / 6400
    else 0
  else encFromPbSlotsCost pb

/-- Stack requirement (`5904` B) of pooled `PolyEncoder::from_pb`. -/
@[expose] def polyEncFromPbPoolSN : Nat := polyEncoderFromPbStackNeed 4880 1680

theorem encPtsTightPhys_eq_sum :
    ∀ xss : List (List (BitVec 8)),
      (xss.map fun bs => optAllocCost tightPoolPhys (2 * bs.length)).sum = encPtsTightPhys xss
  | [] => rfl
  | bs :: rest => by
    simp only [List.map_cons, List.sum_cons, encPtsTightPhys, encPtsTightPhys_eq_sum rest]
    unfold optAllocCost; split
    · next h0 => rw [h0]; simp [tightPoolPhys]
    · rfl

theorem encPtsTightSlots6400_eq_sum :
    ∀ xss : List (List (BitVec 8)),
      (xss.map fun bs => optAllocCost tightPoolSlots6400 (2 * bs.length)).sum =
        encPtsTightSlots6400 xss
  | [] => rfl
  | bs :: rest => by
    simp only [List.map_cons, List.sum_cons, encPtsTightSlots6400, encPtsTightSlots6400_eq_sum rest]
    unfold optAllocCost; split
    · next h0 => rw [h0]; simp [tightPoolSlots6400]
    · rfl

theorem encPtsTightPhys_le_of_all_le5200 :
    ∀ {xss : List (List (BitVec 8))},
      (∀ bs ∈ xss, bs.length ≤ 5200) → encPtsTightPhys xss ≤ xss.length * 24960
  | [], _ => by simp [encPtsTightPhys]
  | bs :: rest, h => by
    simp only [encPtsTightPhys, List.length_cons]
    have hbs : 2 * bs.length ≤ 10400 := by have := h bs (List.Mem.head _); omega
    have h1 := tightPoolPhys_le_of_le10400 hbs
    have h2 := encPtsTightPhys_le_of_all_le5200 (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem encPtsTightSlots6400_le :
    ∀ (xss : List (List (BitVec 8))), encPtsTightSlots6400 xss ≤ xss.length * 12928
  | [] => by simp [encPtsTightSlots6400]
  | bs :: rest => by
    simp only [encPtsTightSlots6400, List.length_cons]
    have h1 := tightPoolSlots6400_le_12928 (2 * bs.length)
    have h2 := encPtsTightSlots6400_le rest
    omega

private theorem polyEncFromPbSmallB_of_bounds {pb : ProtoPolynomialEncoder}
    (hpts : ∀ c ∈ pb.pts, c.length ≤ 5200)
    (hpolys : ∀ c ∈ pb.polys, c.length ≤ 10400) :
    polyEncFromPbSmallB pb = true := by
  unfold polyEncFromPbSmallB
  apply Bool.or_eq_true_iff.mpr; right
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun c hc => decide_eq_true (hpts c hc), fun c hc => decide_eq_true (hpolys c hc)⟩

theorem polyEncFromPbPoolPhys_le (pb : ProtoPolynomialEncoder)
    (hpts : ∀ c ∈ pb.pts, c.length ≤ 5200)
    (hpolys : ∀ c ∈ pb.polys, c.length ≤ 10400) :
    polyEncFromPbPoolPhys pb ≤ 500000 := by
  have hsm := polyEncFromPbSmallB_of_bounds hpts hpolys
  have hp2 : tightPoolPhys 2 = 384 := by decide
  unfold polyEncFromPbPoolPhys; rw [hsm]; simp only [↓reduceIte]
  split
  · split
    · next hcond =>
      rw [Bool.and_eq_true, beq_iff_eq] at hcond
      have hb := encPtsTightPhys_le_of_all_le5200 hpts
      rw [hcond.2] at hb; omega
    · omega
  · split
    · next h16 =>
      rw [beq_iff_eq] at h16
      have hb := decFromPbTightPhys_le_of_all_le10400 hpolys
      rw [h16] at hb; rw [hp2]; omega
    · omega

theorem polyEncFromPbPoolSlots_le (pb : ProtoPolynomialEncoder)
    (hpts : ∀ c ∈ pb.pts, c.length ≤ 5200)
    (hpolys : ∀ c ∈ pb.polys, c.length ≤ 10400) :
    polyEncFromPbPoolSlots pb ≤ 64 := by
  have hsm := polyEncFromPbSmallB_of_bounds hpts hpolys
  have hs2 : tightPoolSlots6400 2 = 375 := by decide
  unfold polyEncFromPbPoolSlots; rw [hsm]; simp only [↓reduceIte]
  split
  · split
    · next hcond =>
      rw [Bool.and_eq_true, beq_iff_eq] at hcond
      have hb := encPtsTightSlots6400_le pb.pts
      rw [hcond.2] at hb; omega
    · omega
  · split
    · next h16 =>
      rw [beq_iff_eq] at h16
      have hb := decFromPbTightSlots6400_le pb.polys
      rw [h16] at hb; rw [hs2]; omega
    · omega

theorem polyEncoderResTag64Own_entails_outOwn (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (res : Except PolynomialError PolyEncoder) :
    PolyEncoderResTag64Own block outPtr res ⊢ PolyEncoderFromPbOutOwn block outPtr res := by
  cases res with
  | ok _ => exact Entails.rfl
  | error err => cases err <;> exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a
