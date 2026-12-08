/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.IPM
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public meta import Lean
public meta import ProofLib.VDec.V2

/-!
# Shared ProofLib V2 Helpers for `Crypto.Curve25519` (`CurveV2Defs`)

Private internal helpers shared across ProofLib V2 proofs under
`LibsignalBinary/Proofs/Crypto/Curve25519/`. Imported privately (`import`, never
`public import`) so `ProofLib.VDec.V2` and `ProofLib.IPM` never leak into spec seams.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add affine_elim sepConj_assoc)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide mask51 bias16_0 bias16_k fe51Bytes fe51ToFp length_fe51Bytes
  fe51WeakReduce fe51Quot fe51CanonFromWeak fe51CanonLimbs
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Completed51Point completed51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
)
open VerifiedLibraries.Common (fpMul fpPow natToLeBytes)

/-! ## 1. `Fe51` Spatial Layouts Matching V2 `loadPair64` / `storePair64` / `loadPairQ` -/

/-- `Fe51` laid out as 5 raw `ptsTo _ dq (leBytes64 _)` chunks with `(p + 16#64) + 8#64`
    so `wp_steps` matches `loadPair64` / `storePair64` at `p` and `p + 16#64` directly. -/
@[expose] def fe51PtsToPair64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) : SepProp :=
  ptsTo p dq (leBytes64 fe.l0) ∗
  ptsTo (p + 8#64) dq (leBytes64 fe.l1) ∗
  ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
  ptsTo ((p + 16#64) + 8#64) dq (leBytes64 fe.l3) ∗
  ptsTo (p + 32#64) dq (leBytes64 fe.l4)

theorem fe51Bytes_eq_ptsToPair64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) = fe51PtsToPair64 p dq fe := by
  have h1 : ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (leBytes64 fe.l0) ∗
       ptsTo (p + 8#64) dq (leBytes64 fe.l1 ++ leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4)) := by
    change ptsTo p dq (leBytes64 fe.l0 ++ (leBytes64 fe.l1 ++ leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4)) = _
    rw [ptsTo_append (by simp [leBytes64])]
    simp [leBytes64]
  have h2 : ptsTo (p + 8#64) dq (leBytes64 fe.l1 ++ leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4) =
      (ptsTo (p + 8#64) dq (leBytes64 fe.l1) ∗
       ptsTo (p + 16#64) dq (leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4)) := by
    change ptsTo (p + 8#64) dq (leBytes64 fe.l1 ++ (leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4)) = _
    rw [ptsTo_append (by simp [leBytes64])]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl
  have h3 : ptsTo (p + 16#64) dq (leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4) =
      (ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
       ptsTo ((p + 16#64) + 8#64) dq (leBytes64 fe.l3 ++ leBytes64 fe.l4)) := by
    change ptsTo (p + 16#64) dq (leBytes64 fe.l2 ++ (leBytes64 fe.l3 ++ leBytes64 fe.l4)) = _
    rw [ptsTo_append (by simp [leBytes64])]
    simp only [AtomSep.Pure.leBytes64_length]
  have h4 : ptsTo ((p + 16#64) + 8#64) dq (leBytes64 fe.l3 ++ leBytes64 fe.l4) =
      (ptsTo ((p + 16#64) + 8#64) dq (leBytes64 fe.l3) ∗
       ptsTo (p + 32#64) dq (leBytes64 fe.l4)) := by
    rw [ptsTo_append (by simp [leBytes64])]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl
  rw [h1, h2, h3, h4]
  rfl

theorem fe51Bytes_split_pair64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) ⊢
      ptsTo p dq (leBytes64 fe.l0) ∗
      ptsTo (p + 8#64) dq (leBytes64 fe.l1) ∗
      ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
      ptsTo ((p + 16#64) + 8#64) dq (leBytes64 fe.l3) ∗
      ptsTo (p + 32#64) dq (leBytes64 fe.l4) :=
  Entails.of_eq (fe51Bytes_eq_ptsToPair64 p dq fe)

theorem fe51Uninit40_pair64 (p : BitVec 64) :
    ptsToUninit p 40 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
  rw [show (40 : Nat) = 16 + (16 + 8) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

/-- `Fe51` laid out as two raw 128-bit `leBytes128` chunks plus limb 4 for `loadPairQ`/`storeQ`. -/
@[expose] def fe51PtsToQ (p : BitVec 64) (dq : Dfrac) (fe : Fe51) : SepProp :=
  ptsTo p dq (leBytes128 (fe.l1 ++ fe.l0)) ∗
  ptsTo (p + 16#64) dq (leBytes128 (fe.l3 ++ fe.l2)) ∗
  ptsTo (p + 32#64) dq (leBytes64 fe.l4)

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hex0 : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]
  have hex64 : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  unfold leBytes128; rw [hex0, hex64]

theorem fe51Bytes_eq_ptsToQ (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) = fe51PtsToQ p dq fe := by
  dsimp only [fe51PtsToQ, fe51Bytes]
  rw [leBytes128_append64, leBytes128_append64]
  have h1 : leBytes64 fe.l0 ++ leBytes64 fe.l1 ++ leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4 =
      (leBytes64 fe.l0 ++ leBytes64 fe.l1) ++ ((leBytes64 fe.l2 ++ leBytes64 fe.l3) ++ leBytes64 fe.l4) := by
    simp [List.append_assoc]
  have h2 : ptsTo (p + 16#64) dq ((leBytes64 fe.l2 ++ leBytes64 fe.l3) ++ leBytes64 fe.l4) =
      (ptsTo (p + 16#64) dq (leBytes64 fe.l2 ++ leBytes64 fe.l3) ∗
       ptsTo (p + 32#64) dq (leBytes64 fe.l4)) := by
    rw [ptsTo_append (by simp [leBytes64]),
        show (leBytes64 fe.l2 ++ leBytes64 fe.l3).length = 16 by simp [leBytes64]]
    simp only [BitVec.add_assoc]; rfl
  rw [h1, ptsTo_append (by simp [leBytes64]),
      show (leBytes64 fe.l0 ++ leBytes64 fe.l1).length = 16 by simp [leBytes64], h2]

theorem fe51Bytes_split_q (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) ⊢
      ptsTo p dq (leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + 16#64) dq (leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + 32#64) dq (leBytes64 fe.l4) :=
  Entails.of_eq (fe51Bytes_eq_ptsToQ p dq fe)

theorem fe51_reclaim (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 := by
  have h := ptsTo_uninit_of_full p (fe51Bytes fe)
  rwa [length_fe51Bytes] at h

theorem bupd_ptsTo_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  h ▸ ptsTo_uninit_of_full p bs

theorem fe51Bytes_eq_ptsToQ_hi (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (leBytes64 fe.l0) ∗
       ptsTo (p + 8#64) dq (leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (p + 24#64) dq (leBytes128 (fe.l4 ++ fe.l3))) := by
  dsimp only [fe51Bytes]
  rw [leBytes128_append64, leBytes128_append64]
  have h1 : leBytes64 fe.l0 ++ leBytes64 fe.l1 ++ leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4 =
      leBytes64 fe.l0 ++ ((leBytes64 fe.l1 ++ leBytes64 fe.l2) ++ (leBytes64 fe.l3 ++ leBytes64 fe.l4)) := by
    simp [List.append_assoc]
  have h2 : ptsTo (p + 8#64) dq ((leBytes64 fe.l1 ++ leBytes64 fe.l2) ++ (leBytes64 fe.l3 ++ leBytes64 fe.l4)) =
      (ptsTo (p + 8#64) dq (leBytes64 fe.l1 ++ leBytes64 fe.l2) ∗
       ptsTo (p + 24#64) dq (leBytes64 fe.l3 ++ leBytes64 fe.l4)) := by
    rw [ptsTo_append (by simp [leBytes64]),
        show (leBytes64 fe.l1 ++ leBytes64 fe.l2).length = 16 by simp [leBytes64]]
    simp only [BitVec.add_assoc]; rfl
  rw [h1, ptsTo_append (by simp [leBytes64]),
      show (leBytes64 fe.l0).length = 8 by simp [leBytes64], h2]

theorem fe51Bytes_eq_ptsToQ_mid (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
       ptsTo (p + 24#64) dq (leBytes128 (fe.l4 ++ fe.l3))) := by
  dsimp only [fe51Bytes]
  rw [leBytes128_append64, leBytes128_append64]
  have h1 : leBytes64 fe.l0 ++ leBytes64 fe.l1 ++ leBytes64 fe.l2 ++ leBytes64 fe.l3 ++ leBytes64 fe.l4 =
      (leBytes64 fe.l0 ++ leBytes64 fe.l1) ++ (leBytes64 fe.l2 ++ (leBytes64 fe.l3 ++ leBytes64 fe.l4)) := by
    simp [List.append_assoc]
  have h2 : ptsTo (p + 16#64) dq (leBytes64 fe.l2 ++ (leBytes64 fe.l3 ++ leBytes64 fe.l4)) =
      (ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
       ptsTo (p + 24#64) dq (leBytes64 fe.l3 ++ leBytes64 fe.l4)) := by
    rw [ptsTo_append (by simp [leBytes64]),
        show (leBytes64 fe.l2).length = 8 by simp [leBytes64]]
    simp only [BitVec.add_assoc]; rfl
  rw [h1, ptsTo_append (by simp [leBytes64]),
      show (leBytes64 fe.l0 ++ leBytes64 fe.l1).length = 16 by simp [leBytes64], h2]

theorem fe51Bytes_eq_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (leBytes64 fe.l0) ∗ ptsTo (p + 8#64) dq (leBytes64 fe.l1) ∗
       ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗ ptsTo (p + 24#64) dq (leBytes64 fe.l3) ∗
       ptsTo (p + 32#64) dq (leBytes64 fe.l4)) := by
  rw [fe51Bytes_eq_ptsToPair64]; dsimp only [fe51PtsToPair64]
  rw [show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]

theorem fe51_split_off (p : BitVec 64) (off : Nat) (fe : Fe51) (dq : Dfrac := .full) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (leBytes64 fe.l0) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (leBytes64 fe.l1) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (leBytes64 fe.l2) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (leBytes64 fe.l3) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (leBytes64 fe.l4) := by
  refine Entails.of_eq ?_
  rw [fe51Bytes_eq_u64x5]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fe51_join_off (p : BitVec 64) (off : Nat) (fe : Fe51) (dq : Dfrac := .full) :
    ptsTo (p + BitVec.ofNat 64 off) dq (leBytes64 fe.l0) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (leBytes64 fe.l1) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (leBytes64 fe.l2) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (leBytes64 fe.l3) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (leBytes64 fe.l4) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  refine Entails.of_eq ?_
  rw [fe51Bytes_eq_u64x5]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ab_slot_bnd {N : Nat} {base : BitVec 64} (hab : base.toNat + N ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ N := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem ptr_off_bnd {N : Nat} {ptr : BitVec 64} (hb : ptr.toNat + N ≤ 2 ^ 64)
    {off sz : Nat} (hle : off + sz ≤ N := by decide) (hsz : 0 < sz := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hlt : ptr.toNat < 2 ^ 64 := ptr.isLt
  have h1 : (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 2. Byte-Level Uninit Splitting & `ptsTo` 32-Byte Helpers -/

/-- Unfold 8 uninitialized bytes into 8 individual 1-byte `ptsToUninit` slots. -/
@[expose] def uninitBytes8 (p : BitVec 64) : SepProp :=
  ptsToUninit p 1 ∗
  ptsToUninit (p + 1#64) 1 ∗
  ptsToUninit (p + 2#64) 1 ∗
  ptsToUninit (p + 3#64) 1 ∗
  ptsToUninit (p + 4#64) 1 ∗
  ptsToUninit (p + 5#64) 1 ∗
  ptsToUninit (p + 6#64) 1 ∗
  ptsToUninit (p + 7#64) 1

theorem ptsToUninit8_eq_bytes (p : BitVec 64) :
    ptsToUninit p 8 = uninitBytes8 p := by
  dsimp only [uninitBytes8]
  rw [show (8 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

/-- Unfold 32 uninitialized bytes into 32 individual 1-byte `ptsToUninit` slots. -/
@[expose] def uninitBytes32 (p : BitVec 64) : SepProp :=
  ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
  ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗ ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 ∗
  ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 1 ∗ ptsToUninit (p + 11#64) 1 ∗
  ptsToUninit (p + 12#64) 1 ∗ ptsToUninit (p + 13#64) 1 ∗ ptsToUninit (p + 14#64) 1 ∗ ptsToUninit (p + 15#64) 1 ∗
  ptsToUninit (p + 16#64) 1 ∗ ptsToUninit (p + 17#64) 1 ∗ ptsToUninit (p + 18#64) 1 ∗ ptsToUninit (p + 19#64) 1 ∗
  ptsToUninit (p + 20#64) 1 ∗ ptsToUninit (p + 21#64) 1 ∗ ptsToUninit (p + 22#64) 1 ∗ ptsToUninit (p + 23#64) 1 ∗
  ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 1 ∗ ptsToUninit (p + 26#64) 1 ∗ ptsToUninit (p + 27#64) 1 ∗
  ptsToUninit (p + 28#64) 1 ∗ ptsToUninit (p + 29#64) 1 ∗ ptsToUninit (p + 30#64) 1 ∗ ptsToUninit (p + 31#64) 1

theorem ptsToUninit32_eq_bytes (p : BitVec 64) :
    ptsToUninit p 32 = uninitBytes32 p := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by decide)])
  rw [ptsToUninit8_eq_bytes, ptsToUninit8_eq_bytes, ptsToUninit8_eq_bytes, ptsToUninit8_eq_bytes]
  dsimp only [uninitBytes8, uninitBytes32]
  simp only [BitVec.add_assoc, sepConj_assoc]; rfl

theorem ptsToUninit32_split_bytes (p : BitVec 64) :
    ptsToUninit p 32 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
      ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗ ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 ∗
      ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 1 ∗ ptsToUninit (p + 11#64) 1 ∗
      ptsToUninit (p + 12#64) 1 ∗ ptsToUninit (p + 13#64) 1 ∗ ptsToUninit (p + 14#64) 1 ∗ ptsToUninit (p + 15#64) 1 ∗
      ptsToUninit (p + 16#64) 1 ∗ ptsToUninit (p + 17#64) 1 ∗ ptsToUninit (p + 18#64) 1 ∗ ptsToUninit (p + 19#64) 1 ∗
      ptsToUninit (p + 20#64) 1 ∗ ptsToUninit (p + 21#64) 1 ∗ ptsToUninit (p + 22#64) 1 ∗ ptsToUninit (p + 23#64) 1 ∗
      ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 1 ∗ ptsToUninit (p + 26#64) 1 ∗ ptsToUninit (p + 27#64) 1 ∗
      ptsToUninit (p + 28#64) 1 ∗ ptsToUninit (p + 29#64) 1 ∗ ptsToUninit (p + 30#64) 1 ∗ ptsToUninit (p + 31#64) 1 :=
  Entails.of_eq (ptsToUninit32_eq_bytes p)

/-- Unfold 64 uninitialized bytes into 64 individual 1-byte `ptsToUninit` slots. -/
theorem ptsToUninit64_eq_bytes (p : BitVec 64) :
    ptsToUninit p 64 = (uninitBytes32 p ∗ uninitBytes32 (p + 32#64)) := by
  have h := ptsToUninit_add (addr := p) (m := 32) (n := 32) (by decide)
  rw [h, ptsToUninit32_eq_bytes, ptsToUninit32_eq_bytes]

theorem ptsTo_cons_byte (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) (bs : List (BitVec 8))
    (h : bs.length < 2 ^ 64 - 1) :
    ptsTo p dq (b :: bs) = (ptsTo p dq [b] ∗ ptsTo (p + 1#64) dq bs) := by
  change ptsTo p dq ([b] ++ bs) = _
  rw [ptsTo_append (by simp; omega)]; rfl

theorem ptsTo_split_prefix (p : BitVec 64) (dq : Dfrac) (pref rest : List (BitVec 8))
    (h : pref.length + rest.length ≤ 2 ^ 64) :
    ptsTo p dq (pref ++ rest) =
      (ptsTo p dq pref ∗ ptsTo (p + BitVec.ofNat 64 pref.length) dq rest) :=
  ptsTo_append h

/-! ## 3. Veneer Bundle Helper from Static Call-Offset Lists -/

/-- Derive `ctx ⊢ AtomVeneersLoaded atom pl` from a call-offset list covering all
    `.call26`/`.jump26` relocations of `atom`. -/
theorem atomVeneersLoaded_of_offsets {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} (offs : List Nat)
    (hcov : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ offs)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx)
    (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (hcov r hr hk))

/-! ## 4. O(1) `CallSig.readArgs` / `readRets` Reductions (Avoids `List.finRange 8` Unfolding) -/

theorem sret1_readArgs (s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.sret 1 s f).readArgs rb = [.gpr rb.x8, .gpr rb.x0] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.sret,
    AtomSep.ABI.V2.RegLoc.gprs, show List.take 1 (List.finRange 8) = [⟨0, by decide⟩] by decide,
    List.map, AtomSep.ABI.V2.RegLoc.read]

theorem sret2_readArgs (s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.sret 2 s f).readArgs rb = [.gpr rb.x8, .gpr rb.x0, .gpr rb.x1] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.sret,
    AtomSep.ABI.V2.RegLoc.gprs,
    show List.take 2 (List.finRange 8) = [⟨0, by decide⟩, ⟨1, by decide⟩] by decide,
    List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c1_readArgs (r s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c 1 r s f).readArgs rb = [.gpr rb.x0] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs, show List.take 1 (List.finRange 8) = [⟨0, by decide⟩] by decide,
    List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c2_readArgs (r s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c 2 r s f).readArgs rb = [.gpr rb.x0, .gpr rb.x1] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs,
    show List.take 2 (List.finRange 8) = [⟨0, by decide⟩, ⟨1, by decide⟩] by decide,
    List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c3_readArgs (r s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c 3 r s f).readArgs rb = [.gpr rb.x0, .gpr rb.x1, .gpr rb.x2] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs,
    show List.take 3 (List.finRange 8) = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] by decide,
    List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c_readRets1 (n s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c n 1 s f).readRets rb = [.gpr rb.x0] := by
  simp only [AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs, show List.take 1 (List.finRange 8) = [⟨0, by decide⟩] by decide,
    List.map, AtomSep.ABI.V2.RegLoc.read]

/-! ## 5. DAG-Sharing Pure Stepping (`wp_step_dag` / `wp_steps_dag`)

`ProofLib.VDec.V2`'s built-in `wp_pure` inlines `evalPureOp` into `env` on every pure op and runs
`dsimpIrGoal` across the entire goal, causing exponential `O(2^k)` term blowup on multi-limb
carry chains (`Field51Mul`, `Field51Pow2k`, `Field51ToBytes`, `Scalar52Mul`). The helpers below
evaluate single pure ops without traversing `Δs`, and bind shared non-address 64/32-bit results
behind opaque local FVars `(v : BitVec 64) (hv : v = e)` so `dsimpIrGoal` never tree-expands them.
-/

theorem wpOps_pure_val {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {op : VDec.IR.PureOp} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} {Δp Δs}
    (v : VDec.IR.Val)
    (hv : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) allocaBase op
      (VDec.IR.envGetList env argIdxs) = v)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (v :: env) K)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.pure op argIdxs :: rest) env K) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)) (by rw [hv]; exact h)

theorem wpOps_pure_bind64 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {op : VDec.IR.PureOp} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} {Δp Δs}
    (e : BitVec 64)
    (he : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) allocaBase op
      (VDec.IR.envGetList env argIdxs) = .i64 e)
    (h : ∀ v : BitVec 64, v = e →
      AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
        (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i64 v :: env) K)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.pure op argIdxs :: rest) env K) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)) (by rw [he]; exact h e rfl)

theorem wpOps_pure_bind32 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {op : VDec.IR.PureOp} {argIdxs : List Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} {Δp Δs}
    (e : BitVec 32)
    (he : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) allocaBase op
      (VDec.IR.envGetList env argIdxs) = .i32 e)
    (h : ∀ v : BitVec 32, v = e →
      AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
        (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i32 v :: env) K)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.pure op argIdxs :: rest) env K) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)) (by rw [he]; exact h e rfl)

private meta def isConstBitVec (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOf ``BitVec.ofNat || e.isAppOf ``OfNat.ofNat

private meta def isZeroBitVec (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n == Lean.mkNatLit 0
  | (``BitVec.ofNat, #[_, n]) => n == Lean.mkNatLit 0
  | _ => false

private meta partial def getNatLitFast? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e => if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLitFast? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLitFast? (e.getArg! 1) else none

private meta partial def getNatListFast? (e : Lean.Expr) : Option (List Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match getNatLitFast? (e.getArg! 1), getNatListFast? (e.getArg! 2) with
    | some n, some r => some (n :: r)
    | _, _ => none
  else none

private meta partial def listElemsFast? (e : Lean.Expr) : Option (Array Lean.Expr) :=
  let rec go (cur : Lean.Expr) (acc : Array Lean.Expr) : Option (Array Lean.Expr) :=
    let cur := cur.cleanupAnnotations
    if cur.isAppOfArity ``List.nil 1 then some acc
    else if cur.isAppOfArity ``List.cons 3 then go (cur.getArg! 2) (acc.push (cur.getArg! 1))
    else none
  go e #[]

private meta def evalNatList? (e : Lean.Expr) : Lean.MetaM (Option (List Nat)) := do
  if let some r := getNatListFast? e then return some r
  let mut cur := e
  let mut acc : Array Nat := #[]
  while true do
    cur ← Lean.Meta.whnf cur
    match cur.getAppFnArgs with
    | (``List.nil, _) => return some acc.toList
    | (``List.cons, #[_, hd, tl]) =>
      let some n ← Lean.Meta.getNatValue? (← Lean.Meta.whnf hd) | return none
      acc := acc.push n
      cur := tl
    | _ => return none
  return none

private meta def listElems? (e : Lean.Expr) : Lean.MetaM (Option (Array Lean.Expr)) := do
  if let some r := listElemsFast? e then return some r
  let mut cur := e
  let mut acc : Array Lean.Expr := #[]
  while true do
    cur ← Lean.Meta.whnf cur
    match cur.getAppFnArgs with
    | (``List.nil, _) => return some acc
    | (``List.cons, #[_, hd, tl]) =>
      acc := acc.push hd
      cur := tl
    | _ => return none
  return none

private meta def isTrivialOrAddrPureOp (op : Lean.Expr) (argVals : Array Lean.Expr) : Bool :=
  let fn := op.getAppFn
  match fn.constName? with
  | some ``VDec.IR.PureOp.const64
  | some ``VDec.IR.PureOp.const32
  | some ``VDec.IR.PureOp.const128
  | some ``VDec.IR.PureOp.allocaAddr
  | some ``VDec.IR.PureOp.symAddr
  | some ``VDec.IR.PureOp.addFlags64
  | some ``VDec.IR.PureOp.subFlags64
  | some ``VDec.IR.PureOp.addFlags32
  | some ``VDec.IR.PureOp.subFlags32
  | some ``VDec.IR.PureOp.zext32to64
  | some ``VDec.IR.PureOp.trunc64to32 => true
  | some ``VDec.IR.PureOp.add64 =>
    -- Keep pointer + constant offset inline so `load`/`store` match addresses directly.
    argVals.any fun v =>
      match v.consumeMData.getAppFnArgs with
      | (``VDec.IR.Val.i64, #[x]) => isConstBitVec x
      | _ => false
  | some ``VDec.IR.PureOp.or64 =>
    -- Keep `0#64 ||| x` register moves inline.
    argVals.any fun v =>
      match v.consumeMData.getAppFnArgs with
      | (``VDec.IR.Val.i64, #[x]) => isZeroBitVec x
      | _ => false
  | _ => false

private meta def countUsesInTerm (K : Lean.Expr) (depth : Nat) : Lean.MetaM Nat := do
  let K := K.cleanupAnnotations
  let K ← if K.isLambda then pure K else Lean.Meta.whnf K
  match K with
  | .lam _ _ body _ =>
    match body.cleanupAnnotations.getAppFnArgs with
    | (``VDec.V2.wpTermG, #[_, _, _, _, _, _, term, _, _, _, _]) =>
      let termC := term.cleanupAnnotations
      let term ←
        match termC.getAppFnArgs with
        | (``VDec.IR.Term.jump, _) | (``VDec.IR.Term.tailCall, _)
        | (``VDec.IR.Term.ret, _) | (``VDec.IR.Term.condBr, _) => pure termC
        | _ => Lean.Meta.whnf term
      let mut uses : Nat := 0
      match term.getAppFnArgs with
      | (``VDec.IR.Term.jump, #[_, args])
      | (``VDec.IR.Term.tailCall, #[_, args])
      | (``VDec.IR.Term.ret, #[args]) =>
        if let some idxs ← evalNatList? args then
          for i in idxs do
            if i == depth then uses := uses + 2
      | (``VDec.IR.Term.condBr, #[_, _, tArgs, _, fArgs]) =>
        for aE in #[tArgs, fArgs] do
          if let some idxs ← evalNatList? aE then
            for i in idxs do
              if i == depth then uses := uses + 2
      | _ => pure ()
      return uses
    | _ => return 0
  | _ => return 0

private meta def evalNatFast? (e : Lean.Expr) : Lean.MetaM (Option Nat) := do
  if let some n := getNatLitFast? e then return some n
  Lean.Meta.getNatValue? (← Lean.Meta.whnf e)

private meta def countUsesInOps (ops K : Lean.Expr) : Lean.MetaM Nat := do
  -- Count occurrences of index `depth` (the freshly pushed value at head of `env`) in `ops` + `K`.
  let mut cur := ops
  let mut depth : Nat := 0
  let mut uses : Nat := 0
  while true do
    let curC := cur.cleanupAnnotations
    cur ← match curC.getAppFnArgs with
      | (``List.nil, _) | (``List.cons, _) => pure curC
      | _ => Lean.Meta.whnf cur
    match cur.getAppFnArgs with
    | (``List.nil, _) => break
    | (``List.cons, #[_, op, tl]) =>
      let opC := op.cleanupAnnotations
      let op ← match opC.getAppFnArgs with
        | (``VDec.IR.Op.pure, _) | (``VDec.IR.Op.load, _) | (``VDec.IR.Op.loadD, _)
        | (``VDec.IR.Op.loadQ, _) | (``VDec.IR.Op.loadPair64, _) | (``VDec.IR.Op.loadPairQ, _)
        | (``VDec.IR.Op.store, _) | (``VDec.IR.Op.storeD, _) | (``VDec.IR.Op.storeQ, _)
        | (``VDec.IR.Op.storePair64, _) | (``VDec.IR.Op.storePairQ, _)
        | (``VDec.IR.Op.call, _) => pure opC
        | _ => Lean.Meta.whnf op
      let mut pushed : Nat := 0
      match op.getAppFnArgs with
      | (``VDec.IR.Op.pure, #[_, argIdxs]) =>
        if let some idxs ← evalNatList? argIdxs then
          for i in idxs do
            if i == depth then uses := uses + 1
        pushed := 1
      | (``VDec.IR.Op.load, #[_, _, _, aIdx])
      | (``VDec.IR.Op.loadD, #[aIdx])
      | (``VDec.IR.Op.loadQ, #[aIdx]) =>
        if let some i ← evalNatFast? aIdx then
          if i == depth then uses := uses + 1
        pushed := 1
      | (``VDec.IR.Op.loadPair64, #[aIdx])
      | (``VDec.IR.Op.loadPairQ, #[aIdx]) =>
        if let some i ← evalNatFast? aIdx then
          if i == depth then uses := uses + 1
        pushed := 2
      | (``VDec.IR.Op.store, #[_, aIdx, vIdx])
      | (``VDec.IR.Op.storeD, #[aIdx, vIdx])
      | (``VDec.IR.Op.storeQ, #[aIdx, vIdx]) =>
        for idxE in #[aIdx, vIdx] do
          if let some i ← evalNatFast? idxE then
            if i == depth then uses := uses + 1
      | (``VDec.IR.Op.storePair64, #[aIdx, v1, v2])
      | (``VDec.IR.Op.storePairQ, #[aIdx, v1, v2]) =>
        for idxE in #[aIdx, v1, v2] do
          if let some i ← evalNatFast? idxE then
            if i == depth then uses := uses + 1
      | (``VDec.IR.Op.call, #[_, argIdxs, rc, vrc]) =>
        if let some idxs ← evalNatList? argIdxs then
          for i in idxs do
            if i == depth then uses := uses + 1
        let rcN := (← evalNatFast? rc).getD 0
        let vrcN := (← evalNatFast? vrc).getD 0
        pushed := rcN + vrcN
      | _ =>
        uses := uses + 2
      depth := depth + pushed
      cur := tl
    | _ =>
      uses := uses + 2
      break
  let termUses ← countUsesInTerm K depth
  return uses + termUses

private meta def freshDagNames : Lean.MetaM (Lean.Name × Lean.Name) := do
  let lctx ← Lean.getLCtx
  let mut idx : Nat := 0
  while lctx.findFromUserName? (Lean.Name.mkSimple s!"d{idx}") |>.isSome do
    idx := idx + 1
  return (Lean.Name.mkSimple s!"d{idx}", Lean.Name.mkSimple s!"hd{idx}")

theorem evalPureOp_allocaAddr_zero (symAddr : Nat → BitVec 64)
    (allocaBase : VDec.IR.AllocaId → BitVec 64)
    (id : VDec.IR.AllocaId) (off : Int) (env : List VDec.IR.Val) (h0 : BitVec.ofInt 64 off = 0#64) :
    VDec.IR.evalPureOp symAddr allocaBase (.allocaAddr id off) (VDec.IR.envGetList env []) =
      .i64 (allocaBase id) := by
  simp [VDec.IR.evalPureOp, h0]

theorem evalPureOp_allocaAddr_lit (symAddr : Nat → BitVec 64)
    (allocaBase : VDec.IR.AllocaId → BitVec 64)
    (id : VDec.IR.AllocaId) (off : Int) (k : BitVec 64) (env : List VDec.IR.Val)
    (hk : BitVec.ofInt 64 off = k) :
    VDec.IR.evalPureOp symAddr allocaBase (.allocaAddr id off) (VDec.IR.envGetList env []) =
      .i64 (allocaBase id + k) := by
  simp [VDec.IR.evalPureOp, hk]

theorem bv32_zero_add_one : (0#32 : BitVec 32) + 1#32 = 1#32 := rfl

theorem bv64_add_const_assoc (p c1 c2 c3 : BitVec 64) (h : (c1 + c2 == c3) = true) :
    (p + c1) + c2 = p + c3 := by
  rw [BitVec.add_assoc, beq_iff_eq.mp h]

theorem bv64_add_const_zero (p c1 c2 : BitVec 64) (h : (c1 + c2 == 0#64) = true) :
    (p + c1) + c2 = p := by
  rw [BitVec.add_assoc, beq_iff_eq.mp h, BitVec.add_zero]

private meta partial def natOfFast? (x : Lean.Expr) : Option Nat :=
  match x.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | y =>
    if y.isConstOf ``Nat.zero then some 0
    else if y.isAppOfArity ``Nat.succ 1 then (natOfFast? y.appArg!).map (· + 1)
    else if y.isAppOfArity ``OfNat.ofNat 3 then natOfFast? (y.getArg! 1) else none

private meta def getBv64Lit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if (e.isAppOfArity ``BitVec.ofNat 2 && natOfFast? (e.getArg! 0) == some 64) ||
      e.isAppOfArity ``OfNat.ofNat 3 then
    (natOfFast? (e.getArg! 1)).map (· % (2 ^ 64))
  else none

private meta def evalIntLit? (e : Lean.Expr) : Lean.MetaM (Option Int) := do
  let e ← Lean.Meta.whnf e
  if let some n := e.rawNatLit? then
    return some (Int.ofNat n)
  match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) =>
    let n ← Lean.Meta.whnf n
    return n.rawNatLit?.map Int.ofNat
  | (``Int.negSucc, #[n]) =>
    let n ← Lean.Meta.whnf n
    return n.rawNatLit?.map Int.negSucc
  | _ => return none

private meta def reduceSinglePureVal (symAddr allocaBase op argIdxs env : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) := do
  if let (``VDec.IR.PureOp.allocaAddr, #[id, off]) := op.getAppFnArgs then
    if let some z ← evalIntLit? off then
      let argIdxs' ← Lean.Meta.whnf argIdxs
      if argIdxs'.isAppOf ``List.nil then
        let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
        let lhsOfInt := Lean.mkApp2 (Lean.mkConst ``BitVec.ofInt) (Lean.mkNatLit 64) off
        if z == 0 then
          let rhs := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) (Lean.mkApp allocaBase id)
          let h0 ← Lean.Meta.mkEqRefl lhsOfInt
          let proof := Lean.mkAppN (Lean.mkConst ``evalPureOp_allocaAddr_zero)
            #[symAddr, allocaBase, id, off, env, h0]
          return (rhs, proof)
        else if z > 0 then
          let n := z.toNat
          let k := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit n)
          let addInst := Lean.mkApp (Lean.mkConst ``BitVec.instAdd) (Lean.mkNatLit 64)
          let hAddInst := Lean.mkApp2 (Lean.mkConst ``instHAdd [0]) bv64 addInst
          let addr := Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0])
            #[bv64, bv64, bv64, hAddInst, Lean.mkApp allocaBase id, k]
          let rhs := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) addr
          let hk ← Lean.Meta.mkEqRefl k
          let proof := Lean.mkAppN (Lean.mkConst ``evalPureOp_allocaAddr_lit)
            #[symAddr, allocaBase, id, off, k, env, hk]
          return (rhs, proof)
  let valTy := Lean.mkConst ``VDec.IR.Val
  let argListE ← match ← evalNatList? argIdxs, ← listElems? env with
    | some idxs, some envArr =>
      if idxs.all (· < envArr.size) then
        pure ((idxs.map fun i => envArr[i]!).foldr
          (fun v acc => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy v acc)
          (Lean.mkApp (Lean.mkConst ``List.nil [0]) valTy))
      else
        pure (Lean.mkApp2 (Lean.mkConst ``VDec.IR.envGetList) env argIdxs)
    | _, _ =>
      pure (Lean.mkApp2 (Lean.mkConst ``VDec.IR.envGetList) env argIdxs)
  let raw := Lean.mkApp4 (Lean.mkConst ``VDec.IR.evalPureOp) symAddr allocaBase op argListE
  let mut thms : Lean.Meta.SimpTheorems := {}
  for c in #[``VDec.IR.evalPureOp, ``VDec.IR.envGetList, ``VDec.IR.envGet,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.asFlags, ``VDec.IR.Val.as128,
      ``List.map, ``List.getD, ``Option.getD] do
    if (← Lean.getEnv).contains c then
      thms ← thms.addDeclToUnfold c
  for c in #[``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
      ``BitVec.zero_or, ``BitVec.or_zero, ``BitVec.add_zero, ``BitVec.zero_add,
      ``bv32_zero_add_one] do
    if (← Lean.getEnv).contains c then
      thms ← thms.addConst c
  let sctx ← Lean.Meta.Simp.mkContext
    (config := { zeta := false, zetaDelta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms])
  let (res, _) ← Lean.Meta.simp raw sctx
  let proof ← match res.proof? with
    | some p => pure p
    | none => Lean.Meta.mkEqRefl raw
  -- Fold `(p + c1) + c2` → `p + c3` (or `p` when `c1 + c2 = 0`) for `fp`-/`alloca`-relative offsets.
  if let (``VDec.IR.Val.i64, #[sumE]) := res.expr.cleanupAnnotations.getAppFnArgs then
    if sumE.cleanupAnnotations.isAppOfArity ``HAdd.hAdd 6 then
      let lhs := sumE.cleanupAnnotations.getArg! 4
      let c2 := sumE.cleanupAnnotations.getArg! 5
      if let some n2 := getBv64Lit? c2 then
        if lhs.cleanupAnnotations.isAppOfArity ``HAdd.hAdd 6 then
          let p := lhs.cleanupAnnotations.getArg! 4
          let c1 := lhs.cleanupAnnotations.getArg! 5
          if let some n1 := getBv64Lit? c1 then
            let n3 := (n1 + n2) % (2 ^ 64)
            let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
            let trueRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1])
              (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
            let (newAddr, hFold) ←
              if n3 == 0 then
                pure (p, Lean.mkApp4 (Lean.mkConst ``bv64_add_const_zero) p c1 c2 trueRefl)
              else
                let c3 := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit n3)
                let addInst := Lean.mkApp (Lean.mkConst ``BitVec.instAdd) (Lean.mkNatLit 64)
                let hAddInst := Lean.mkApp2 (Lean.mkConst ``instHAdd [0]) bv64 addInst
                let addr := Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0])
                  #[bv64, bv64, bv64, hAddInst, p, c3]
                pure (addr, Lean.mkApp5 (Lean.mkConst ``bv64_add_const_assoc) p c1 c2 c3 trueRefl)
            let newRes := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) newAddr
            let hVal := Lean.mkAppN (Lean.mkConst ``congrArg [1, 1])
              #[bv64, Lean.mkConst ``VDec.IR.Val, sumE, newAddr,
                Lean.mkConst ``VDec.IR.Val.i64, hFold]
            let hTrans ← Lean.Meta.mkEqTrans proof hVal
            return (newRes, hTrans)
  return (res.expr, proof)

/-- Step one IR op, binding multi-use pure 64/32-bit results behind opaque local FVars `(v, hv)`
    to prevent exponential DAG tree-expansion during `wp_steps`. -/
elab "wp_step_dag" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let nextGoals? : Option (List Lean.MVarId) ← g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? ty | return none
    let Q ← Lean.Meta.whnfR Q
    match Q.getAppFnArgs with
    | (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) =>
      if !arch.isConstOf ``VDec.V2.arm64V2Arch then return none
      let ops ← Lean.Meta.whnf ops
      match ops.getAppFnArgs with
      | (``List.cons, #[_, hd, rest]) =>
        let hd ← Lean.Meta.whnf hd
        match hd.getAppFnArgs with
        | (``VDec.IR.Op.pure, #[op, argIdxs]) =>
          let op ← Lean.Meta.whnf op
          let envArr := (← listElems? env).getD #[]
          let idxs := (← evalNatList? argIdxs).getD []
          let argVals := idxs.toArray.map fun i => envArr.getD i (Lean.mkConst ``VDec.IR.Val.i64)
          let symAddr := Lean.mkApp3 (Lean.mkConst ``VDec.V2.V2Arch.symAddr)
            (Lean.mkConst ``AtomSep.SepProp) arch cfg
          let (reduced, hEq) ← reduceSinglePureVal symAddr allocaBase op argIdxs env
          let trivial := isTrivialOrAddrPureOp op argVals
          let uses ← if trivial then pure 0 else countUsesInOps rest K
          let isCarryOp := match op.getAppFn.constName? with
            | some ``VDec.IR.PureOp.adc64
            | some ``VDec.IR.PureOp.csinc64
            | some ``VDec.IR.PureOp.extr64
            | some ``VDec.IR.PureOp.umaddl
            | some ``VDec.IR.PureOp.madd64 => true
            | _ => false
          let mkWp (newVal : Lean.Expr) : Lean.Expr :=
            let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0])
              (Lean.mkConst ``VDec.IR.Val) newVal env
            let newQ := Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG)
              #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, allocaBase, rest, newEnv, K]
            Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
              #[Lean.mkConst ``AtomSep.SepProp,
                Lean.mkApp2 (Lean.mkConst ``VDec.V2.V2Arch.logic) (Lean.mkConst ``AtomSep.SepProp) arch,
                Δp, Δs, newQ]
          if !trivial && (uses >= 2 || isCarryOp) then
            let (vNm, hvNm) ← freshDagNames
            match reduced.consumeMData.getAppFnArgs with
            | (``VDec.IR.Val.i64, #[e]) =>
              let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
              let subTy ← Lean.Meta.withLocalDeclD vNm bv64 fun v => do
                let eqTy ← Lean.Meta.mkEq v e
                Lean.Meta.withLocalDeclD hvNm eqTy fun hv => do
                  let body := mkWp (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) v)
                  Lean.Meta.mkForallFVars #[v, hv] body
              let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
              let proof := Lean.mkAppN (Lean.mkConst ``wpOps_pure_bind64)
                #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, e, hEq, sub]
              g.assign proof
              let (_, sub') ← sub.mvarId!.introN 2 [vNm, hvNm]
              return some [sub']
            | (``VDec.IR.Val.i32, #[e]) =>
              let bv32 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
              let subTy ← Lean.Meta.withLocalDeclD vNm bv32 fun v => do
                let eqTy ← Lean.Meta.mkEq v e
                Lean.Meta.withLocalDeclD hvNm eqTy fun hv => do
                  let body := mkWp (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i32) v)
                  Lean.Meta.mkForallFVars #[v, hv] body
              let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
              let proof := Lean.mkAppN (Lean.mkConst ``wpOps_pure_bind32)
                #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, e, hEq, sub]
              g.assign proof
              let (_, sub') ← sub.mvarId!.introN 2 [vNm, hvNm]
              return some [sub']
            | _ => pure ()
          let subTy := mkWp reduced
          let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
          let proof := Lean.mkAppN (Lean.mkConst ``wpOps_pure_val)
            #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, reduced, hEq, sub]
          g.assign proof
          return some [sub.mvarId!]
        | _ => return none
      | _ => return none
    | _ => return none
  match nextGoals? with
  | some gs => Lean.Elab.Tactic.replaceMainGoal gs
  | none => Lean.Elab.Tactic.evalTactic (← `(tactic| wp_step))

/-- Repeatedly run `wp_step_dag` until hitting a call or block terminator. -/
elab "wp_steps_dag" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| repeat wp_step_dag))

/-! ## 6. Shared V2 Callee Contracts & O(1) Call Wrappers -/

open AtomSep.ABI.V2 (CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq)

/-- V2 `CallSpec` for `subtle::black_box::<u8>(x: u8) -> u8`. -/
abbrev subtleBlackBoxU8CallSpec : CallSpec :=
  CallSpec.fn1 (stackNeed := 16)
    (pre := fun _ => emp)
    (post := fun x0 ret => ⌜ret = (x0.truncate 8).zeroExtend 64⌝)

/-- Lift an `AbiCallOk` for `subtleBlackBoxU8Spec` to V2 `FnSpecAt`. -/
theorem subtleBlackBoxU8_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (hbb : AtomSep.AbiCallOk onExit addr ctx
      LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base.subtleBlackBoxU8Spec) :
    ctx ⊢ FnSpecAt onExit addr subtleBlackBoxU8CallSpec := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => AtomSep.Entails.rfl) (fun _ _ _ => ?_) hbb
  dsimp only [LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base.subtleBlackBoxU8Spec,
    subtleBlackBoxU8CallSpec, CallSpec.fn1]
  rw [c1_readArgs, c_readRets1]
  exact AtomSep.Entails.rfl

/-- O(1) V2 call wrapper for `subtle::black_box::<u8>` (avoids per-call `wp_call` overhead). -/
theorem wpOps_call_bb {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {fnAddr : BitVec 64}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 1 1 subtleBlackBoxU8CallSpec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit fnAddr subtleBlackBoxU8CallSpec ∗
     VDec.V2.wpOps onExit cfg allocaBase rest
       (.i64 (((VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.truncate 8).zeroExtend 64) :: env) K) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0] 1 0 :: rest) env K := by
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_1 subtleBlackBoxU8CallSpec hchk)
  rw [haddr]
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, subtleBlackBoxU8CallSpec, CallSpec.fn1,
    CallSpec.a64, CallSpec.listGetD]
  iStart as [#hfn hwp]
  iSplitL []; · iExact hfn
  iSplitL []; · iPureIntro
  iIntros r %hr
  dsimp only [AtomSep.ABI.V2.AbiVal.as64] at hr
  rw [hr]; iExact hwp

/-- V2 `CallSpec` for `<&FieldElement51 as Mul>::mul(out_x8, a_x0, b_x1)`. -/
abbrev fe51MulCallSpec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : CallSpec :=
  CallSpec.sret2 (stackNeed := 224)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = ptrA ∧ x1 = ptrB ∧
        Fe51Wide a ∧ Fe51Wide b ∧
        outPtr.toNat + 40 ≤ 2 ^ 64 ∧ ptrA.toNat + 40 ≤ 2 ^ 64 ∧ ptrB.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo outPtr .full (fe51Bytes out)) ∗
      ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b))

theorem fe51Mul_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr ptrA ptrB : BitVec 64} {dqA dqB : Dfrac} {a b : Fe51}
    (hmul : AtomSep.AbiCallOk onExit addr ctx (fe51MulSpec outPtr ptrA ptrB dqA dqB a b)) :
    ctx ⊢ FnSpecAt onExit addr (fe51MulCallSpec outPtr ptrA ptrB dqA dqB a b) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl) hmul
  dsimp only [fe51MulSpec, fe51MulCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]
  exact AtomSep.Entails.rfl

/-- O(1) V2 call wrapper for `FieldElement51::mul` directly from an `AbiCallOk` hypothesis. -/
theorem wpOps_call_fe51Mul {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 i2 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqA dqB : Dfrac) {a b : Fe51}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 224 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hmul : ∀ dst pA pB dA dB x y, AtomSep.AbiCallOk onExit fnAddr ctx (fe51MulSpec dst pA pB dA dB x y))
    (ha : Fe51Wide a) (hb : Fe51Wide b) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 40 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 40 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64.toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 40 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqA (fe51Bytes a) ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64 dqB (fe51Bytes b) ∗
     (∀ₛ out : Fe51, ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (fe51Bytes out) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqA (fe51Bytes a) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64 dqB (fe51Bytes b) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let ptrA := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  let ptrB := (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51MulCallSpec outPtr ptrA ptrB dqA dqB a b) hchk)
  rw [haddr]
  iStart as [%hbnd [#hctx [hoPts [hA [hB hK]]]]]
  iDestruct (fe51Mul_fnSpecAt (hmul outPtr ptrA ptrB dqA dqB a b)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51MulCallSpec, CallSpec.sret2,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hA hB]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, ha, hb, hbnd.1, hbnd.2.1, hbnd.2.2⟩
    iFrame
  · iIntros [⟨out, [%hp hout]⟩ [hA hB]]
    iSpecialize hK with out
    iApply hK; iSplitL []; · iPureIntro; exact hp
    iFrame

/-- V2 `CallSpec` for `FieldElement51::pow2k(out_x8, in_x0, k_w1)`. -/
abbrev fe51Pow2kCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) : CallSpec :=
  CallSpec.sret2 (stackNeed := 96)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ x1.truncate 32 = BitVec.ofNat 32 k ∧
        0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧
        outPtr.toNat + 40 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
        ptsTo outPtr .full (fe51Bytes out)) ∗
      ptsTo inPtr dqIn (fe51Bytes fe))

theorem fe51Pow2k_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr inPtr : BitVec 64} {dqIn : Dfrac} {fe : Fe51} {k : Nat}
    (hpow : AtomSep.AbiCallOk onExit addr ctx (fe51Pow2kSpec outPtr inPtr dqIn fe k)) :
    ctx ⊢ FnSpecAt onExit addr (fe51Pow2kCallSpec outPtr inPtr dqIn fe k) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl) hpow
  dsimp only [fe51Pow2kSpec, fe51Pow2kCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]
  exact AtomSep.Entails.rfl

/-- O(1) V2 call wrapper for `FieldElement51::pow2k` directly from an `AbiCallOk` hypothesis. -/
theorem wpOps_call_fe51Pow2k {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 i2 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqIn : Dfrac) {fe : Fe51} (k : Nat)
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 96 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hpow : ∀ dst src dq x n, AtomSep.AbiCallOk onExit fnAddr ctx (fe51Pow2kSpec dst src dq x n))
    (hfe : Fe51Wide fe)
    (hk0 : 0 < k := by decide) (hk1 : k < 2 ^ 32 := by decide) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64.truncate 32 = BitVec.ofNat 32 k ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 40 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 40 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) ∗
     (∀ₛ out : Fe51, ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (fe51Bytes out) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let inPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51Pow2kCallSpec outPtr inPtr dqIn fe k) hchk)
  rw [haddr]
  iStart as [%hp [#hctx [hoPts [hIn hK]]]]
  iDestruct (fe51Pow2k_fnSpecAt (hpow outPtr inPtr dqIn fe k)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51Pow2kCallSpec, CallSpec.sret2,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hp.1, hk0, hk1, hfe, hp.2.1, hp.2.2⟩
    iFrame
  · iIntros [⟨out, [%houtp hout]⟩ hIn]
    iSpecialize hK with out
    iApply hK; iSplitL []; · iPureIntro; exact houtp
    iFrame

/-- V2 `CallSpec` for `FieldElement51::pow22501(out_x0, in_x1)`. -/
abbrev fe51Pow22501CallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 1040)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = inPtr ∧ Fe51Wide fe ∧
        outPtr.toNat + 80 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ =>
      (AtomSep.sepExists fun t19 : Fe51 => AtomSep.sepExists fun t3 : Fe51 =>
        ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧
          fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
          fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
        ptsTo outPtr .full (fe51Bytes t19) ∗
        ptsTo (outPtr + 40#64) .full (fe51Bytes t3)) ∗
      ptsTo inPtr dqIn (fe51Bytes fe))

theorem fe51Pow22501_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr inPtr : BitVec 64} {dqIn : Dfrac} {fe : Fe51}
    (hpow : AtomSep.AbiCallOk onExit addr ctx (fe51Pow22501Spec outPtr inPtr dqIn fe)) :
    ctx ⊢ FnSpecAt onExit addr (fe51Pow22501CallSpec outPtr inPtr dqIn fe) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl) hpow
  dsimp only [fe51Pow22501Spec, fe51Pow22501CallSpec, CallSpec.fn2_void]
  rw [c2_readArgs]
  exact AtomSep.Entails.rfl

/-- O(1) V2 call wrapper for `FieldElement51::pow22501` directly from an `AbiCallOk` hypothesis. -/
theorem wpOps_call_fe51Pow22501 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqIn : Dfrac) {fe : Fe51}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 0 (AtomSep.ABI.V2.CallSig.c 2 0 1040 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hpow : ∀ dst src dq x, AtomSep.AbiCallOk onExit fnAddr ctx (fe51Pow22501Spec dst src dq x))
    (hfe : Fe51Wide fe) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 80 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 80 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) ∗
     (∀ₛ t19 t3 : Fe51,
       ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧
         fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
         fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (fe51Bytes t19) -∗
       ptsTo ((VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 + 40#64) .full (fe51Bytes t3) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let inPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51Pow22501CallSpec outPtr inPtr dqIn fe) hchk)
  rw [haddr]
  iStart as [%hbnd [#hctx [hoPts [hIn hK]]]]
  iDestruct (fe51Pow22501_fnSpecAt (hpow outPtr inPtr dqIn fe)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51Pow22501CallSpec, CallSpec.fn2_void,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hfe, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros [⟨t19, ⟨t3, [%hp [ht19 ht3]]⟩⟩ hIn]
    iSpecialize hK with t19 t3
    iApply hK; iSplitL []; · iPureIntro; exact hp
    iFrame

/-- V2 `CallSpec` for `FieldElement51::to_bytes(out_x8, in_x0)`. -/
abbrev fe51ToBytesCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : CallSpec :=
  CallSpec.sret1 (stackNeed := 0)
    (pre := fun sret x0 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ Fe51Wide fe ∧
        outPtr.toNat + 32 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ =>
      ptsTo outPtr .full (natToLeBytes 32 (fe51ToFp fe)) ∗ ptsTo inPtr dqIn (fe51Bytes fe))

theorem fe51ToBytes_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr inPtr : BitVec 64} {dqIn : Dfrac} {fe : Fe51}
    (htb : AtomSep.AbiCallOk onExit addr ctx (fe51ToBytesSpec outPtr inPtr dqIn fe)) :
    ctx ⊢ FnSpecAt onExit addr (fe51ToBytesCallSpec outPtr inPtr dqIn fe) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl) htb
  dsimp only [fe51ToBytesSpec, fe51ToBytesCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]
  exact AtomSep.Entails.rfl

/-- O(1) V2 call wrapper for `FieldElement51::to_bytes` directly from an `AbiCallOk` hypothesis. -/
theorem wpOps_call_fe51ToBytes {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqIn : Dfrac) {fe : Fe51}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 0 (AtomSep.ABI.V2.CallSig.sret 1 0 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (htb : ∀ dst src dq x, AtomSep.AbiCallOk onExit fnAddr ctx (fe51ToBytesSpec dst src dq x))
    (hfe : Fe51Wide fe) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 32 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 32 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) ∗
     (ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (natToLeBytes 32 (fe51ToFp fe)) -∗
      ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let inPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51ToBytesCallSpec outPtr inPtr dqIn fe) hchk)
  rw [haddr]
  iStart as [%hbnd [#hctx [hoPts [hIn hK]]]]
  iDestruct (fe51ToBytes_fnSpecAt (htb outPtr inPtr dqIn fe)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51ToBytesCallSpec, CallSpec.sret1,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hfe, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros [hout hIn]
    iApply hK; iFrame

/-- V2 `CallSpec` for `subtle::<[u8] as ConstantTimeEq>::ct_eq` on 32-byte buffers. -/
abbrev subtleCtEq32CallSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2 (stackNeed := 64)
    (pre := fun x0 x1 =>
      ⌜x0 = ptrA ∧ x1 = ptrB ∧ bsA.length = 32 ∧ bsB.length = 32 ∧
        ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
    (post := fun _ _ ret =>
      ⌜ret = if bsA == bsB then 1#64 else 0#64⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)

theorem subtleCtEq32_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {ptrA ptrB : BitVec 64} {dqA dqB : Dfrac} {bsA bsB : List (BitVec 8)}
    (hct : AtomSep.AbiCallOk onExit addr ctx (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB)) :
    ctx ⊢ FnSpecAt onExit addr (subtleCtEq32CallSpec ptrA ptrB dqA dqB bsA bsB) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => ?_) hct
  · dsimp only [subtleCtEq32Spec, subtleCtEq32CallSpec, CallSpec.fn2]
    rw [c2_readArgs]; exact AtomSep.Entails.rfl
  · dsimp only [subtleCtEq32Spec, subtleCtEq32CallSpec, CallSpec.fn2]
    rw [c_readRets1]; exact AtomSep.Entails.rfl

/-- O(1) V2 call wrapper for 32-byte `subtle::ct_eq` directly from an `AbiCallOk` hypothesis. -/
theorem wpOps_call_subtleCtEq32 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqA dqB : Dfrac) {bsA bsB : List (BitVec 8)}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 1 (AtomSep.ABI.V2.CallSig.c 2 1 64 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hct : ∀ pA pB dA dB x y, AtomSep.AbiCallOk onExit fnAddr ctx (subtleCtEq32Spec pA pB dA dB x y))
    (hla : bsA.length = 32) (hlb : bsB.length = 32) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 32 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 32 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 dqA bsA ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqB bsB ∗
     (ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 dqA bsA -∗
      ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqB bsB -∗
       VDec.V2.wpOps onExit cfg allocaBase rest
         (.i64 (if bsA == bsB then 1#64 else 0#64) :: env) K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 1 0 :: rest) env K := by
  let ptrA := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let ptrB := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_1 (subtleCtEq32CallSpec ptrA ptrB dqA dqB bsA bsB) hchk)
  rw [haddr]
  iStart as [%hbnd [#hctx [hA [hB hK]]]]
  iDestruct (subtleCtEq32_fnSpecAt (hct ptrA ptrB dqA dqB bsA bsB)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, subtleCtEq32CallSpec, CallSpec.fn2,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hA hB]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hla, hlb, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros r [%hr [hA hB]]
    dsimp only [AtomSep.ABI.V2.AbiVal.as64] at hr
    rw [hr]
    iApply hK; iFrame

/-! ## 7. O(1) Block Entry, Fast Jump, & Zero-`simp` Big-Int Pure Binder -/

theorem wpBlock_enter_env {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp} {bid : VDec.IR.BlockId}
    {args env : List VDec.IR.Val} {b : VDec.IR.BasicBlock} {Δp Δs}
    (hb : fn.blocks[bid]? = some b) (henv : args.reverse = env)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase b.ops env (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg
          (fun nextBid nextArgs => VDec.V2.wpBlock onExit cfg fn allocaBase post nextBid nextArgs tailPost)
          post b.term env' fn.allocas allocaBase tailPost))) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpBlockG VDec.V2.arm64V2Arch onExit cfg fn allocaBase post bid args tailPost) := by
  subst henv
  exact AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpBlockG_step (A := VDec.V2.arm64V2Arch) hb) h

theorem wpOps_jump_env {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp} {nextBid : VDec.IR.BlockId}
    {argIdxs : List Nat} {env nextArgs : List VDec.IR.Val} {Δp Δs}
    (hargs : VDec.IR.envGetList env argIdxs = nextArgs)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpBlockG VDec.V2.arm64V2Arch onExit cfg fn allocaBase post nextBid nextArgs tailPost)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase [] env (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg
          (fun nb na => VDec.V2.wpBlock onExit cfg fn allocaBase post nb na tailPost)
          post (.jump nextBid argIdxs) env' fn.allocas allocaBase tailPost)) := by
  subst hargs
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch)) ?_
  exact AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpTermG_jump (A := VDec.V2.arm64V2Arch)) h

theorem ubfm64_20_51_eq (x : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x 20 51 = (x >>> 20) &&& 0xffff_ffff#64 := by
  have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  have h2 : (51 : Nat) ≥ 20 := by decide
  simp [Arm64.evalBitfield, h1, h2]

theorem eq_i64_of_eq {a b : BitVec 64} (h : a = b) : VDec.IR.Val.i64 a = VDec.IR.Val.i64 b :=
  congrArg VDec.IR.Val.i64 h
theorem eq_i32_of_eq {a b : BitVec 32} (h : a = b) : VDec.IR.Val.i32 a = VDec.IR.Val.i32 b :=
  congrArg VDec.IR.Val.i32 h
theorem bv64_zero_or (x : BitVec 64) : 0#64 ||| x = x := BitVec.zero_or
theorem bv64_and_lit (a b c : BitVec 64) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
theorem bv64_or_lit (a b c : BitVec 64) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
theorem bv32_and_lit (a b c : BitVec 32) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
theorem bv32_or_lit (a b c : BitVec 32) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
theorem bv_zext32_lit (a : BitVec 32) (c : BitVec 64)
    (h : (a.zeroExtend 64 == c) = true) : a.zeroExtend 64 = c := beq_iff_eq.mp h

private meta def getBvLitFast? (w : Nat) (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if (e.isAppOfArity ``BitVec.ofNat 2 && getNatLitFast? (e.getArg! 0) == some w) ||
      e.isAppOfArity ``OfNat.ofNat 3 then
    (getNatLitFast? (e.getArg! 1)).map (· % (2 ^ w))
  else none

private meta partial def flattenValList (e : Lean.Expr) : List Lean.Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.cons 3 then e.getArg! 1 :: flattenValList (e.getArg! 2)
  else if e.isAppOfArity ``List.reverse 2 then (flattenValList (e.getArg! 1)).reverse else []

private meta partial def unfoldLetsFast (e : Lean.Expr) : Lean.Expr :=
  match e.cleanupAnnotations with
  | .letE _ _ v b _ => unfoldLetsFast (b.instantiate1 (unfoldLetsFast v))
  | .app f a => .app (unfoldLetsFast f) (unfoldLetsFast a)
  | e => e

private meta def mkBvFast (w n : Nat) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)

private meta def mkReflFast (ty e : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) ty e

private meta def mkTrueReflFast : Lean.Expr :=
  mkReflFast (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)

/-- Enter a `wpBlockG` goal directly into `wpOpsG` for named `BasicBlock` constant `blkId`
    without running `dsimpIrGoal` across the block's op list (O(1) even for 250-op blocks). -/
elab "v2_enter_blk " blkId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? ty
    | throwError "v2_enter_blk: expected EnvsEntails goal"
  let Q ← Lean.Meta.whnfR Q
  let (``VDec.V2.wpBlockG, #[_, arch, onExit, cfg, fn, allocaBase, post, bid, args, tailPost]) := Q.getAppFnArgs
    | throwError "v2_enter_blk: expected wpBlockG goal, got {Q}"
  if !arch.isConstOf ``VDec.V2.arm64V2Arch then
    throwError "v2_enter_blk: expected arm64V2Arch"
  let valTy := Lean.mkConst ``VDec.IR.Val
  let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) valTy
  let envE := (flattenValList args).reverse.foldr
    (fun v acc => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy v acc)
    (Lean.mkApp (Lean.mkConst ``List.nil [0]) valTy)
  let blkConst := Lean.mkConst (← Lean.resolveGlobalConstNoOverload blkId)
  let blkVal := unfoldLetsFast (← Lean.getConstInfo blkConst.constName!).value!
  let bOps := blkVal.getArg! 1
  let bTerm := blkVal.getArg! 2
  let onJ ← Lean.Meta.withLocalDeclD `nextBid (Lean.mkConst ``VDec.IR.BlockId) fun nextBid =>
    Lean.Meta.withLocalDeclD `nextArgs listValTy fun nextArgs =>
      Lean.Meta.mkLambdaFVars #[nextBid, nextArgs]
        (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpBlock)
          #[onExit, cfg, fn, allocaBase, post, nextBid, nextArgs, tailPost])
  let fnAllocas := Lean.mkApp (Lean.mkConst ``VDec.IR.IRFn.allocas) fn
  let K ← Lean.Meta.withLocalDeclD `env' listValTy fun env' =>
    Lean.Meta.mkLambdaFVars #[env']
      (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpTermG)
        #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, onJ, post, bTerm, env', fnAllocas, allocaBase, tailPost])
  let newQ := Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG)
    #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, allocaBase, bOps, envE, K]
  let subTy := Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
    #[Lean.mkConst ``AtomSep.SepProp,
      Lean.mkApp2 (Lean.mkConst ``VDec.V2.V2Arch.logic) (Lean.mkConst ``AtomSep.SepProp) arch,
      Δp, Δs, newQ]
  let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
  let hb := mkReflFast (Lean.mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``VDec.IR.BasicBlock))
    (Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``VDec.IR.BasicBlock) blkConst)
  let henv := mkReflFast listValTy envE
  g.assign (Lean.mkAppN (Lean.mkConst ``wpBlock_enter_env)
    #[onExit, cfg, fn, allocaBase, post, tailPost, bid, args, envE, blkConst, Δp, Δs, hb, henv, sub])
  Lean.Elab.Tactic.setGoals [sub.mvarId!]

/-- Close an empty `wpOpsG []` followed by `.jump nextBid argIdxs` into `wpBlockG`, computing
    `envGetList env argIdxs` syntactically without calling `dsimpIrGoal` (O(1) for 37-param jumps). -/
elab "v2_jump_fast" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? ty
    | throwError "v2_jump_fast: expected EnvsEntails goal"
  let Q ← Lean.Meta.whnfR Q
  let (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) := Q.getAppFnArgs
    | throwError "v2_jump_fast: expected wpOpsG goal, got {Q}"
  if !(ops.cleanupAnnotations.isAppOfArity ``List.nil 1) then
    throwError "v2_jump_fast: expected empty ops list"
  let .lam _ _ kBody _ := K.cleanupAnnotations
    | throwError "v2_jump_fast: expected lambda continuation"
  let (``VDec.V2.wpTermG, #[_, _, _, _, onJ, post, term, _, _, _, tailPost]) := kBody.getAppFnArgs
    | throwError "v2_jump_fast: expected wpTermG inside continuation"
  let (``VDec.IR.Term.jump, #[nextBid, argIdxs]) := term.cleanupAnnotations.getAppFnArgs
    | throwError "v2_jump_fast: expected Term.jump, got {term}"
  let .lam _ _ (.lam _ _ jBody _) _ := onJ.cleanupAnnotations
    | throwError "v2_jump_fast: expected wpBlock lambda in onJ"
  let fn :=
    match jBody.cleanupAnnotations.getAppFnArgs with
    | (``VDec.V2.wpBlock, #[_, _, fn, _, _, _, _, _]) => fn
    | (``VDec.V2.wpBlockG, #[_, _, _, _, fn, _, _, _, _, _]) => fn
    | _ => jBody
  let some idxs := getNatListFast? argIdxs
    | throwError "v2_jump_fast: non-literal jump arg indices"
  let envList := flattenValList env
  if !idxs.all (· < envList.length) then
    throwError "v2_jump_fast: jump arg index out of bounds (env length {envList.length})"
  let valTy := Lean.mkConst ``VDec.IR.Val
  let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) valTy
  let mut nextVals : Array Lean.Expr := #[]
  for i in idxs do
    let some v := envList[i]?
      | throwError "v2_jump_fast: jump arg index {i} out of bounds (env length {envList.length})"
    nextVals := nextVals.push v
  let nextArgs := nextVals.foldr
    (fun v acc => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy v acc)
    (Lean.mkApp (Lean.mkConst ``List.nil [0]) valTy)
  let newQ := Lean.mkAppN (Lean.mkConst ``VDec.V2.wpBlockG)
    #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, fn, allocaBase, post, nextBid, nextArgs, tailPost]
  let subTy := Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
    #[Lean.mkConst ``AtomSep.SepProp,
      Lean.mkApp2 (Lean.mkConst ``VDec.V2.V2Arch.logic) (Lean.mkConst ``AtomSep.SepProp) arch,
      Δp, Δs, newQ]
  let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
  let hargs := mkReflFast listValTy nextArgs
  g.assign (Lean.mkAppN (Lean.mkConst ``wpOps_jump_env)
    #[onExit, cfg, fn, allocaBase, post, tailPost, nextBid, argIdxs, env, nextArgs, Δp, Δs, hargs, sub])
  Lean.Elab.Tactic.setGoals [sub.mvarId!]

private meta def stepBindPureOneV2 (bTag idx : Nat) : Lean.Elab.Tactic.TacticM Bool :=
  Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? ty | return false
  let Q ← Lean.Meta.whnfR Q
  let (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) := Q.getAppFnArgs | return false
  if !arch.isConstOf ``VDec.V2.arm64V2Arch then return false
  let ops := ops.cleanupAnnotations
  if !ops.isAppOfArity ``List.cons 3 then return false
  let op := (ops.getArg! 1).cleanupAnnotations
  let rest := ops.getArg! 2
  if !op.isAppOfArity ``VDec.IR.Op.pure 2 then return false
  let po := (op.getArg! 0).cleanupAnnotations
  let argsE := op.getArg! 1
  let some idxs := getNatListFast? argsE | return false
  let envList := flattenValList env
  if !idxs.all (· < envList.length) then return false
  let mut vals : Array Lean.Expr := #[]
  for i in idxs do
    let some v := envList[i]? | return false
    vals := vals.push v
  let valTy := Lean.mkConst ``VDec.IR.Val
  let bv64Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
  let mkCons (v : Lean.Expr) := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy v env
  let mkEnt (newVal : Lean.Expr) : Lean.Expr :=
    let newQ := Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG)
      #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, allocaBase, rest, mkCons newVal, K]
    Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
      #[Lean.mkConst ``AtomSep.SepProp,
        Lean.mkApp2 (Lean.mkConst ``VDec.V2.V2Arch.logic) (Lean.mkConst ``AtomSep.SepProp) arch,
        Δp, Δs, newQ]
  let finishVal (v heq : Lean.Expr) : Lean.Elab.Tactic.TacticM Bool := do
    let next ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt v)
    g.assign (Lean.mkAppN (Lean.mkConst ``wpOps_pure_val)
      #[onExit, cfg, allocaBase, po, argsE, rest, env, K, Δp, Δs, v, heq, next])
    Lean.Elab.Tactic.setGoals [next.mvarId!]
    return true
  let finishBind64 (rhs heq : Lean.Expr) : Lean.Elab.Tactic.TacticM Bool := do
    let vName := Lean.Name.mkSimple s!"v{bTag}_{idx}"
    let hvName := Lean.Name.mkSimple s!"hv{bTag}_{idx}"
    let nextTy ← Lean.Meta.withLocalDeclD vName bv64Ty fun v =>
      Lean.Meta.withLocalDeclD hvName (Lean.mkApp3 (Lean.mkConst ``Eq [1]) bv64Ty v rhs) fun hv =>
        Lean.Meta.mkForallFVars #[v, hv] (mkEnt (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) v))
    let next ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar nextTy
    g.assign (Lean.mkAppN (Lean.mkConst ``wpOps_pure_bind64)
      #[onExit, cfg, allocaBase, po, argsE, rest, env, K, Δp, Δs, rhs, heq, next])
    let (_, g') ← next.mvarId!.introN 2 [vName, hvName]
    Lean.Elab.Tactic.setGoals [g']
    return true
  let un (ctor fallback : Lean.Name) (v : Lean.Expr) : Lean.Expr :=
    let vc := v.cleanupAnnotations
    if vc.isAppOfArity ctor 1 then vc.appArg! else Lean.mkApp (Lean.mkConst fallback) v
  let un64 := un ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  let un32 := un ``VDec.IR.Val.i32 ``VDec.IR.Val.as32
  let foldLit (w : Nat) (valCtor eqLem litLem opName : Lean.Name) (fn : Nat → Nat → Nat)
      (a b : Lean.Expr) : Lean.Elab.Tactic.TacticM (Option Bool) := do
    let (some an, some bn) := (getBvLitFast? w a, getBvLitFast? w b) | return none
    let c := mkBvFast w (fn an bn)
    return some (← finishVal (Lean.mkApp (Lean.mkConst valCtor) c)
      (Lean.mkApp3 (Lean.mkConst eqLem) (← Lean.Meta.mkAppM opName #[a, b]) c
        (Lean.mkApp4 (Lean.mkConst litLem) a b c mkTrueReflFast)))
  if po.isAppOfArity ``VDec.IR.PureOp.const64 1 then
    let v := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) po.appArg!
    return ← finishVal v (mkReflFast valTy v)
  if po.isAppOfArity ``VDec.IR.PureOp.const32 1 then
    let v := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i32) po.appArg!
    return ← finishVal v (mkReflFast valTy v)
  if po.isConstOf ``VDec.IR.PureOp.and64 then
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    let a := un64 v0; let b := un64 v1
    if let some r ← foldLit 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_and_lit ``HAnd.hAnd (· &&& ·) a b then
      return r
    let rhs ← Lean.Meta.mkAppM ``HAnd.hAnd #[a, b]
    return ← finishBind64 rhs (mkReflFast valTy (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.or64 then
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    let a := un64 v0; let b := un64 v1
    if let some r ← foldLit 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_or_lit ``HOr.hOr (· ||| ·) a b then
      return r
    if getBvLitFast? 64 a == some 0 then
      return ← finishVal (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) b)
        (Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) (← Lean.Meta.mkAppM ``HOr.hOr #[a, b]) b
          (Lean.mkApp (Lean.mkConst ``bv64_zero_or) b))
    let rhs ← Lean.Meta.mkAppM ``HOr.hOr #[a, b]
    return ← finishBind64 rhs (mkReflFast valTy (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.and32 then
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    if let some r ← foldLit 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_and_lit ``HAnd.hAnd (· &&& ·)
        (un32 v0) (un32 v1) then return r
  if po.isConstOf ``VDec.IR.PureOp.or32 then
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    if let some r ← foldLit 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_or_lit ``HOr.hOr (· ||| ·)
        (un32 v0) (un32 v1) then return r
  if po.isConstOf ``VDec.IR.PureOp.zext32to64 then
    let some v0 := vals[0]? | return false
    let a := un32 v0
    if let some an := getBvLitFast? 32 a then
      let c := mkBvFast 64 an
      return ← finishVal (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) c)
        (Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq)
          (Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 32) (Lean.mkNatLit 64) a) c
          (Lean.mkApp3 (Lean.mkConst ``bv_zext32_lit) a c mkTrueReflFast))
  if po.isConstOf ``VDec.IR.PureOp.addFlags64 then
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    let v := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.flags)
      (Lean.mkApp3 (Lean.mkConst ``AtomSep.addPState) (Lean.mkNatLit 64) (un64 v0) (un64 v1))
    return ← finishVal v (mkReflFast valTy v)
  if po.isAppOfArity ``VDec.IR.PureOp.ubfm64 2 &&
      getNatLitFast? (po.getArg! 0) == some 20 && getNatLitFast? (po.getArg! 1) == some 51 then
    let some v0 := vals[0]? | return false
    let x := un64 v0
    let lhs := Lean.mkAppN (Lean.mkConst ``Arm64.evalBitfield)
      #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.BitfieldOp.UBFM,
        mkBvFast 64 0, x, Lean.mkNatLit 20, Lean.mkNatLit 51]
    let rhs ← Lean.Meta.mkAppM ``HAnd.hAnd #[← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[x, Lean.mkNatLit 20],
      mkBvFast 64 0xffffffff]
    return ← finishBind64 rhs (Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs rhs
      (Lean.mkApp (Lean.mkConst ``ubfm64_20_51_eq) x))
  if po.isConstOf ``VDec.IR.PureOp.add64 then
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    let a := un64 v0; let b := un64 v1
    if let some bn := getBvLitFast? 64 b then
      if bn < 256 then
        let rhs ← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]
        let v := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) rhs
        return ← finishVal v (mkReflFast valTy v)
    let rhs ← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]
    return ← finishBind64 rhs (mkReflFast valTy (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) rhs))
  let rhs? : Option Lean.Expr ←
    if po.isConstOf ``VDec.IR.PureOp.sub64 then
      let (some v0, some v1) := (vals[0]?, vals[1]?) | pure none
      pure (some (← Lean.Meta.mkAppM ``HSub.hSub #[un64 v0, un64 v1]))
    else if po.isConstOf ``VDec.IR.PureOp.mul64 then
      let (some v0, some v1) := (vals[0]?, vals[1]?) | pure none
      pure (some (← Lean.Meta.mkAppM ``HMul.hMul #[un64 v0, un64 v1]))
    else if po.isConstOf ``VDec.IR.PureOp.umulh then
      let (some v0, some v1) := (vals[0]?, vals[1]?) | pure none
      let p ← Lean.Meta.mkAppM ``HMul.hMul
        #[Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 64) (Lean.mkNatLit 128) (un64 v0),
          Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 64) (Lean.mkNatLit 128) (un64 v1)]
      pure (some (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 128) (Lean.mkNatLit 64)
        (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[p, Lean.mkNatLit 64])))
    else if po.isConstOf ``VDec.IR.PureOp.adc64 then
      let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | pure none
      let ps := un ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags v2
      pure (some (Lean.mkApp4 (Lean.mkConst ``AtomSep.adcVal) (Lean.mkNatLit 64)
        (un64 v0) (un64 v1) (Lean.mkApp (Lean.mkConst ``Arm64.PState.c) ps)))
    else if po.isAppOfArity ``VDec.IR.PureOp.csinc64 1 then
      let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | pure none
      let cond := po.appArg!
      let a := un64 v0; let b := un64 v1
      let ps := un ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags v2
      let b1 ← Lean.Meta.mkAppM ``HAdd.hAdd #[b, mkBvFast 64 1]
      let cExpr := Lean.mkApp2 (Lean.mkConst ``Arm64.ConditionHolds) cond ps
      let condProp := Lean.mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool) cExpr (Lean.mkConst ``Bool.true)
      let decInst := Lean.mkApp2 (Lean.mkConst ``instDecidableEqBool) cExpr (Lean.mkConst ``Bool.true)
      pure (some (Lean.mkApp5 (Lean.mkConst ``ite [1]) bv64Ty condProp decInst a b1))
    else if po.isAppOfArity ``VDec.IR.PureOp.extr64 1 then
      let (some v0, some v1, some sh) := (vals[0]?, vals[1]?, getNatLitFast? po.appArg!) | pure none
      let app ← Lean.Meta.mkAppM ``HAppend.hAppend #[un64 v0, un64 v1]
      pure (some (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 128) (Lean.mkNatLit 64)
        (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[app, Lean.mkNatLit (sh % 64)])))
    else if po.isAppOfArity ``VDec.IR.PureOp.lsr64Imm 1 then
      let (some v0, some sh) := (vals[0]?, getNatLitFast? po.appArg!) | pure none
      pure (some (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight
        #[un64 v0, Lean.mkNatLit (sh % 64)]))
    else if po.isAppOfArity ``VDec.IR.PureOp.shl64Imm 1 then
      let (some v0, some sh) := (vals[0]?, getNatLitFast? po.appArg!) | pure none
      pure (some (← Lean.Meta.mkAppM ``HShiftLeft.hShiftLeft
        #[un64 v0, Lean.mkNatLit (sh % 64)]))
    else if po.isAppOfArity ``VDec.IR.PureOp.asr64Imm 1 then
      let (some v0, some sh) := (vals[0]?, getNatLitFast? po.appArg!) | pure none
      pure (some (Lean.mkApp3 (Lean.mkConst ``BitVec.sshiftRight) (Lean.mkNatLit 64)
        (un64 v0) (Lean.mkNatLit (sh % 64))))
    else if po.isConstOf ``VDec.IR.PureOp.zext8to64 then
      let some v0 := vals[0]? | pure none
      pure (some (Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 8) (Lean.mkNatLit 64)
        (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 8) (un64 v0))))
    else pure none
  if let some rhs := rhs? then
    return ← finishBind64 rhs (mkReflFast valTy (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) rhs))
  return false

/-- Repeatedly bind pure arithmetic ops behind named FVars `v{bTag}_{idx}` / `hv{bTag}_{idx}`
    with O(1) constant folding (`movz`/`movk`) and zero `simp` overhead. -/
elab "v2_bind_pure " bTag:num startIdx:num : tactic => do
  let mut idx := startIdx.getNat
  let b := bTag.getNat
  for _ in [0:400] do
    if !(← stepBindPureOneV2 b idx) then break
    idx := idx + 1

/-! ## 8. Shared 2×64-bit SIMD Pure-Evaluator Lemmas (`EdwardsPoint::neg`, `ProjectivePoint::double`, etc.) -/

private theorem mask64_128_eq : ((1#128 <<< 64) - 1#128 : BitVec 128) = 0xffffffffffffffff#128 := rfl

private theorem getLsbD_mask64_128 (k : Nat) :
    (0xffffffffffffffff#128 : BitVec 128).getLsbD k = decide (k < 64) := by
  by_cases hk : k < 64
  · have ht : ∀ i : Fin 64, (0xffffffffffffffff#128).getLsbD i.val = true := by decide
    simpa [hk] using ht ⟨k, hk⟩
  · by_cases hk128 : k < 128
    · have hf : ∀ j : Fin 64, (0xffffffffffffffff#128).getLsbD (64 + j.val) = false := by decide
      have hm0 : (0xffffffffffffffff#128).getLsbD k = false := by
        simpa [show 64 + (k - 64) = k by omega] using hf ⟨k - 64, by omega⟩
      simp [hk, hm0]
    · rw [BitVec.getLsbD_of_ge _ k (by omega)]; simp [hk]

private theorem getElem_mask64_128 (k : Nat) (hk : k < 128) :
    (0xffffffffffffffff#128)[k] = decide (k < 64) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_mask64_128]

private theorem getLsbD_append64 (hi lo : BitVec 64) (k : Nat) :
    (hi ++ lo : BitVec 128).getLsbD k = if k < 64 then lo.getLsbD k else hi.getLsbD (k - 64) := by
  change (hi ++ lo).getLsbD k = _; rw [BitVec.getLsbD_append]

private theorem getElem_append64 (hi lo : BitVec 64) (k : Nat) (hk : k < 128) :
    (hi ++ lo : BitVec 128)[k] = if h : k < 64 then lo[k] else hi[k - 64]'(by omega) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_append64]
  by_cases h : k < 64
  · simp [h]
  · have hsub : k - 64 < 64 := by omega
    simp [h, hsub]

private theorem getLsbD_append128 (hi lo : BitVec 128) (k : Nat) :
    (hi ++ lo : BitVec 256).getLsbD k = if k < 128 then lo.getLsbD k else hi.getLsbD (k - 128) := by
  change (hi ++ lo).getLsbD k = _; rw [BitVec.getLsbD_append]

attribute [local simp] getLsbD_mask64_128 getElem_mask64_128 getLsbD_append64 getElem_append64 getLsbD_append128

private theorem mask_lo128 (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128) &&& 0xffffffffffffffff#128 = lo.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · simp [hk128, hk64]
  · simp [hk128, hk64, BitVec.getLsbD_of_ge lo k (by omega)]

private theorem mask_hi128 (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128 = hi.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · have hnot : ¬(64 + k < 64) := by omega
    have h64k : 64 + k < 128 := by omega
    simp [hk128, hk64, hnot, h64k]
  · simp [hk128, hk64, BitVec.getLsbD_of_ge hi k (by omega)]

private theorem zipSimdLanes_2d_binop (a1 a0 b1 b0 : BitVec 64)
    (g : BitVec 64 → BitVec 64 → BitVec 64) (f : BitVec 128 → BitVec 128 → BitVec 128)
    (hf : ∀ x y : BitVec 64, (f (x.zeroExtend 128) (y.zeroExtend 128)).truncate 64 = g x y) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) f = (g a1 b1 ++ g a0 b0) := by
  dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| (((f (((a1 ++ a0) >>> (i * 64)) &&& 0xffffffffffffffff#128)
                   (((b1 ++ b0) >>> (i * 64)) &&& 0xffffffffffffffff#128)) &&&
                0xffffffffffffffff#128) <<< (i * 64))) 0#128 = (g a1 b1 ++ g a0 b0)
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, mask_lo128, mask_hi128]
  rw [← hf a0 b0, ← hf a1 b1]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [BitVec.truncate_eq_setWidth, hk, hk64]
  · have hsub : k - 64 < 64 := by omega
    have hsub128 : k - 64 < 128 := by omega
    simp [BitVec.truncate_eq_setWidth, hk, hk64, hsub, hsub128]

theorem bv128_truncate64_append (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

theorem evalSimdInsDupVec_dup2d (x : BitVec 64) :
    VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 = (x ++ x) := by
  have hunf : VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 =
      Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& 0xffffffffffffffff#128) := rfl
  rw [hunf]; dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| ((((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) <<< (i * 64)))) 0#128 =
    x ++ x
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc, BitVec.and_self]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [hk, hk64]
  · have hsub : k - 64 < 64 := by omega
    simp [hk, hk64, hsub]

theorem evalSimdInsDupGpr_hi64 (hi lo : BitVec 64) :
    VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) = hi := by
  have hunf : VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) =
      (Arm64.getSimdLane (hi ++ lo : BitVec 128) 64 1).truncate 64 := rfl
  rw [hunf, Arm64.getSimdLane, mask64_128_eq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hnot : ¬(64 + k < 64) := by omega
  simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hk, hnot]

theorem evalSimdThreeSame_add2d (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true false 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((a1 + b1) ++ (a0 + b0)) := by
  have hunf : VDec.IR.evalSimdThreeSameVal true false 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a + b) := rfl
  rw [hunf]
  refine zipSimdLanes_2d_binop a1 a0 b1 b0 (· + ·) (· + ·) fun x y => ?_
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  have hy : y.toNat < 2 ^ 128 := Nat.lt_trans y.isLt (by decide)
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 64, by decide⟩

theorem evalSimdThreeSame_sub2d (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((a1 - b1) ++ (a0 - b0)) := by
  have hunf : VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) := rfl
  rw [hunf]
  refine zipSimdLanes_2d_binop a1 a0 b1 b0 (· - ·) (· - ·) fun x y => ?_
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  have hy : y.toNat < 2 ^ 128 := Nat.lt_trans y.isLt (by decide)
  have hy64 := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have h128 : 2 ^ 128 - y.toNat + x.toNat =
      (2 ^ 64 - y.toNat + x.toNat) + (2 ^ 64 - 1) * 2 ^ 64 := by omega
  rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 64, by decide⟩, h128, Nat.add_mul_mod_self_right]

theorem evalSimdThreeSame_and16b (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((a1 &&& b1) ++ (a0 &&& b0)) := by
  have hunf : VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((a1 ++ a0 : BitVec 128) &&& (b1 ++ b0 : BitVec 128)) := rfl
  rw [hunf]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64 <;> simp [hk128, hk64]

theorem evalSimdExt_8 (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) = (b0 ++ a1) := by
  have hunf : VDec.IR.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) =
      (((b1 ++ b0 : BitVec 128) ++ (a1 ++ a0 : BitVec 128) : BitVec 256) >>> 64).truncate 128 := rfl
  rw [hunf]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · have h64 : 64 + k < 128 := by omega
    have hnot : ¬(64 + k < 64) := by omega
    simp [BitVec.truncate_eq_setWidth, hk, hk64, h64, hnot]
  · have hnot128 : ¬(64 + k < 128) := by omega
    have heq : 64 + k - 128 = k - 64 := by omega
    have hsub : k - 64 < 64 := by omega
    simp [BitVec.truncate_eq_setWidth, hk, hk64, hnot128, heq, hsub]

private theorem uint64_ushr51_eq (x : BitVec 64) :
    Arm64.intToSimdLane 64 (Arm64.aslRShr (Arm64.simdLaneUInt 64 (x.zeroExtend 128)) 51 false) =
      (x >>> 51).zeroExtend 128 := by
  have hx128 : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  have hm : ((x.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)).toNat = x.toNat := by
    have heq : (x.zeroExtend 128) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      by_cases hk64 : k < 64
      · simp [hk, hk64]
      · simp [hk, hk64, BitVec.getLsbD_of_ge x k (by omega)]
    rw [mask64_128_eq, heq, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx128]
  dsimp only [Arm64.simdLaneUInt, Arm64.aslRShr, Arm64.intToSimdLane]
  simp only [show (51 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hm]
  have hdiv : Int.ofNat x.toNat / Int.ofNat (1 <<< 51) = Int.ofNat (x.toNat >>> 51) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]; rfl
  rw [hdiv]
  have hlt : x.toNat >>> 51 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  have hofInt : BitVec.ofInt 64 (Int.ofNat (x.toNat >>> 51)) = x >>> 51 := by
    apply BitVec.eq_of_toNat_eq
    have hemp : (Int.ofNat (x.toNat >>> 51) % ((2 ^ 64 : Nat) : Int)).toNat = (x.toNat >>> 51) % 2 ^ 64 := rfl
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, hemp, Nat.mod_eq_of_lt hlt]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · have htr := congrArg (fun u => u.getLsbD k) hofInt
    have hze : (BitVec.ofInt 128 (Int.ofNat (x.toNat >>> 51))).getLsbD k =
        (BitVec.ofInt 64 (Int.ofNat (x.toNat >>> 51))).getLsbD k := by
      change (BitVec.ofNat 128 (x.toNat >>> 51)).getLsbD k = (BitVec.ofNat 64 (x.toNat >>> 51)).getLsbD k
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]; simp [hk, hk64]
    rw [mask64_128_eq, BitVec.getLsbD_and, getLsbD_mask64_128, decide_eq_true hk64, Bool.and_true,
      hze, htr, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hk]
  · rw [mask64_128_eq, BitVec.getLsbD_and, getLsbD_mask64_128, decide_eq_false hk64, Bool.and_false,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge (x >>> 51) k (by omega)]
    simp [hk]

theorem evalSimdImmShift_usra_2d_51 (n1 n0 d1 d0 : BitVec 64) :
    VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (n1 ++ n0) (d1 ++ d0) =
      ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51))) := by
  have hunf : VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (n1 ++ n0) (d1 ++ d0) =
      Arm64.zipSimdLanes true 64 (n1 ++ n0) (d1 ++ d0)
        (fun lane acc => acc + Arm64.intToSimdLane 64 (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) 51 false)) := by
    dsimp only [VDec.IR.evalSimdImmShiftVal]
    simp (config := { decide := true }) only [↓reduceIte]; rfl
  rw [hunf]
  refine zipSimdLanes_2d_binop n1 n0 d1 d0 (fun n d => d + (n >>> 51)) _ fun n d => ?_
  rw [uint64_ushr51_eq n]; apply BitVec.eq_of_toNat_eq
  have hn : (n >>> 51).toNat < 2 ^ 128 := Nat.lt_trans (n >>> 51).isLt (by decide)
  have hd : d.toNat < 2 ^ 128 := Nat.lt_trans d.isLt (by decide)
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hd]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 64, by decide⟩

/-- Rename the first spatial `ptsTo addr _ _` hypothesis matching `addr` to `newName`.
    Works around `storePair64_uninit`/`storePairQ_uninit` emitting hygienic `h_sp0`/`h_spq0` names. -/
elab "v2_name_ptsTo " addrStx:term " as " newName:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (ctx, Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntailsCtx? ty
    | throwError "v2_name_ptsTo: expected EnvsEntails goal"
  let addr ← Lean.Elab.Tactic.elabTerm addrStx (some (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)))
  let some (_, p, Δs', hpull) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
      let some (a, _, _) := ctx.isPtsTo? p | return false
      Lean.Meta.isDefEq a addr)
    | throwError "v2_name_ptsTo: no spatial ptsTo matching {addr}"
  let prf := ctx.mkApp ``AtomSep.IPM.EnvsEntails.elim_spatial_entails
    #[Lean.mkStrLit newName.getId.toString, Δp, Δs, Δs', p, p, Q, hpull, ctx.mkEntailsRefl p]
  let [g'] ← g.apply prf | throwError "v2_name_ptsTo: apply failed"
  let g' ← AtomSep.IPM.Engine.normIpmGoal g'
  Lean.Elab.Tactic.replaceMainGoal [g']

theorem sepExists_feed_env {Δp Δs Δs' : AtomSep.IPM.Env AtomSep.SepProp}
    {p : BitVec 64} {α : Type} {enc : α → List (BitVec 8)} {v : α} {K : α → SepProp}
    (hpull : AtomSep.IPM.Env.interp Δs = (ptsTo p .full (enc v) ∗ AtomSep.IPM.Env.interp Δs'))
    (h : AtomSep.IPM.EnvsEntails Δp Δs' (K v)) :
    AtomSep.IPM.EnvsEntails Δp Δs
      (AtomSep.sepExists fun x : α => ptsTo p .full (enc x) ∗ K x) := by
  unfold AtomSep.IPM.EnvsEntails at h ⊢
  rw [hpull]
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (fun x : α => ptsTo p .full (enc x) ∗ K x) v)
  iStart as [#hp [h1 h2]]
  iSplitL [h1]; · iExact h1
  iApply (h)
  iSplitL []; · iExact hp
  iExact h2

/-- Feed spatial hypothesis `h : ptsTo addr .full (Arm64.leBytes{64,32} v)` into a goal
    `∃ₛ x, ptsTo addr .full (Arm64.leBytes{64,32} x) ∗ K x`, instantiating `x := v` without metavars. -/
elab "v2_feed_le " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (ctx, Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntailsCtx? ty
    | throwError "v2_feed_le: expected EnvsEntails goal"
  let hName := h.getId.toString
  let some (p, Δs', hpull) ← AtomSep.IPM.Engine.pullEnvName? Δs hName
    | throwError "v2_feed_le: hyp {hName} not found"
  let some (addr, _, bs) := ctx.isPtsTo? p | throwError "v2_feed_le: expected ptsTo"
  let bs := bs.cleanupAnnotations
  let (α, enc, v) ←
    if bs.isAppOfArity ``Arm64.leBytes64 1 then
      pure (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64),
        Lean.mkConst ``Arm64.leBytes64, bs.appArg!)
    else if bs.isAppOfArity ``Arm64.leBytes32 1 then
      pure (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32),
        Lean.mkConst ``Arm64.leBytes32, bs.appArg!)
    else throwError "v2_feed_le: expected leBytes64/leBytes32, got {bs}"
  let Qw ← Lean.Meta.whnfR Q
  let (``AtomSep.sepExists, #[_, body]) := Qw.getAppFnArgs
    | throwError "v2_feed_le: expected sepExists goal, got {Qw}"
  let .lam xNm xTy (.app (.app _ _) kBody) xBi := body.cleanupAnnotations
    | throwError "v2_feed_le: expected sepExists (ptsTo ∗ K), got {body}"
  let K := Lean.Expr.lam xNm xTy kBody xBi
  let Kv := kBody.instantiate1 v
  let g1Ty := Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
    #[Lean.mkConst ``AtomSep.SepProp, Lean.mkConst ctx.ops.ipmInst, Δp, Δs', Kv]
  let g1 ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar g1Ty
  g.assign (Lean.mkAppN (Lean.mkConst ``sepExists_feed_env)
    #[Δp, Δs, Δs', addr, α, enc, v, K, hpull, g1])
  let g1' ← AtomSep.IPM.Engine.normIpmGoal g1.mvarId!
  Lean.Elab.Tactic.replaceMainGoal [g1']

/-! ## 9. O(1) Flat-Offset Pair Load/Store Stepping (Fixes `dsimpIrGoal` + Hygienic `h_sp0` Bugs) -/

theorem ipm_step_spatial_split2G (n1 n2 : String)
    {Δp Δs Δs' : AtomSep.IPM.Env AtomSep.SepProp} {P R1 R2 Q G : AtomSep.SepProp}
    (hpull : Δs.interp = (P ∗ Δs'.interp))
    (hstep : (P ∗ ((R1 ∗ R2) -∗ Q)) ⊢ G)
    (hnext : AtomSep.IPM.EnvsEntails Δp (.mkNode (.mkNode Δs' (.leaf n1 R1)) (.leaf n2 R2)) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs G := by
  refine AtomSep.IPM.EnvsEntails.conseq_goal hstep ?_
  refine AtomSep.IPM.EnvsEntails.frame_spatial_left hpull AtomSep.Entails.rfl ?_
  unfold AtomSep.IPM.EnvsEntails at hnext ⊢
  rw [AtomSep.IPM.Env.interp_mkNode, AtomSep.IPM.Env.interp_mkNode,
      AtomSep.IPM.Env.interp, AtomSep.IPM.Env.interp] at hnext
  apply AtomSep.sepImp_intro
  change (AtomSep.pers Δp.interp ∗ Δs'.interp) ∗ (R1 ∗ R2) ⊢ Q
  rw [AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc Δs'.interp R1 R2]
  exact hnext

theorem wpOps_load8_u32_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq [b] ∗
      (ptsTo addr dq [b] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i32 (b.zeroExtend 32) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.load .B8 false false addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (signed := false) (out64 := false) (addrIdx := addrIdx)
    (rest := rest) (env := env) (K := K) (dq := dq) (bs := [b]) rfl
  rw [ha] at h; exact h

theorem wpOps_load8_u64_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq [b] ∗
      (ptsTo addr dq [b] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i64 (b.zeroExtend 64) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.load .B8 false true addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (signed := false) (out64 := true) (addrIdx := addrIdx)
    (rest := rest) (env := env) (K := K) (dq := dq) (bs := [b]) rfl
  rw [ha] at h; exact h

theorem wpOps_load8_s32_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq [b] ∗
      (ptsTo addr dq [b] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i32 (b.signExtend 32) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.load .B8 true false addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (signed := true) (out64 := false) (addrIdx := addrIdx)
    (rest := rest) (env := env) (K := K) (dq := dq) (bs := [b]) rfl
  rw [ha] at h; exact h

theorem wpOps_load8_s64_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq [b] ∗
      (ptsTo addr dq [b] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i64 (b.signExtend 64) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.load .B8 true true addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (signed := true) (out64 := true) (addrIdx := addrIdx)
    (rest := rest) (env := env) (K := K) (dq := dq) (bs := [b]) rfl
  rw [ha] at h; exact h

theorem wpOps_store8_uninit_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hb : (VDec.IR.envGet env valIdx).as32.truncate 8 = b) :
    (ptsToUninit addr 1 ∗
      (ptsTo addr .full [b] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.store .B8 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K)
  dsimp only [Arm64.MemWidth.bytes, VDec.IR.encodeStoreVal] at h
  rw [ha, hb] at h; exact h

theorem wpOps_store8_full_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {old b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hb : (VDec.IR.envGet env valIdx).as32.truncate 8 = b) :
    (ptsTo addr .full [old] ∗
      (ptsTo addr .full [b] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.store .B8 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_full (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K) (oldBs := [old]) rfl
  dsimp only [VDec.IR.encodeStoreVal] at h
  rw [ha, hb] at h; exact h

theorem wpOps_load64_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq (leBytes64 v) ∗
      (ptsTo addr dq (leBytes64 v) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i64 v :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.load .X64 false true addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .X64) (signed := false) (out64 := true) (addrIdx := addrIdx)
    (rest := rest) (env := env) (K := K) (dq := dq) (bs := leBytes64 v)
    (AtomSep.Pure.leBytes64_length v)
  rw [ha] at h
  dsimp only [VDec.IR.decodeLoadVal] at h
  rw [AtomSep.Pure.word64OfBytesLE_leBytes64] at h
  exact h

theorem wpOps_loadQ_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 128}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq (leBytes128 v) ∗
      (ptsTo addr dq (leBytes128 v) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.v128 v :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.loadQ addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadQ (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K)
    (dq := dq) (bs := leBytes128 v) (AtomSep.Pure.leBytes128_length v)
  rw [ha, AtomSep.Pure.word128OfBytesLE_leBytes128] at h
  exact h

theorem wpOps_store64_uninit_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr v : BitVec 64}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hv : (VDec.IR.envGet env valIdx).as64 = v) :
    (ptsToUninit addr 8 ∗
      (ptsTo addr .full (leBytes64 v) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.store .X64 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .X64) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K)
  dsimp only [Arm64.MemWidth.bytes, VDec.IR.encodeStoreVal] at h
  rw [ha, hv] at h; exact h

theorem wpOps_store64_full_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr old v : BitVec 64}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hv : (VDec.IR.envGet env valIdx).as64 = v) :
    (ptsTo addr .full (leBytes64 old) ∗
      (ptsTo addr .full (leBytes64 v) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.store .X64 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_full (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .X64) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K) (oldBs := leBytes64 old) (AtomSep.Pure.leBytes64_length old)
  dsimp only [VDec.IR.encodeStoreVal] at h
  rw [ha, hv] at h; exact h

theorem wpOps_storeQ_uninit_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {v : BitVec 128}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hv : (VDec.IR.envGet env valIdx).as128 = v) :
    (ptsToUninit addr 16 ∗
      (ptsTo addr .full (leBytes128 v) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storeQ_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K)
  rw [ha, hv] at h; exact h

theorem wpOps_storeQ_full_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr : BitVec 64} {old v : BitVec 128}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hv : (VDec.IR.envGet env valIdx).as128 = v) :
    (ptsTo addr .full (leBytes128 old) ∗
      (ptsTo addr .full (leBytes128 v) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storeQ_full (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K) (oldBs := leBytes128 old) (AtomSep.Pure.leBytes128_length old)
  rw [ha, hv] at h; exact h

theorem wpOps_loadPair64_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 8#64 = addr2) :
    (ptsTo addr1 dq (leBytes64 v1) ∗ ptsTo addr2 dq (leBytes64 v2) ∗
      ((ptsTo addr1 dq (leBytes64 v1) ∗ ptsTo addr2 dq (leBytes64 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest
          (.i64 v2 :: .i64 v1 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.loadPair64 addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K)
    (dq := dq) (bs1 := leBytes64 v1) (bs2 := leBytes64 v2)
    (AtomSep.Pure.leBytes64_length v1) (AtomSep.Pure.leBytes64_length v2)
  rw [ha1, ha2, AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word64OfBytesLE_leBytes64] at h
  exact h

theorem wpOps_loadPairQ_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 16#64 = addr2) :
    (ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗
      ((ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest
          (.v128 v2 :: .v128 v1 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.loadPairQ addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K)
    (dq := dq) (bs1 := leBytes128 v1) (bs2 := leBytes128 v2)
    (AtomSep.Pure.leBytes128_length v1) (AtomSep.Pure.leBytes128_length v2)
  rw [ha1, ha2, AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128] at h
  exact h

theorem wpOps_storePair64_uninit16_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 8#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as64 = v1)
    (hv2 : (VDec.IR.envGet env val2Idx).as64 = v2) :
    (ptsToUninit addr1 16 ∗
      ((ptsTo addr1 .full (leBytes64 v1) ∗ ptsTo addr2 .full (leBytes64 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (val1Idx := val1Idx) (val2Idx := val2Idx)
    (rest := rest) (env := env) (K := K)
  rw [ha1, ha2, hv1, hv2] at h; exact h

theorem wpOps_storePair64_uninit8_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 8#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as64 = v1)
    (hv2 : (VDec.IR.envGet env val2Idx).as64 = v2) :
    (ptsToUninit addr1 8 ∗ ptsToUninit addr2 8 ∗
      ((ptsTo addr1 .full (leBytes64 v1) ∗ ptsTo addr2 .full (leBytes64 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePair64_split_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (val1Idx := val1Idx) (val2Idx := val2Idx)
    (rest := rest) (env := env) (K := K)
  rw [ha1, ha2, hv1, hv2] at h; exact h

theorem wpOps_storePair64_full_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 old1 old2 v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 8#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as64 = v1)
    (hv2 : (VDec.IR.envGet env val2Idx).as64 = v2) :
    (ptsTo addr1 .full (leBytes64 old1) ∗ ptsTo addr2 .full (leBytes64 old2) ∗
      ((ptsTo addr1 .full (leBytes64 v1) ∗ ptsTo addr2 .full (leBytes64 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePair64_full (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (val1Idx := val1Idx) (val2Idx := val2Idx)
    (rest := rest) (env := env) (K := K)
    (oldBs1 := leBytes64 old1) (oldBs2 := leBytes64 old2)
    (AtomSep.Pure.leBytes64_length old1) (AtomSep.Pure.leBytes64_length old2)
  rw [ha1, ha2, hv1, hv2] at h; exact h

theorem wpOps_storePairQ_uninit32_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 : BitVec 64} {v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as128 = v1)
    (hv2 : (VDec.IR.envGet env val2Idx).as128 = v2) :
    (ptsToUninit addr1 32 ∗
      ((ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePairQ_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (val1Idx := val1Idx) (val2Idx := val2Idx)
    (rest := rest) (env := env) (K := K)
  rw [ha1, ha2, hv1, hv2] at h; exact h

theorem wpOps_storePairQ_uninit16_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 : BitVec 64} {v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as128 = v1)
    (hv2 : (VDec.IR.envGet env val2Idx).as128 = v2) :
    (ptsToUninit addr1 16 ∗ ptsToUninit addr2 16 ∗
      ((ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePairQ_split_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (val1Idx := val1Idx) (val2Idx := val2Idx)
    (rest := rest) (env := env) (K := K)
  rw [ha1, ha2, hv1, hv2] at h; exact h

theorem wpOps_storePairQ_full_flat {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {addr1 addr2 : BitVec 64} {old1 old2 v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (ha2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as128 = v1)
    (hv2 : (VDec.IR.envGet env val2Idx).as128 = v2) :
    (ptsTo addr1 .full (leBytes128 old1) ∗ ptsTo addr2 .full (leBytes128 old2) ∗
      ((ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase
      (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePairQ_full (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (val1Idx := val1Idx) (val2Idx := val2Idx)
    (rest := rest) (env := env) (K := K)
    (oldBs1 := leBytes128 old1) (oldBs2 := leBytes128 old2)
    (AtomSep.Pure.leBytes128_length old1) (AtomSep.Pure.leBytes128_length old2)
  rw [ha1, ha2, hv1, hv2] at h; exact h

private meta def flatAddConst64 (addr1 : Lean.Expr) (stride : Nat) : Lean.Expr × Lean.Expr :=
  let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
  let addInst := Lean.mkApp (Lean.mkConst ``BitVec.instAdd) (Lean.mkNatLit 64)
  let hAddInst := Lean.mkApp2 (Lean.mkConst ``instHAdd [0]) bv64 addInst
  let strideBv := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit stride)
  let a1c := addr1.cleanupAnnotations
  if a1c.isAppOfArity ``HAdd.hAdd 6 then
    let p := a1c.getArg! 4
    let c1 := a1c.getArg! 5
    if let some n1 := getBv64Lit? c1 then
      let n3 := (n1 + stride) % (2 ^ 64)
      if n3 == 0 then
        (p, Lean.mkApp4 (Lean.mkConst ``bv64_add_const_zero) p c1 strideBv mkTrueReflFast)
      else
        let c3 := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit n3)
        let addr2 := Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0]) #[bv64, bv64, bv64, hAddInst, p, c3]
        (addr2, Lean.mkApp5 (Lean.mkConst ``bv64_add_const_assoc) p c1 strideBv c3 mkTrueReflFast)
    else
      let addr2 := Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0]) #[bv64, bv64, bv64, hAddInst, addr1, strideBv]
      (addr2, mkReflFast bv64 addr2)
  else
    let addr2 := Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0]) #[bv64, bv64, bv64, hAddInst, addr1, strideBv]
    (addr2, mkReflFast bv64 addr2)

theorem bv64_add_zero_r (x : BitVec 64) : x + 0#64 = x := BitVec.add_zero x
theorem bv64_zero_add_l (x : BitVec 64) : 0#64 + x = x := BitVec.zero_add x
theorem bv64_or_zero_r (x : BitVec 64) : x ||| 0#64 = x := BitVec.or_zero

private meta def addrParts (e : Lean.Expr) : Lean.Expr × Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``HAdd.hAdd 6 then
    if let some n := getBv64Lit? (ec.getArg! 5) then
      ((ec.getArg! 4).cleanupAnnotations, n)
    else (ec, 0)
  else (ec, 0)

private meta def addrsEqFast? (a b : Lean.Expr) : Lean.MetaM Bool := do
  if a == b then return true
  let (ba, oa) := addrParts a
  let (bb, ob) := addrParts b
  if ba == bb then
    if oa != ob then return false
    if oa == 0 then return true
    return ← Lean.Meta.isDefEq a b
  let lctx ← Lean.getLCtx
  let isPlainFVar (e : Lean.Expr) : Bool :=
    e.isFVar && !(lctx.find? e.fvarId!).any (·.isLet)
  if isPlainFVar ba && isPlainFVar bb then
    return false
  if (ba.isApp && isPlainFVar bb && isPlainFVar ba.getAppFn) ||
     (bb.isApp && isPlainFVar ba && isPlainFVar bb.getAppFn) then
    return false
  Lean.Meta.isDefEq a b

/-- Zero-`simp` pure-op evaluator for common 64/32-bit ALU, address, bitfield, and flag ops.
    Returns `some (reducedVal, hEq)` where `hEq : evalPureOp ... = reducedVal`, or `none` to fall back
    to `reduceSinglePureVal`. -/
private meta def tryFastPureVal? (symAddr allocaBase op argIdxs env : Lean.Expr) (envArr : Array Lean.Expr)
    (idxs : List Nat) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let valTy := Lean.mkConst ``VDec.IR.Val
  let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
  let bv32 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
  let po := op.cleanupAnnotations
  if let (``VDec.IR.PureOp.allocaAddr, #[id, off]) := po.getAppFnArgs then
    if argIdxs.cleanupAnnotations.isAppOf ``List.nil then
      let offC := off.cleanupAnnotations
      let z? : Option Int :=
        match offC.getAppFnArgs with
        | (``Int.ofNat, #[n]) => (getNatLitFast? n).map Int.ofNat
        | (``OfNat.ofNat, #[_, n, _]) => (getNatLitFast? n).map Int.ofNat
        | _ => none
      let z? ← match z? with | some z => pure (some z) | none => evalIntLit? off
      if let some z := z? then
        let lhsOfInt := Lean.mkApp2 (Lean.mkConst ``BitVec.ofInt) (Lean.mkNatLit 64) off
        if z == 0 then
          let rhs := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) (Lean.mkApp allocaBase id)
          let proof := Lean.mkAppN (Lean.mkConst ``evalPureOp_allocaAddr_zero)
            #[symAddr, allocaBase, id, off, env, mkReflFast bv64 lhsOfInt]
          return some (rhs, proof)
        else if z > 0 then
          let k := mkBvFast 64 z.toNat
          let addInst := Lean.mkApp (Lean.mkConst ``BitVec.instAdd) (Lean.mkNatLit 64)
          let hAddInst := Lean.mkApp2 (Lean.mkConst ``instHAdd [0]) bv64 addInst
          let addr := Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0])
            #[bv64, bv64, bv64, hAddInst, Lean.mkApp allocaBase id, k]
          let rhs := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) addr
          let proof := Lean.mkAppN (Lean.mkConst ``evalPureOp_allocaAddr_lit)
            #[symAddr, allocaBase, id, off, k, env, mkReflFast bv64 k]
          return some (rhs, proof)
  if !idxs.all (· < envArr.size) then return none
  let vals := idxs.toArray.map fun i => envArr[i]!
  let un (ctor fallback : Lean.Name) (v : Lean.Expr) : Lean.Expr :=
    let vc := v.cleanupAnnotations
    if vc.isAppOfArity ctor 1 then vc.appArg! else Lean.mkApp (Lean.mkConst fallback) v
  let un64 := un ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  let un32 := un ``VDec.IR.Val.i32 ``VDec.IR.Val.as32
  let unFl := un ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags
  let mkI64 (e : Lean.Expr) := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) e
  let mkI32 (e : Lean.Expr) := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i32) e
  let retRefl (v : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) :=
    pure (some (v, mkReflFast valTy v))
  match po.getAppFnArgs with
  | (``VDec.IR.PureOp.const64, #[c]) => retRefl (mkI64 c)
  | (``VDec.IR.PureOp.const32, #[c]) => retRefl (mkI32 c)
  | (``VDec.IR.PureOp.const128, #[c]) => retRefl (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.v128) c)
  | (``VDec.IR.PureOp.add64, #[]) =>
    if vals.size != 2 then return none
    let a := un64 vals[0]!; let b := un64 vals[1]!
    if getBv64Lit? b == some 0 then
      let lhs ← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]
      return some (mkI64 a, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs a
        (Lean.mkApp (Lean.mkConst ``bv64_add_zero_r) a))
    if getBv64Lit? a == some 0 then
      let lhs ← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]
      return some (mkI64 b, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs b
        (Lean.mkApp (Lean.mkConst ``bv64_zero_add_l) b))
    if let some n2 := getBv64Lit? b then
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``HAdd.hAdd 6 then
        let p := ac.getArg! 4; let c1 := ac.getArg! 5
        if let some n1 := getBv64Lit? c1 then
          let lhs ← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]
          let n3 := (n1 + n2) % (2 ^ 64)
          if n3 == 0 then
            return some (mkI64 p, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs p
              (Lean.mkApp4 (Lean.mkConst ``bv64_add_const_zero) p c1 b mkTrueReflFast))
          else
            let c3 := mkBvFast 64 n3
            let addInst := Lean.mkApp (Lean.mkConst ``BitVec.instAdd) (Lean.mkNatLit 64)
            let hAddInst := Lean.mkApp2 (Lean.mkConst ``instHAdd [0]) bv64 addInst
            let addr := Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0]) #[bv64, bv64, bv64, hAddInst, p, c3]
            return some (mkI64 addr, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs addr
              (Lean.mkApp5 (Lean.mkConst ``bv64_add_const_assoc) p c1 b c3 mkTrueReflFast))
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]))
  | (``VDec.IR.PureOp.sub64, #[]) =>
    if vals.size != 2 then return none
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HSub.hSub #[un64 vals[0]!, un64 vals[1]!]))
  | (``VDec.IR.PureOp.mul64, #[]) =>
    if vals.size != 2 then return none
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HMul.hMul #[un64 vals[0]!, un64 vals[1]!]))
  | (``VDec.IR.PureOp.and64, #[]) =>
    if vals.size != 2 then return none
    let a := un64 vals[0]!; let b := un64 vals[1]!
    if let (some an, some bn) := (getBv64Lit? a, getBv64Lit? b) then
      let c := mkBvFast 64 (an &&& bn)
      let lhs ← Lean.Meta.mkAppM ``HAnd.hAnd #[a, b]
      return some (mkI64 c, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs c
        (Lean.mkApp4 (Lean.mkConst ``bv64_and_lit) a b c mkTrueReflFast))
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HAnd.hAnd #[a, b]))
  | (``VDec.IR.PureOp.or64, #[]) =>
    if vals.size != 2 then return none
    let a := un64 vals[0]!; let b := un64 vals[1]!
    if let (some an, some bn) := (getBv64Lit? a, getBv64Lit? b) then
      let c := mkBvFast 64 (an ||| bn)
      let lhs ← Lean.Meta.mkAppM ``HOr.hOr #[a, b]
      return some (mkI64 c, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs c
        (Lean.mkApp4 (Lean.mkConst ``bv64_or_lit) a b c mkTrueReflFast))
    if getBv64Lit? a == some 0 then
      let lhs ← Lean.Meta.mkAppM ``HOr.hOr #[a, b]
      return some (mkI64 b, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs b
        (Lean.mkApp (Lean.mkConst ``bv64_zero_or) b))
    if getBv64Lit? b == some 0 then
      let lhs ← Lean.Meta.mkAppM ``HOr.hOr #[a, b]
      return some (mkI64 a, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs a
        (Lean.mkApp (Lean.mkConst ``bv64_or_zero_r) a))
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HOr.hOr #[a, b]))
  | (``VDec.IR.PureOp.xor64, #[]) =>
    if vals.size != 2 then return none
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HXor.hXor #[un64 vals[0]!, un64 vals[1]!]))
  | (``VDec.IR.PureOp.shl64Imm, #[nE]) =>
    if vals.size != 1 then return none
    let some n := getNatLitFast? nE | return none
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HShiftLeft.hShiftLeft #[un64 vals[0]!, Lean.mkNatLit (n % 64)]))
  | (``VDec.IR.PureOp.lsr64Imm, #[nE]) =>
    if vals.size != 1 then return none
    let some n := getNatLitFast? nE | return none
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[un64 vals[0]!, Lean.mkNatLit (n % 64)]))
  | (``VDec.IR.PureOp.asr64Imm, #[nE]) =>
    if vals.size != 1 then return none
    let some n := getNatLitFast? nE | return none
    retRefl (mkI64 (Lean.mkApp3 (Lean.mkConst ``BitVec.sshiftRight) (Lean.mkNatLit 64)
      (un64 vals[0]!) (Lean.mkNatLit (n % 64))))
  | (``VDec.IR.PureOp.add32, #[]) =>
    if vals.size != 2 then return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HAdd.hAdd #[un32 vals[0]!, un32 vals[1]!]))
  | (``VDec.IR.PureOp.sub32, #[]) =>
    if vals.size != 2 then return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HSub.hSub #[un32 vals[0]!, un32 vals[1]!]))
  | (``VDec.IR.PureOp.and32, #[]) =>
    if vals.size != 2 then return none
    let a := un32 vals[0]!; let b := un32 vals[1]!
    if let (some an, some bn) := (getBvLitFast? 32 a, getBvLitFast? 32 b) then
      let c := mkBvFast 32 (an &&& bn)
      let lhs ← Lean.Meta.mkAppM ``HAnd.hAnd #[a, b]
      return some (mkI32 c, Lean.mkApp3 (Lean.mkConst ``eq_i32_of_eq) lhs c
        (Lean.mkApp4 (Lean.mkConst ``bv32_and_lit) a b c mkTrueReflFast))
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HAnd.hAnd #[a, b]))
  | (``VDec.IR.PureOp.or32, #[]) =>
    if vals.size != 2 then return none
    let a := un32 vals[0]!; let b := un32 vals[1]!
    if let (some an, some bn) := (getBvLitFast? 32 a, getBvLitFast? 32 b) then
      let c := mkBvFast 32 (an ||| bn)
      let lhs ← Lean.Meta.mkAppM ``HOr.hOr #[a, b]
      return some (mkI32 c, Lean.mkApp3 (Lean.mkConst ``eq_i32_of_eq) lhs c
        (Lean.mkApp4 (Lean.mkConst ``bv32_or_lit) a b c mkTrueReflFast))
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HOr.hOr #[a, b]))
  | (``VDec.IR.PureOp.xor32, #[]) =>
    if vals.size != 2 then return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HXor.hXor #[un32 vals[0]!, un32 vals[1]!]))
  | (``VDec.IR.PureOp.shl32Imm, #[nE]) =>
    if vals.size != 1 then return none
    let some n := getNatLitFast? nE | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HShiftLeft.hShiftLeft #[un32 vals[0]!, Lean.mkNatLit (n % 32)]))
  | (``VDec.IR.PureOp.lsr32Imm, #[nE]) =>
    if vals.size != 1 then return none
    let some n := getNatLitFast? nE | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[un32 vals[0]!, Lean.mkNatLit (n % 32)]))
  | (``VDec.IR.PureOp.madd64, #[]) =>
    if vals.size != 3 then return none
    let prod ← Lean.Meta.mkAppM ``HMul.hMul #[un64 vals[0]!, un64 vals[1]!]
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HAdd.hAdd #[un64 vals[2]!, prod]))
  | (``VDec.IR.PureOp.umaddl, #[]) =>
    if vals.size != 3 then return none
    let x0 := Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 32) (Lean.mkNatLit 64) (un32 vals[0]!)
    let x1 := Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 32) (Lean.mkNatLit 64) (un32 vals[1]!)
    let prod ← Lean.Meta.mkAppM ``HMul.hMul #[x0, x1]
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HAdd.hAdd #[un64 vals[2]!, prod]))
  | (``VDec.IR.PureOp.umulh, #[]) =>
    if vals.size != 2 then return none
    let x0 := Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 64) (Lean.mkNatLit 128) (un64 vals[0]!)
    let x1 := Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 64) (Lean.mkNatLit 128) (un64 vals[1]!)
    let prod ← Lean.Meta.mkAppM ``HMul.hMul #[x0, x1]
    let hi ← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[prod, Lean.mkNatLit 64]
    retRefl (mkI64 (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 128) (Lean.mkNatLit 64) hi))
  | (``VDec.IR.PureOp.ubfm64, #[immr, imms]) =>
    if vals.size != 1 then return none
    retRefl (mkI64 (Lean.mkAppN (Lean.mkConst ``Arm64.evalBitfield)
      #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.BitfieldOp.UBFM,
        mkBvFast 64 0, un64 vals[0]!, immr, imms]))
  | (``VDec.IR.PureOp.bfm32, #[immr, imms]) =>
    if vals.size != 2 then return none
    let d := Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 32) (Lean.mkNatLit 64) (un32 vals[0]!)
    let s := Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 32) (Lean.mkNatLit 64) (un32 vals[1]!)
    retRefl (mkI32 (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 32)
      (Lean.mkAppN (Lean.mkConst ``Arm64.evalBitfield)
        #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.BitfieldOp.BFM, d, s, immr, imms])))
  | (``VDec.IR.PureOp.zext32to64, #[]) =>
    if vals.size != 1 then return none
    let a := un32 vals[0]!
    let z := Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 32) (Lean.mkNatLit 64) a
    if let some an := getBvLitFast? 32 a then
      let c := mkBvFast 64 an
      return some (mkI64 c, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) z c
        (Lean.mkApp3 (Lean.mkConst ``bv_zext32_lit) a c mkTrueReflFast))
    retRefl (mkI64 z)
  | (``VDec.IR.PureOp.trunc64to32, #[]) =>
    if vals.size != 1 then return none
    retRefl (mkI32 (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 32) (un64 vals[0]!)))
  | (``VDec.IR.PureOp.zext8to64, #[]) =>
    if vals.size != 1 then return none
    let t := Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 8) (un64 vals[0]!)
    retRefl (mkI64 (Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 8) (Lean.mkNatLit 64) t))
  | (``VDec.IR.PureOp.zext8to32, #[]) =>
    if vals.size != 1 then return none
    let t := Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 32) (Lean.mkNatLit 8) (un32 vals[0]!)
    retRefl (mkI32 (Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 8) (Lean.mkNatLit 32) t))
  | (``VDec.IR.PureOp.addFlags64, #[]) =>
    if vals.size != 2 then return none
    retRefl (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.flags)
      (Lean.mkApp3 (Lean.mkConst ``AtomSep.addPState) (Lean.mkNatLit 64) (un64 vals[0]!) (un64 vals[1]!)))
  | (``VDec.IR.PureOp.subFlags64, #[]) =>
    if vals.size != 2 then return none
    retRefl (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.flags)
      (Lean.mkApp3 (Lean.mkConst ``AtomSep.subPState) (Lean.mkNatLit 64) (un64 vals[0]!) (un64 vals[1]!)))
  | (``VDec.IR.PureOp.adc64, #[]) =>
    if vals.size != 3 then return none
    retRefl (mkI64 (Lean.mkApp4 (Lean.mkConst ``AtomSep.adcVal) (Lean.mkNatLit 64)
      (un64 vals[0]!) (un64 vals[1]!) (Lean.mkApp (Lean.mkConst ``Arm64.PState.c) (unFl vals[2]!))))
  | (``VDec.IR.PureOp.csel64, #[cond]) =>
    if vals.size != 3 then return none
    let cExpr := Lean.mkApp2 (Lean.mkConst ``Arm64.ConditionHolds) cond (unFl vals[2]!)
    let condProp := Lean.mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool) cExpr (Lean.mkConst ``Bool.true)
    let decInst := Lean.mkApp2 (Lean.mkConst ``instDecidableEqBool) cExpr (Lean.mkConst ``Bool.true)
    retRefl (mkI64 (Lean.mkApp5 (Lean.mkConst ``ite [1]) bv64 condProp decInst (un64 vals[0]!) (un64 vals[1]!)))
  | (``VDec.IR.PureOp.csel32, #[cond]) =>
    if vals.size != 3 then return none
    let cExpr := Lean.mkApp2 (Lean.mkConst ``Arm64.ConditionHolds) cond (unFl vals[2]!)
    let condProp := Lean.mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool) cExpr (Lean.mkConst ``Bool.true)
    let decInst := Lean.mkApp2 (Lean.mkConst ``instDecidableEqBool) cExpr (Lean.mkConst ``Bool.true)
    retRefl (mkI32 (Lean.mkApp5 (Lean.mkConst ``ite [1]) bv32 condProp decInst (un32 vals[0]!) (un32 vals[1]!)))
  | _ => return none

private meta def tryFlatPairStep? (g : Lean.MVarId) : Lean.MetaM (Option (List Lean.MVarId)) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (ctx, Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntailsCtx? ty | return none
  let Qw ← Lean.Meta.whnfR Q
  let (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) := Qw.getAppFnArgs | return none
  if !arch.isConstOf ``VDec.V2.arm64V2Arch then return none
  let opsC := ops.cleanupAnnotations
  let (``List.cons, #[_, hd, rest]) := opsC.getAppFnArgs | return none
  let hdC := hd.cleanupAnnotations
  let envArr := (flattenValList env).toArray
  let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
  let bv128 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 128)
  let envGet64? (idxE : Lean.Expr) : Option Lean.Expr := do
    let i ← getNatLitFast? idxE
    let v ← envArr[i]?
    match v.cleanupAnnotations.getAppFnArgs with
    | (``VDec.IR.Val.i64, #[x]) => some x
    | _ => none
  let envGet128? (idxE : Lean.Expr) : Option Lean.Expr := do
    let i ← getNatLitFast? idxE
    let v ← envArr[i]?
    match v.cleanupAnnotations.getAppFnArgs with
    | (``VDec.IR.Val.v128, #[x]) => some x
    | _ => none
  let isPtsToByte? (addr p : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
    let some (a, dq, bs) := ctx.isPtsTo? p | return none
    let bs := bs.cleanupAnnotations
    if !bs.isAppOfArity ``List.cons 3 then return none
    if !(bs.getArg! 2).cleanupAnnotations.isAppOfArity ``List.nil 1 then return none
    if !(← addrsEqFast? a addr) then return none
    return some (dq, bs.getArg! 1)
  let isPtsToLe? (leFn : Lean.Name) (addr p : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
    let some (a, dq, bs) := ctx.isPtsTo? p | return none
    let bs := bs.cleanupAnnotations
    if !bs.isAppOfArity leFn 1 then return none
    if !(← addrsEqFast? a addr) then return none
    return some (dq, bs.appArg!)
  let isUninitLen? (addr : Lean.Expr) (n : Nat) (p : Lean.Expr) : Lean.MetaM Bool := do
    let some (a, len) := ctx.isPtsToUninit? p | return false
    if !(← addrsEqFast? a addr) then return false
    match getNatLitFast? len with
    | some k => return k == n
    | none => Lean.Meta.isDefEq len (Lean.mkNatLit n)
  let isFullDq? (dq : Lean.Expr) : Lean.MetaM Bool := do
    if dq.cleanupAnnotations.isConstOf ``Dfrac.full then return true
    Lean.Meta.isDefEq dq (Lean.mkConst ``Dfrac.full)
  let mkNextWp (newEnv : Lean.Expr) : Lean.Expr :=
    Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG)
      #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, allocaBase, rest, newEnv, K]
  let mkEnt (Δs' newQ : Lean.Expr) : Lean.Expr :=
    Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
      #[Lean.mkConst ``AtomSep.SepProp, Lean.mkConst ctx.ops.ipmInst, Δp, Δs', newQ]
  let mkNode1 (Δs' : Lean.Expr) (n1 : String) (r1 : Lean.Expr) : Lean.Expr :=
    let sepTy := Lean.mkConst ``AtomSep.SepProp
    let leaf1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.leaf) sepTy (Lean.mkStrLit n1) r1
    if Δs'.cleanupAnnotations.isAppOf ``AtomSep.IPM.Env.empty then leaf1
    else Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.node) sepTy Δs' leaf1
  let mkNode2 (Δs' : Lean.Expr) (n1 n2 : String) (r1 r2 : Lean.Expr) : Lean.Expr :=
    mkNode1 (mkNode1 Δs' n1 r1) n2 r2
  match hdC.getAppFnArgs with
  | (``VDec.IR.Op.pure, #[op, argIdxs]) =>
    let opC := op.cleanupAnnotations
    let idxs := (getNatListFast? argIdxs).getD []
    let argVals := idxs.toArray.map fun i => envArr.getD i (Lean.mkConst ``VDec.IR.Val.i64)
    let symAddr := Lean.mkApp3 (Lean.mkConst ``VDec.V2.V2Arch.symAddr)
      (Lean.mkConst ``AtomSep.SepProp) arch cfg
    let (reduced, hEq) ←
      match ← tryFastPureVal? symAddr allocaBase opC argIdxs env envArr idxs with
      | some r => pure r
      | none => reduceSinglePureVal symAddr allocaBase opC argIdxs env
    let trivial := isTrivialOrAddrPureOp opC argVals
    let uses ← if trivial then pure 0 else countUsesInOps rest K
    let isCarryOp := match opC.getAppFn.constName? with
      | some ``VDec.IR.PureOp.adc64
      | some ``VDec.IR.PureOp.csinc64
      | some ``VDec.IR.PureOp.extr64
      | some ``VDec.IR.PureOp.umaddl
      | some ``VDec.IR.PureOp.madd64 => true
      | _ => false
    let mkWpVal (newVal : Lean.Expr) : Lean.Expr :=
      let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0])
        (Lean.mkConst ``VDec.IR.Val) newVal env
      mkEnt Δs (mkNextWp newEnv)
    if !trivial && (uses >= 2 || isCarryOp) then
      let (vNm, hvNm) ← freshDagNames
      match reduced.cleanupAnnotations.getAppFnArgs with
      | (``VDec.IR.Val.i64, #[e]) =>
        let subTy ← Lean.Meta.withLocalDeclD vNm bv64 fun v => do
          let eqTy := Lean.mkApp3 (Lean.mkConst ``Eq [1]) bv64 v e
          Lean.Meta.withLocalDeclD hvNm eqTy fun hv =>
            Lean.Meta.mkForallFVars #[v, hv] (mkWpVal (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) v))
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
        let proof := Lean.mkAppN (Lean.mkConst ``wpOps_pure_bind64)
          #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, e, hEq, sub]
        g.assign proof
        let (_, sub') ← sub.mvarId!.introN 2 [vNm, hvNm]
        return some [sub']
      | (``VDec.IR.Val.i32, #[e]) =>
        let bv32 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
        let subTy ← Lean.Meta.withLocalDeclD vNm bv32 fun v => do
          let eqTy := Lean.mkApp3 (Lean.mkConst ``Eq [1]) bv32 v e
          Lean.Meta.withLocalDeclD hvNm eqTy fun hv =>
            Lean.Meta.mkForallFVars #[v, hv] (mkWpVal (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i32) v))
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
        let proof := Lean.mkAppN (Lean.mkConst ``wpOps_pure_bind32)
          #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, e, hEq, sub]
        g.assign proof
        let (_, sub') ← sub.mvarId!.introN 2 [vNm, hvNm]
        return some [sub']
      | _ => pure ()
    let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkWpVal reduced)
    let proof := Lean.mkAppN (Lean.mkConst ``wpOps_pure_val)
      #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, reduced, hEq, sub]
    g.assign proof
    return some [sub.mvarId!]
  | (``VDec.IR.Op.load, #[w, signExt, is64, addrIdx]) =>
    let wC := w.cleanupAnnotations
    if wC.isConstOf ``Arm64.MemWidth.B8 then
      let some addr := envGet64? addrIdx | return none
      if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
          return (← isPtsToByte? addr p).isSome) then
        let some (dq1, b1) ← isPtsToByte? addr p1 | return none
        let isSigned := signExt.cleanupAnnotations.isConstOf ``Bool.true
        let isOut64 := is64.cleanupAnnotations.isConstOf ``Bool.true
        let (lemNm, valE) :=
          match isSigned, isOut64 with
          | false, false =>
            (``wpOps_load8_u32_flat, Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i32)
              (Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 8) (Lean.mkNatLit 32) b1))
          | false, true =>
            (``wpOps_load8_u64_flat, Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64)
              (Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit 8) (Lean.mkNatLit 64) b1))
          | true, false =>
            (``wpOps_load8_s32_flat, Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i32)
              (Lean.mkApp3 (Lean.mkConst ``BitVec.signExtend) (Lean.mkNatLit 8) (Lean.mkNatLit 32) b1))
          | true, true =>
            (``wpOps_load8_s64_flat, Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64)
              (Lean.mkApp3 (Lean.mkConst ``BitVec.signExtend) (Lean.mkNatLit 8) (Lean.mkNatLit 64) b1))
        let hstep := Lean.mkAppN (Lean.mkConst lemNm)
          #[onExit, cfg, allocaBase, addrIdx, rest, env, K, addr, dq1, b1, mkReflFast bv64 addr]
        let valTy := Lean.mkConst ``VDec.IR.Val
        let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy valE env
        let newK := mkNextWp newEnv
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 p1) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
          #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, p1, newK, Q, hpull1, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
      return none
    if !wC.isConstOf ``Arm64.MemWidth.X64 then return none
    if !signExt.cleanupAnnotations.isConstOf ``Bool.false then return none
    if !is64.cleanupAnnotations.isConstOf ``Bool.true then return none
    let some addr := envGet64? addrIdx | return none
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
        return (← isPtsToLe? ``Arm64.leBytes64 addr p).isSome) then
      let some (dq1, v1) ← isPtsToLe? ``Arm64.leBytes64 addr p1 | return none
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_load64_flat)
        #[onExit, cfg, allocaBase, addrIdx, rest, env, K, addr, dq1, v1, mkReflFast bv64 addr]
      let valTy := Lean.mkConst ``VDec.IR.Val
      let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy
        (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) v1) env
      let newK := mkNextWp newEnv
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 p1) newK)
      let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
        #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, p1, newK, Q, hpull1, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    return none
  | (``VDec.IR.Op.loadQ, #[addrIdx]) =>
    let some addr := envGet64? addrIdx | return none
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
        return (← isPtsToLe? ``Arm64.leBytes128 addr p).isSome) then
      let some (dq1, v1) ← isPtsToLe? ``Arm64.leBytes128 addr p1 | return none
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_loadQ_flat)
        #[onExit, cfg, allocaBase, addrIdx, rest, env, K, addr, dq1, v1, mkReflFast bv64 addr]
      let valTy := Lean.mkConst ``VDec.IR.Val
      let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy
        (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.v128) v1) env
      let newK := mkNextWp newEnv
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 p1) newK)
      let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
        #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, p1, newK, Q, hpull1, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    return none
  | (``VDec.IR.Op.store, #[w, addrIdx, valIdx]) =>
    let wC := w.cleanupAnnotations
    if wC.isConstOf ``Arm64.MemWidth.B8 then
      let some addr := envGet64? addrIdx | return none
      let some vi := getNatLitFast? valIdx | return none
      let some vRaw := envArr[vi]? | return none
      let bv8 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)
      let some (b, hb) := (match vRaw.cleanupAnnotations.getAppFnArgs with
        | (``VDec.IR.Val.i32, #[x]) =>
          let b := Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 32) (Lean.mkNatLit 8) x
          some (b, mkReflFast bv8 b)
        | (``VDec.IR.Val.i64, #[x]) =>
          let b := Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 32) (Lean.mkNatLit 8)
            (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 32) x)
          some (b, mkReflFast bv8 b)
        | _ => none)
        | return none
      let bs1 := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) bv8 b (Lean.mkApp (Lean.mkConst ``List.nil [0]) bv8)
      let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr (Lean.mkConst ``Dfrac.full) bs1
      let newK := mkNextWp env
      if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr 1 p) then
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_store8_uninit_flat)
          #[onExit, cfg, allocaBase, addrIdx, valIdx, rest, env, K, addr, b, mkReflFast bv64 addr, hb]
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 r1) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
          #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, r1, newK, Q, hpull1, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
      if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
          let some (dq, _) ← isPtsToByte? addr p | return false
          isFullDq? dq) then
        let some (_, old) ← isPtsToByte? addr p1 | return none
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_store8_full_flat)
          #[onExit, cfg, allocaBase, addrIdx, valIdx, rest, env, K, addr, old, b, mkReflFast bv64 addr, hb]
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 r1) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
          #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, r1, newK, Q, hpull1, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
      return none
    if !wC.isConstOf ``Arm64.MemWidth.X64 then return none
    let some addr := envGet64? addrIdx | return none
    let some v := envGet64? valIdx | return none
    let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr (Lean.mkConst ``Dfrac.full)
      (Lean.mkApp (Lean.mkConst ``Arm64.leBytes64) v)
    let newK := mkNextWp env
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr 8 p) then
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_store64_uninit_flat)
        #[onExit, cfg, allocaBase, addrIdx, valIdx, rest, env, K, addr, v,
          mkReflFast bv64 addr, mkReflFast bv64 v]
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 r1) newK)
      let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
        #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, r1, newK, Q, hpull1, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
        let some (dq, _) ← isPtsToLe? ``Arm64.leBytes64 addr p | return false
        isFullDq? dq) then
      let some (_, old) ← isPtsToLe? ``Arm64.leBytes64 addr p1 | return none
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_store64_full_flat)
        #[onExit, cfg, allocaBase, addrIdx, valIdx, rest, env, K, addr, old, v,
          mkReflFast bv64 addr, mkReflFast bv64 v]
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 r1) newK)
      let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
        #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, r1, newK, Q, hpull1, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    return none
  | (``VDec.IR.Op.storeQ, #[addrIdx, valIdx]) =>
    let some addr := envGet64? addrIdx | return none
    let some v := envGet128? valIdx | return none
    let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr (Lean.mkConst ``Dfrac.full)
      (Lean.mkApp (Lean.mkConst ``Arm64.leBytes128) v)
    let newK := mkNextWp env
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr 16 p) then
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storeQ_uninit_flat)
        #[onExit, cfg, allocaBase, addrIdx, valIdx, rest, env, K, addr, v,
          mkReflFast bv64 addr, mkReflFast bv128 v]
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 r1) newK)
      let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
        #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, r1, newK, Q, hpull1, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
        let some (dq, _) ← isPtsToLe? ``Arm64.leBytes128 addr p | return false
        isFullDq? dq) then
      let some (_, old) ← isPtsToLe? ``Arm64.leBytes128 addr p1 | return none
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storeQ_full_flat)
        #[onExit, cfg, allocaBase, addrIdx, valIdx, rest, env, K, addr, old, v,
          mkReflFast bv64 addr, mkReflFast bv128 v]
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 r1) newK)
      let prf := ctx.mkApp ``VDec.V2.ipm_step_spatialG
        #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, r1, newK, Q, hpull1, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    return none
  | (``VDec.IR.Op.loadPair64, #[addrIdx]) =>
    let some addr1 := envGet64? addrIdx | return none
    let (addr2, ha2) := flatAddConst64 addr1 8
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
        return (← isPtsToLe? ``Arm64.leBytes64 addr1 p).isSome) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p =>
          return (← isPtsToLe? ``Arm64.leBytes64 addr2 p).isSome) then
        let some (dq1, v1) ← isPtsToLe? ``Arm64.leBytes64 addr1 p1 | return none
        let some (dq2, v2) ← isPtsToLe? ``Arm64.leBytes64 addr2 p2 | return none
        if !(dq1 == dq2 || (← Lean.Meta.isDefEq dq1 dq2)) then return none
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_loadPair64_flat)
          #[onExit, cfg, allocaBase, addrIdx, rest, env, K, addr1, addr2, dq1, v1, v2,
            mkReflFast bv64 addr1, ha2]
        let valTy := Lean.mkConst ``VDec.IR.Val
        let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy
          (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) v2)
          (Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy
            (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) v1) env)
        let newK := mkNextWp newEnv
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem2 n1 n2 p1 p2) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, p1, p2, newK, Q, hpull1, hpull2, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
    return none
  | (``VDec.IR.Op.loadPairQ, #[addrIdx]) =>
    let some addr1 := envGet64? addrIdx | return none
    let (addr2, ha2) := flatAddConst64 addr1 16
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
        return (← isPtsToLe? ``Arm64.leBytes128 addr1 p).isSome) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p =>
          return (← isPtsToLe? ``Arm64.leBytes128 addr2 p).isSome) then
        let some (dq1, v1) ← isPtsToLe? ``Arm64.leBytes128 addr1 p1 | return none
        let some (dq2, v2) ← isPtsToLe? ``Arm64.leBytes128 addr2 p2 | return none
        if !(dq1 == dq2 || (← Lean.Meta.isDefEq dq1 dq2)) then return none
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_loadPairQ_flat)
          #[onExit, cfg, allocaBase, addrIdx, rest, env, K, addr1, addr2, dq1, v1, v2,
            mkReflFast bv64 addr1, ha2]
        let valTy := Lean.mkConst ``VDec.IR.Val
        let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy
          (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.v128) v2)
          (Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy
            (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.v128) v1) env)
        let newK := mkNextWp newEnv
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem2 n1 n2 p1 p2) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, p1, p2, newK, Q, hpull1, hpull2, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
    return none
  | (``VDec.IR.Op.storePair64, #[addrIdx, val1Idx, val2Idx]) =>
    let some addr1 := envGet64? addrIdx | return none
    let some v1 := envGet64? val1Idx | return none
    let some v2 := envGet64? val2Idx | return none
    let (addr2, ha2) := flatAddConst64 addr1 8
    let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr1 (Lean.mkConst ``Dfrac.full)
      (Lean.mkApp (Lean.mkConst ``Arm64.leBytes64) v1)
    let r2 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr2 (Lean.mkConst ``Dfrac.full)
      (Lean.mkApp (Lean.mkConst ``Arm64.leBytes64) v2)
    let newK := mkNextWp env
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr1 8 p) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p => isUninitLen? addr2 8 p) then
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storePair64_uninit8_flat)
          #[onExit, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, addr1, addr2, v1, v2,
            mkReflFast bv64 addr1, ha2, mkReflFast bv64 v1, mkReflFast bv64 v2]
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem2 n1 n2 r1 r2) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
        let some (dq, _) ← isPtsToLe? ``Arm64.leBytes64 addr1 p | return false
        isFullDq? dq) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p => do
          let some (dq, _) ← isPtsToLe? ``Arm64.leBytes64 addr2 p | return false
          isFullDq? dq) then
        let some (_, o1) ← isPtsToLe? ``Arm64.leBytes64 addr1 p1 | return none
        let some (_, o2) ← isPtsToLe? ``Arm64.leBytes64 addr2 p2 | return none
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storePair64_full_flat)
          #[onExit, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, addr1, addr2, o1, o2, v1, v2,
            mkReflFast bv64 addr1, ha2, mkReflFast bv64 v1, mkReflFast bv64 v2]
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem2 n1 n2 r1 r2) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
    if let some (hName, p, rem, hpull) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr1 16 p) then
      let n1 := hName ++ "_0"; let n2 := hName ++ "_1"
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storePair64_uninit16_flat)
        #[onExit, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, addr1, addr2, v1, v2,
          mkReflFast bv64 addr1, ha2, mkReflFast bv64 v1, mkReflFast bv64 v2]
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem n1 n2 r1 r2) newK)
      let prf := Lean.mkAppN (Lean.mkConst ``ipm_step_spatial_split2G)
        #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem, p, r1, r2, newK, Q, hpull, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    return none
  | (``VDec.IR.Op.storePairQ, #[addrIdx, val1Idx, val2Idx]) =>
    let some addr1 := envGet64? addrIdx | return none
    let some v1 := envGet128? val1Idx | return none
    let some v2 := envGet128? val2Idx | return none
    let (addr2, ha2) := flatAddConst64 addr1 16
    let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr1 (Lean.mkConst ``Dfrac.full)
      (Lean.mkApp (Lean.mkConst ``Arm64.leBytes128) v1)
    let r2 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr2 (Lean.mkConst ``Dfrac.full)
      (Lean.mkApp (Lean.mkConst ``Arm64.leBytes128) v2)
    let newK := mkNextWp env
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr1 16 p) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p => isUninitLen? addr2 16 p) then
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storePairQ_uninit16_flat)
          #[onExit, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, addr1, addr2, v1, v2,
            mkReflFast bv64 addr1, ha2, mkReflFast bv128 v1, mkReflFast bv128 v2]
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem2 n1 n2 r1 r2) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
        let some (dq, _) ← isPtsToLe? ``Arm64.leBytes128 addr1 p | return false
        isFullDq? dq) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p => do
          let some (dq, _) ← isPtsToLe? ``Arm64.leBytes128 addr2 p | return false
          isFullDq? dq) then
        let some (_, o1) ← isPtsToLe? ``Arm64.leBytes128 addr1 p1 | return none
        let some (_, o2) ← isPtsToLe? ``Arm64.leBytes128 addr2 p2 | return none
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storePairQ_full_flat)
          #[onExit, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, addr1, addr2, o1, o2, v1, v2,
            mkReflFast bv64 addr1, ha2, mkReflFast bv128 v1, mkReflFast bv128 v2]
        let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem2 n1 n2 r1 r2) newK)
        let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
          #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep, sub]
        g.assign prf
        return some [sub.mvarId!]
    if let some (hName, p, rem, hpull) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr1 32 p) then
      let n1 := hName ++ "_0"; let n2 := hName ++ "_1"
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_storePairQ_uninit32_flat)
        #[onExit, cfg, allocaBase, addrIdx, val1Idx, val2Idx, rest, env, K, addr1, addr2, v1, v2,
          mkReflFast bv64 addr1, ha2, mkReflFast bv128 v1, mkReflFast bv128 v2]
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode2 rem n1 n2 r1 r2) newK)
      let prf := Lean.mkAppN (Lean.mkConst ``ipm_step_spatial_split2G)
        #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem, p, r1, r2, newK, Q, hpull, hstep, sub]
      g.assign prf
      return some [sub.mvarId!]
    return none
  | _ => return none

/-- Step one IR op: handles pure ops and flat-offset `load`/`loadQ`/`store`/`storeQ`/`loadPair64`/
    `loadPairQ`/`storePair64`/`storePairQ` in O(1) without `dsimpIrGoal` or `SimpTheorems` rebuilds,
    falling back to `wp_step` only for unhandled memory widths (`W8`/`W16`/`W32`). Stops cleanly at
    `ops = []` or `.call`. -/
elab "v2_step_flat" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let stop ← g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let some (_, _, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? ty | return true
    let Qw ← Lean.Meta.whnfR Q
    match Qw.getAppFnArgs with
    | (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, _, _]) =>
      let opsC := ops.cleanupAnnotations
      if opsC.isAppOfArity ``List.nil 1 then return true
      if opsC.isAppOfArity ``List.cons 3 then
        let hd := (opsC.getArg! 1).cleanupAnnotations
        if hd.isAppOf ``VDec.IR.Op.call then return true
      return false
    | _ => return true
  if stop then
    throwError "v2_step_flat: reached empty ops list or call"
  if let some gs ← tryFlatPairStep? g then
    Lean.Elab.Tactic.replaceMainGoal gs
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| wp_step))

/-- Repeatedly run `tryFlatPairStep?` in a tight Lean loop (zero per-step tactic elaboration),
    falling back to `wp_step` for unhandled memory widths (`W8`/`W16`/`W32`), until hitting a call
    or empty ops list. -/
elab "v2_steps_flat" : tactic => do
  for _ in [0:1000] do
    let g ← Lean.Elab.Tactic.getMainGoal
    let stop ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let some (_, _, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? ty | return true
      let Qw ← Lean.Meta.whnfR Q
      match Qw.getAppFnArgs with
      | (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, _, _]) =>
        let opsC := ops.cleanupAnnotations
        if opsC.isAppOfArity ``List.nil 1 then return true
        if opsC.isAppOfArity ``List.cons 3 then
          let hd := (opsC.getArg! 1).cleanupAnnotations
          if hd.isAppOf ``VDec.IR.Op.call then return true
        return false
      | _ => return true
    if stop then break
    if let some gs ← tryFlatPairStep? g then
      Lean.Elab.Tactic.replaceMainGoal gs
    else
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| wp_step))
      catch _ =>
        break

/-! ## 10. Shared `Completed51Point`, Field Arithmetic, & Inlined `to_bytes` Packing Helpers -/

theorem lit_bias16_0_movk :
    ((18446744073709551312#64 &&& 281474976710655#64) ||| 35747322042253312#64) = bias16_0 := rfl
theorem lit_bias16_k : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
theorem lit_mask51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
theorem zext64_19 : (19#32 : BitVec 32).zeroExtend 64 = 19#64 := rfl
theorem zext64_trunc32_19 : (BitVec.truncate 32 19#64).zeroExtend 64 = 19#64 := rfl
theorem bv64_shl1_eq_add (x : BitVec 64) : x <<< 1 = x + x := by bv_omega
theorem sub_add_eq_add_sub (a b c : BitVec 64) : (a - b) + c = a + c - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) c,
      ← BitVec.add_assoc]

theorem ptsTo_completed51_u64x20 (p : BitVec 64) (dq : Dfrac) (c : Completed51Point) :
    ptsTo p dq (completed51Bytes c) =
      (ptsTo p dq (leBytes64 c.X.l0) ∗ ptsTo (p + 8#64) dq (leBytes64 c.X.l1) ∗
       ptsTo (p + 16#64) dq (leBytes64 c.X.l2) ∗ ptsTo (p + 24#64) dq (leBytes64 c.X.l3) ∗
       ptsTo (p + 32#64) dq (leBytes64 c.X.l4) ∗
       ptsTo (p + 40#64) dq (leBytes64 c.Y.l0) ∗ ptsTo (p + 48#64) dq (leBytes64 c.Y.l1) ∗
       ptsTo (p + 56#64) dq (leBytes64 c.Y.l2) ∗ ptsTo (p + 64#64) dq (leBytes64 c.Y.l3) ∗
       ptsTo (p + 72#64) dq (leBytes64 c.Y.l4) ∗
       ptsTo (p + 80#64) dq (leBytes64 c.Z.l0) ∗ ptsTo (p + 88#64) dq (leBytes64 c.Z.l1) ∗
       ptsTo (p + 96#64) dq (leBytes64 c.Z.l2) ∗ ptsTo (p + 104#64) dq (leBytes64 c.Z.l3) ∗
       ptsTo (p + 112#64) dq (leBytes64 c.Z.l4) ∗
       ptsTo (p + 120#64) dq (leBytes64 c.T.l0) ∗ ptsTo (p + 128#64) dq (leBytes64 c.T.l1) ∗
       ptsTo (p + 136#64) dq (leBytes64 c.T.l2) ∗ ptsTo (p + 144#64) dq (leBytes64 c.T.l3) ∗
       ptsTo (p + 152#64) dq (leBytes64 c.T.l4)) := by
  have hl : ∀ f : Fe51, (fe51Bytes f).length = 40 := length_fe51Bytes
  unfold completed51Bytes
  rw [ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl])]
  simp only [List.length_append, hl, Nat.reduceAdd]
  rw [fe51Bytes_eq_u64x5, fe51Bytes_eq_u64x5, fe51Bytes_eq_u64x5, fe51Bytes_eq_u64x5]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem completed51Uninit160_split16 (p : BitVec 64) :
    ptsToUninit p 160 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
      ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
      ptsToUninit (p + 144#64) 16 := by
  refine Entails.of_eq ?_
  rw [show (160 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem bv8_eq_of_bits {x y : BitVec 8}
    (h : ∀ b < 8, x.getLsbD b = y.getLsbD b) : x = y :=
  BitVec.eq_of_getLsbD_eq h

theorem trunc8_trunc32 (x : BitVec 64) : (x.truncate 32).truncate 8 = x.truncate 8 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide)]

theorem trunc8_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply bv8_eq_of_bits; intro b hb; simp [hb, show b < 32 by omega]

theorem trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]

theorem vdec64_byte6 (u0 u1 : BitVec 64) :
    (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8 =
      (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8 := by
  dsimp only [Arm64.evalBitfield]; apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mask51, show (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false from rfl]

theorem vdec64_byte12 (u1 u2 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8 =
      (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

theorem vdec64_byte19 (u2 u3 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8 =
      (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

theorem vdec64_byte25 (u3 u4 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8 =
      (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

theorem vdec64_byte31 (u4 : BitVec 64) :
    (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8 =
      ((u4 &&& mask51) >>> 44).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.evalBitfield, mask51]

theorem vdec64_byte31_signed (u4 : BitVec 64) (neg : Bool) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 32 |||
      ((if neg then (1#64 : BitVec 64) else 0#64).truncate 32 <<< 7)).truncate 8 =
      (((u4 &&& mask51) >>> 44).truncate 8 ||| if neg then 0x80#8 else 0x00#8) := by
  cases neg <;> {
    apply bv8_eq_of_bits; intro b hb
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Arm64.evalBitfield, mask51]
  }

theorem fe51_pack_eq_natToLeBytes (fe : Fe51) (hw : Fe51Wide fe) :
    let w := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let q := fe51Quot w
    let u0 := w.l0 + q * 19#64
    let u1 := w.l1 + (u0 >>> 51)
    let u2 := w.l2 + (u1 >>> 51)
    let u3 := w.l3 + (u2 >>> 51)
    let u4 := w.l4 + (u3 >>> 51)
    packLimbs51ToBytes32
      ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ =
      natToLeBytes 32 (fe51ToFp fe) := by
  simpa only [fe51ToBytesPure, fe51CanonLimbs, fe51CanonFromWeak] using
    fe51ToBytesPure_eq_natToLeBytes hw

theorem uninit32_split_q4 (p : BitVec 64) :
    ptsToUninit p 32 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem uninit8_split_bytes (p : BitVec 64) :
    ptsToUninit p 8 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
      ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗ ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 := by
  refine Entails.of_eq ?_
  rw [show (8 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem uninit8_split_bytes_off (p : BitVec 64) (off : Nat) :
    ptsToUninit (p + BitVec.ofNat 64 off) 8 ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 1)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 2)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 3)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 4)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 5)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 6)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 7)) 1 := by
  have h := uninit8_split_bytes (p + BitVec.ofNat 64 off)
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

theorem ptsTo_join8 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗
    ptsTo (p + 2#64) .full [b2] ∗ ptsTo (p + 3#64) .full [b3] ∗
    ptsTo (p + 4#64) .full [b4] ∗ ptsTo (p + 5#64) .full [b5] ∗
    ptsTo (p + 6#64) .full [b6] ∗ ptsTo (p + 7#64) .full [b7] ⊢
      ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  refine Entails.of_eq ?_
  change _ = ptsTo p .full ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ ([b5] ++ ([b6] ++ [b7])))))))
  iterate 7 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc]; rfl

theorem ptsTo_join8_off (p : BitVec 64) (off : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (p + BitVec.ofNat 64 off) .full [b0] ∗ ptsTo (p + BitVec.ofNat 64 (off + 1)) .full [b1] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 2)) .full [b2] ∗ ptsTo (p + BitVec.ofNat 64 (off + 3)) .full [b3] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 4)) .full [b4] ∗ ptsTo (p + BitVec.ofNat 64 (off + 5)) .full [b5] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 6)) .full [b6] ∗ ptsTo (p + BitVec.ofNat 64 (off + 7)) .full [b7] ⊢
      ptsTo (p + BitVec.ofNat 64 off) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h := ptsTo_join8 (p + BitVec.ofNat 64 off) b0 b1 b2 b3 b4 b5 b6 b7
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

theorem ptsTo_join_q4 (p : BitVec 64) (q0 q1 q2 q3 : List (BitVec 8))
    (h0 : q0.length = 8) (h1 : q1.length = 8) (h2 : q2.length = 8) (h3 : q3.length = 8) :
    ptsTo p .full q0 ∗ ptsTo (p + 8#64) .full q1 ∗
    ptsTo (p + 16#64) .full q2 ∗ ptsTo (p + 24#64) .full q3 ⊢
      ptsTo p .full (q0 ++ q1 ++ q2 ++ q3) := by
  refine Entails.of_eq ?_
  rw [List.append_assoc, List.append_assoc,
      AtomSep.ptsTo_append (by simp [h0, h1, h2, h3]), h0,
      AtomSep.ptsTo_append (by simp [h1, h2, h3]), h1,
      AtomSep.ptsTo_append (by simp [h2, h3]), h2]
  simp only [BitVec.add_assoc]; rfl

private theorem byte0_mask51 (u : BitVec 64) :
    u.truncate 8 = (u &&& mask51).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mask51]

private theorem byte_shift_mask51 (u : BitVec 64) (s : Nat) (hs : s ≤ 43) :
    (u >>> s).truncate 8 = ((u &&& mask51) >>> s).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  have hsb : s + b < 51 := by omega
  have hm : ∀ k : Fin 51, mask51.getLsbD k.val = true := by decide
  have hm' : mask51.getLsbD (s + b) = true := hm ⟨s + b, hsb⟩
  simp [BitVec.truncate_eq_setWidth, hb, hm']

theorem pack32_plain_eq (u0 u1 u2 u3 u4 : BitVec 64) :
    [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
     (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
     (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
     (u1 >>> 5).truncate 8] ++
    [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
     (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
    [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
     (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
    [(u3 >>> 39).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
     (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
     (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8] =
    packLimbs51ToBytes32
      ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ := by
  simp only [List.cons_append, List.nil_append]; dsimp only [packLimbs51ToBytes32]
  rw [byte0_mask51 u0, byte_shift_mask51 u0 8 (by decide), byte_shift_mask51 u0 16 (by decide),
      byte_shift_mask51 u0 24 (by decide), byte_shift_mask51 u0 32 (by decide), byte_shift_mask51 u0 40 (by decide),
      vdec64_byte6 u0 u1, byte_shift_mask51 u1 5 (by decide), byte_shift_mask51 u1 13 (by decide),
      byte_shift_mask51 u1 21 (by decide), byte_shift_mask51 u1 29 (by decide), byte_shift_mask51 u1 37 (by decide),
      vdec64_byte12 u1 u2, byte_shift_mask51 u2 2 (by decide), byte_shift_mask51 u2 10 (by decide),
      byte_shift_mask51 u2 18 (by decide), byte_shift_mask51 u2 26 (by decide), byte_shift_mask51 u2 34 (by decide),
      byte_shift_mask51 u2 42 (by decide), vdec64_byte19 u2 u3, byte_shift_mask51 u3 7 (by decide),
      byte_shift_mask51 u3 15 (by decide), byte_shift_mask51 u3 23 (by decide), byte_shift_mask51 u3 31 (by decide),
      byte_shift_mask51 u3 39 (by decide), vdec64_byte25 u3 u4, byte_shift_mask51 u4 4 (by decide),
      byte_shift_mask51 u4 12 (by decide), byte_shift_mask51 u4 20 (by decide), byte_shift_mask51 u4 28 (by decide),
      byte_shift_mask51 u4 36 (by decide), vdec64_byte31 u4]

end LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
