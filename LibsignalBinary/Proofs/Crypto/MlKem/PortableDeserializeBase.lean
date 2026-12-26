/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CryptoV5MlKemPortDeser1Decomp
import GeneratedLean.VDec.CryptoV5MlKemPortDeser2Decomp

/-!
# `PortableVector::deserialize_{4, 5, 11}` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase`)

Proves `0-sorry` `AbiCallOk` contracts and `CryptoGames.MLKEM.byteDecodeRaw` bit-unpacking bridges
for `PortableVector::deserialize_4` and `PortableVector::deserialize_5`, plus the specification and
symbol wrapper for `PortableVector::deserialize_11` in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp Entails ptsTo ptsTo_append ptsToUninit ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (bytesToBits byteDecodeRaw)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
)
open GeneratedLean.VDec.CryptoV5MlKemPortDeser1Decomp (
  cryptoMlKemPortDeser1_cc cryptoMlKemPortDeser1_ccTable cryptoMlKemPortDeser1_hints
  cryptoMlKemPortDeser1_l1
)
open GeneratedLean.VDec.CryptoV5MlKemPortDeser2Decomp (
  cryptoMlKemPortDeser2_cc cryptoMlKemPortDeser2_ccTable cryptoMlKemPortDeser2_hints
  cryptoMlKemPortDeser2_l1
)

/-- Symbol name of `PortableVector::deserialize_4`. -/
@[expose] def deserialize4Sym : String :=
  "_RNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4"

/-- Symbol name of `PortableVector::deserialize_5`. -/
@[expose] def deserialize5Sym : String :=
  "_RNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5"

/-- Symbol name of `PortableVector::deserialize_11`. -/
@[expose] def deserialize11Sym : String :=
  "_RNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11"

/-- Pure 16-coefficient `d`-bit chunk decoder matching `ByteDecode_d` on one 16-lane vector. -/
@[expose] def decodeCoeff16 (d : Nat) (bs : List (BitVec 8)) (i : Nat) : BitVec 16 :=
  let bits := bytesToBits bs
  BitVec.ofNat 16 ((List.range d).foldl (fun acc k => acc ||| (bits.getD (i * d + k) 0 <<< k)) 0)

/-- 32-byte little-endian `i16[16]` output buffer of `PortableVector::deserialize_d`. -/
@[expose] def deserializeChunk16Bytes (d : Nat) (bs : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range 16).map fun i => leBytes16 (decodeCoeff16 d bs i)).flatten

@[simp] theorem deserializeChunk16Bytes_length (d : Nat) (bs : List (BitVec 8)) :
    (deserializeChunk16Bytes d bs).length = 32 := by
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  unfold deserializeChunk16Bytes; rw [hr]; simp [leBytes16]

/-! ## 0. Bit-Level Characterization of `decodeCoeff16` & `byteDecodeRaw` -/

private theorem testBit_and_one_shift_nat (x s r : Nat) :
    Nat.testBit ((x &&& 1) <<< s) r = (decide (r = s) && Nat.testBit x 0) := by
  by_cases hrs : r = s
  · subst hrs; rw [Nat.testBit_shiftLeft]; simp
  · by_cases hlt : r < s
    · simp [Nat.testBit_shiftLeft, show ¬ (r ≥ s) by omega, hrs]
    · have hone : Nat.testBit 1 (r - s) = false := by
        rcases h : r - s with _ | k
        · omega
        · simp [Nat.testBit, Nat.shiftRight_succ_inside]
      rw [Nat.testBit_shiftLeft]
      simp only [show r ≥ s by omega, decide_true, Bool.true_and, hrs, decide_false, Bool.false_and]
      rw [Nat.testBit_and, hone, Bool.and_false]

private theorem testBit_foldl_range_or_shift (f : Nat → Nat) :
    ∀ (m init r : Nat),
      Nat.testBit ((List.range m).foldl (fun acc k => acc ||| ((f k &&& 1) <<< k)) init) r =
        (Nat.testBit init r || (decide (r < m) && Nat.testBit (f r) 0))
  | 0, init, r => by simp
  | m + 1, init, r => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.testBit_or, testBit_foldl_range_or_shift f m init r, testBit_and_one_shift_nat (f m) m r]
    by_cases hrm : r = m
    · subst hrm; simp
    · by_cases hlt : r < m <;> simp [hrm, hlt, show r < m + 1 ↔ r < m by omega]

private theorem foldl_range_congr {α : Type _} (m : Nat) (f g : α → Nat → α) (init : α)
    (hfg : ∀ acc k, k < m → f acc k = g acc k) :
    (List.range m).foldl f init = (List.range m).foldl g init := by
  induction m generalizing init with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
        List.foldl_nil, List.foldl_nil, ih init (fun acc k hk => hfg acc k (by omega))]
    exact hfg _ n (by omega)

private theorem bytesToBits_getD_lt (bs : List (BitVec 8)) (idx : Nat) (hidx : idx < 8 * bs.length) :
    (bytesToBits bs).getD idx 0 = (((bs.getD (idx / 8) 0#8).toNat >>> (idx % 8)) &&& 1) := by
  unfold bytesToBits
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hidx, ↓reduceDIte, Option.getD_some]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- Exact bit-level characterization of `decodeCoeff16 d bs i`. -/
theorem getLsbD_decodeCoeff16 (d : Nat) (bs : List (BitVec 8)) (i r : Nat)
    (hd : d ≤ 16) (hlen : i * d + d ≤ 8 * bs.length) :
    (decodeCoeff16 d bs i).getLsbD r =
      (decide (r < d) && (bs.getD ((i * d + r) / 8) 0#8).getLsbD ((i * d + r) % 8)) := by
  by_cases hr16 : r < 16
  · dsimp only [decodeCoeff16]
    let g : Nat → Nat := fun k => (bs.getD ((i * d + k) / 8) 0#8).toNat >>> ((i * d + k) % 8)
    have hfold :
        (List.range d).foldl (fun acc k => acc ||| ((bytesToBits bs).getD (i * d + k) 0 <<< k)) 0 =
        (List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0 :=
      foldl_range_congr d _ _ 0 fun _ k hk => by rw [bytesToBits_getD_lt bs (i * d + k) (by omega)]
    rw [hfold, BitVec.getLsbD_ofNat, testBit_foldl_range_or_shift g d 0 r]
    simp only [hr16, decide_true, Bool.true_and, Nat.zero_testBit, Bool.false_or]
    by_cases hrd : r < d
    · simp only [hrd, decide_true, Bool.true_and, g, Nat.testBit_shiftRight, Nat.add_zero, BitVec.getLsbD]
    · simp [hrd]
  · dsimp only [decodeCoeff16]
    simp [BitVec.getLsbD_ofNat, hr16, show ¬ (r < d) by omega]

/-- Slice correspondence between `decodeCoeff16 d` on chunk `c` (`2 * d` bytes) and `byteDecodeRaw d`. -/
theorem decodeCoeff16_chunk_toNat_eq_byteDecodeRaw (d : Nat) (bs : List (BitVec 8))
    (c i : Nat) (hd : d ≤ 16) (hi : i < 16) (hc : 16 * c + i < 256)
    (hlen : 2 * d * (c + 1) ≤ bs.length) :
    (decodeCoeff16 d ((bs.drop (2 * d * c)).take (2 * d)) i).toNat =
      (byteDecodeRaw d bs).getD (16 * c + i) 0 := by
  have h16d : 16 * d * c = 8 * (2 * d * c) := by rw [show 16 * d = 8 * (2 * d) by omega, Nat.mul_assoc]
  have hlen_split : 2 * d * c + 2 * d ≤ bs.length := by rw [Nat.mul_succ] at hlen; omega
  have hid_le : i * d + d ≤ 16 * d := by
    have := Nat.mul_le_mul_right d (show i + 1 ≤ 16 by omega); rw [Nat.succ_mul] at this; omega
  have hc_mul : (16 * c + i) * d = 16 * d * c + i * d := by rw [Nat.add_mul, Nat.mul_right_comm 16 c d]
  have hbs8 : 16 * d * c + 16 * d ≤ 8 * bs.length := by omega
  let sub := (bs.drop (2 * d * c)).take (2 * d)
  have hsub_len : sub.length = 2 * d := by simp only [sub, List.length_take, List.length_drop]; omega
  dsimp only [decodeCoeff16, byteDecodeRaw]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hc, ↓reduceDIte, Option.getD_some]
  have hfold_eq :
      (List.range d).foldl (fun acc k => acc ||| ((bytesToBits sub).getD (i * d + k) 0 <<< k)) 0 =
      (List.range d).foldl (fun acc k => acc ||| ((bytesToBits bs).getD ((16 * c + i) * d + k) 0 <<< k)) 0 := by
    refine foldl_range_congr d _ _ 0 fun _ k hk => ?_
    rw [bytesToBits_getD_lt sub (i * d + k) (by omega),
        bytesToBits_getD_lt bs ((16 * c + i) * d + k) (by omega),
        show ((16 * c + i) * d + k) / 8 = 2 * d * c + (i * d + k) / 8 by omega,
        show ((16 * c + i) * d + k) % 8 = (i * d + k) % 8 by omega,
        show sub.getD ((i * d + k) / 8) 0#8 = bs.getD (2 * d * c + (i * d + k) / 8) 0#8 by
          simp [sub, List.getD_eq_getElem?_getD, List.getElem?_drop, show (i * d + k) / 8 < 2 * d by omega]]
  change (BitVec.ofNat 16
      ((List.range d).foldl (fun acc k => acc ||| ((bytesToBits sub).getD (i * d + k) 0 <<< k)) 0)).toNat = _
  rw [hfold_eq, BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  let g : Nat → Nat := fun k => (bs.getD (((16 * c + i) * d + k) / 8) 0#8).toNat >>> (((16 * c + i) * d + k) % 8)
  have hfold_g :
      (List.range d).foldl (fun acc k => acc ||| ((bytesToBits bs).getD ((16 * c + i) * d + k) 0 <<< k)) 0 =
      (List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0 :=
    foldl_range_congr d _ _ 0 fun _ k hk => by rw [bytesToBits_getD_lt bs ((16 * c + i) * d + k) (by omega)]
  rw [hfold_g]; by_contra hge
  have hpos : ((List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0) ≠ 0 := by omega
  have hlog : 16 ≤ Nat.log2 ((List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0) :=
    (Nat.le_log2 hpos).mpr (by omega)
  have htb := Nat.testBit_log2 hpos
  rw [testBit_foldl_range_or_shift g d 0] at htb
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at htb; omega

/-! ## 1. `PortableVector::deserialize_4` (`0-sorry`, ProofLib V5) -/

/-- Explicit 8-byte → 32-byte nibble unpacker executed by `PortableVector::deserialize_4`. -/
@[expose] def deserialize4Out (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : List (BitVec 8) :=
  leBytes16 ((b0 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b0 >>> 4).zeroExtend 16) ++
  leBytes16 ((b1 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b1 >>> 4).zeroExtend 16) ++
  leBytes16 ((b2 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b2 >>> 4).zeroExtend 16) ++
  leBytes16 ((b3 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b3 >>> 4).zeroExtend 16) ++
  leBytes16 ((b4 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b4 >>> 4).zeroExtend 16) ++
  leBytes16 ((b5 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b5 >>> 4).zeroExtend 16) ++
  leBytes16 ((b6 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b6 >>> 4).zeroExtend 16) ++
  leBytes16 ((b7 &&& 0xf#8).zeroExtend 16) ++ leBytes16 ((b7 >>> 4).zeroExtend 16)

/-- AAPCS64 contract for `PortableVector::deserialize_4(bytes: &[u8]) -> PortableVector` (`x8` sret). -/
@[expose] def deserialize4Spec (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜8 ≤ rb.x1.toNat⌝ ∗
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
    ptsTo rb.x8 .full (deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7)

#derive_abi_frames deserialize4Spec

private theorem ptsToUninit_32_split16 (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 2 ∗ ptsToUninit (p + 4#64) 2 ∗ ptsToUninit (p + 6#64) 2 ∗
       ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 2 ∗ ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 2 ∗
       ptsToUninit (p + 16#64) 2 ∗ ptsToUninit (p + 18#64) 2 ∗ ptsToUninit (p + 20#64) 2 ∗ ptsToUninit (p + 22#64) 2 ∗
       ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 2 ∗ ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 2) := by
  have h8 : ∀ q : BitVec 64, ptsToUninit q 8 =
      (ptsToUninit q 2 ∗ ptsToUninit (q + 2#64) 2 ∗ ptsToUninit (q + 4#64) 2 ∗ ptsToUninit (q + 6#64) 2) := fun q => by
    rw [show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_add (by decide),
        show (4 : Nat) = 2 + 2 from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; sep_perm
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide),
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, h8]; sep_perm

private theorem bv16_eq_of_bits {a b : BitVec 16} (h : ∀ r < 16, a.getLsbD r = b.getLsbD r) : a = b :=
  BitVec.eq_of_getLsbD_eq h

private def markDeadBlock3Hints (hints : Arm64AtomHints) : Arm64AtomHints :=
  { hints with
    blocks := hints.blocks.mapIdx fun i b => if i == 3 then { b with insnsLen := 0, dead := true } else b
    callees := []
    syms := [] }

private def markDeadBlock3Fn (fn : V4Fn) : V4Fn :=
  { fn with
    blocks := fn.blocks.mapIdx fun i b => if i == 3 then { params := [], ops := [], term := .unreachable } else b }

private theorem liveVeneers_of_noLiveCalls (atom : AtomSep.ObjLink.CodeAtom)
    (hints : Arm64AtomHints) (pl : LinkPlacement)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true) :
    (AtomSep.emp : SepProp) ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  exfalso
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, Bool.not_true, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at hall
  rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
  have hbad := hall b hb
  simp [hnd, hlo, hhi] at hbad

private theorem ptsTo_cons_split (q : BitVec 64) (dq : Dfrac) (b b' : BitVec 8)
    (bs : List (BitVec 8)) (h : bs.length ≤ 16) :
    ptsTo q dq (b :: b' :: bs) = (ptsTo q dq [b] ∗ ptsTo (q + 1#64) dq (b' :: bs)) := by
  have := ptsTo_append (addr := q) (dq := dq) (bs1 := [b]) (bs2 := b' :: bs) (by simp; omega)
  simpa using this

private theorem ptsTo_32_merge16 (p : BitVec 64) (dq : Dfrac)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 16) :
    (ptsTo p dq (leBytes16 c0) ∗ ptsTo (p + 2#64) dq (leBytes16 c1) ∗
     ptsTo (p + 4#64) dq (leBytes16 c2) ∗ ptsTo (p + 6#64) dq (leBytes16 c3) ∗
     ptsTo (p + 8#64) dq (leBytes16 c4) ∗ ptsTo (p + 10#64) dq (leBytes16 c5) ∗
     ptsTo (p + 12#64) dq (leBytes16 c6) ∗ ptsTo (p + 14#64) dq (leBytes16 c7) ∗
     ptsTo (p + 16#64) dq (leBytes16 c8) ∗ ptsTo (p + 18#64) dq (leBytes16 c9) ∗
     ptsTo (p + 20#64) dq (leBytes16 c10) ∗ ptsTo (p + 22#64) dq (leBytes16 c11) ∗
     ptsTo (p + 24#64) dq (leBytes16 c12) ∗ ptsTo (p + 26#64) dq (leBytes16 c13) ∗
     ptsTo (p + 28#64) dq (leBytes16 c14) ∗ ptsTo (p + 30#64) dq (leBytes16 c15)) ⊢
    ptsTo p dq (leBytes16 c0 ++ leBytes16 c1 ++ leBytes16 c2 ++ leBytes16 c3 ++
                leBytes16 c4 ++ leBytes16 c5 ++ leBytes16 c6 ++ leBytes16 c7 ++
                leBytes16 c8 ++ leBytes16 c9 ++ leBytes16 c10 ++ leBytes16 c11 ++
                leBytes16 c12 ++ leBytes16 c13 ++ leBytes16 c14 ++ leBytes16 c15) := by
  have hlen : ∀ c : BitVec 16, (leBytes16 c).length = 2 := fun c => by simp [leBytes16]
  repeat rw [ptsTo_append (by simp [hlen])]
  simp only [List.length_append, hlen]
  sep_perm

private theorem deser_and_eq (b : BitVec 8) (m : Nat) (h : m = 15 ∨ m = 31) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) &&& BitVec.ofNat 32 m)) =
      (b &&& BitVec.ofNat 8 m).zeroExtend 16 := by
  rcases h with rfl | rfl <;>
  · apply bv16_eq_of_bits; intro r hr
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp

private theorem deser_shr_eq (b : BitVec 8) (s : Nat) (h : s = 3 ∨ s = 4) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) >>> s)) =
      (b >>> s).zeroExtend 16 := by
  rcases h with rfl | rfl <;>
  · apply bv16_eq_of_bits; intro r hr
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp

private theorem deser_shr_and31_eq (b : BitVec 8) (s : Nat) (h : s = 1 ∨ s = 2) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) >>> s &&& 31#32)) =
      ((b >>> s) &&& 0x1f#8).zeroExtend 16 := by
  rcases h with rfl | rfl <;>
  · apply bv16_eq_of_bits; intro r hr
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp

private theorem deser5_ins_eq (a b : BitVec 8) (pos w s : Nat) (m : BitVec 8)
    (h : (pos = 3 ∧ w = 2 ∧ s = 5 ∧ m = 0x03#8) ∨
         (pos = 1 ∧ w = 4 ∧ s = 7 ∧ m = 0x0f#8) ∨
         (pos = 4 ∧ w = 1 ∧ s = 4 ∧ m = 0x01#8) ∨
         (pos = 2 ∧ w = 3 ∧ s = 6 ∧ m = 0x07#8)) :
    BitVec.truncate 16 (BitVec.zeroExtend 64
      (bvInsertBits pos w (BitVec.truncate 32 (BitVec.zeroExtend 64 a) >>> s)
        (BitVec.truncate 32 (BitVec.zeroExtend 64 b)))) =
      ((a >>> s).zeroExtend 16) ||| (((b &&& m).zeroExtend 16) <<< pos) := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · apply bv16_eq_of_bits; intro r hr
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp [bvInsertBits]

private def deser4Hints : Arm64AtomHints := markDeadBlock3Hints cryptoMlKemPortDeser1_hints
private def deser4Fn : V4Fn := markDeadBlock3Fn cryptoMlKemPortDeser1_l1

private theorem deser4_atom_ok_dead3 :
    checkArm64Atom
      rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom
      cryptoMlKemPortDeser1_ccTable deser4Hints deser4Fn = true := by
  decide +kernel

theorem deserialize4_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom.id)
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl)
      (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty
      (fun _ => pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom.id)
      cryptoMlKemPortDeser1_ccTable
  let v4Spec : V4CallSpec SepProp :=
    { cc := deser4Fn.cc
      pre := fun args => match args with
        | [Val.int .w64 sret, Val.int .w64 x0, Val.int .w64 x1] =>
            ⌜8 ≤ x1.toNat⌝ ∗ ptsTo x0 dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗ ptsToUninit sret 32
        | _ => ⌜False⌝
      post := fun args _ => match args with
        | [Val.int .w64 sret, Val.int .w64 x0, Val.int .w64 _] =>
            ptsTo x0 dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
            ptsTo sret .full (deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7)
        | _ => ⌜False⌝ }
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 16) (sym := 0)
    (ccId := deser4Fn.cc) (cc := cryptoMlKemPortDeser1_cc) (fn := deser4Fn) (spec := v4Spec)
    (fun _ _ _ _ _ h => False.elim h) rfl rfl
    (fun envCtx _ _ _ _ => (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit _ pl (CodeAtomLoaded _ pl) cryptoMlKemPortDeser1_ccTable cryptoMlKemPortDeser1_cc
      deser4Hints deser4Fn envCtx 0 (fun _ => 0)
      (by decide) (fun _ h => h) (by decide) Entails.rfl
      (AtomSep.Entails.trans (by sep_cancel) (liveVeneers_of_noLiveCalls _ _ pl (by decide)))
      deser4_atom_ok_dead3 (fun _ _ => Nat.le_refl _)
      (fun _ _ _ _ hmem => False.elim (List.not_mem_nil hmem))).forget) ?_
  intro args
  dsimp only [v4Spec]; split
  · rename_i sret x0 x1
    change BitVec 64 at sret x0 x1
    refine AtomSep.pure_sepConj_elim_left fun hx1 => ?_
    simp only [ptsTo_cons_split, List.length_cons, List.length_nil, Nat.reduceLeDiff, BitVec.add_assoc]
    rw [ptsToUninit_32_split16 sret]
    prog_inline; intro ab _
    prog_enter; prog_steps
    prog_branch_grind
    · prog_enter; prog_steps
      prog_branch_grind
      · prog_enter; prog_steps 128
        simp only [Val.encodeLE, deser_and_eq _ 15 (by decide), deser_shr_eq _ 4 (by decide), deserialize4Out]
        refine AtomSep.Entails.trans (by sep_perm)
          (AtomSep.sepConj_mono Entails.rfl (ptsTo_32_merge16 sret .full ..))
  · exact AtomSep.pure_elim False.elim

theorem deserialize4_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [AtomSep.SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl)
    (hsym : pl.symAddr deserialize4Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom.id := by decide)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize4Sym) ctx
      (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (deserialize4_atom_ok onExit pl dq b0 b1 b2 b3 b4 b5 b6 b7)

/-- `deserialize4Out` matches `deserializeChunk16Bytes 4` on the 8 input bytes. -/
theorem deserialize4Out_eq_chunk (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7 =
      deserializeChunk16Bytes 4 [b0, b1, b2, b3, b4, b5, b6, b7] := by
  let bs : List (BitVec 8) := [b0, b1, b2, b3, b4, b5, b6, b7]
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  change deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7 = ((List.range 16).map fun i => leBytes16 (decodeCoeff16 4 bs i)).flatten
  rw [hr]; simp only [deserialize4Out, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil]
  repeat (apply congrArg₂ (· ++ ·); swap)
  all_goals
    apply congrArg leBytes16; apply bv16_eq_of_bits; intro r hr'
    rw [getLsbD_decodeCoeff16 4 bs _ r (by decide) (by simp [bs])]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp [bs, List.getD_eq_getElem?_getD]

/-! ## 2. `PortableVector::deserialize_5` (`0-sorry`, ProofLib V5) -/

/-- Explicit 5-byte → 16-byte (`8 × i16`) unpacker for half of `PortableVector::deserialize_5`. -/
@[expose] def deserialize5Half (b0 b1 b2 b3 b4 : BitVec 8) : List (BitVec 8) :=
  leBytes16 ((b0 &&& 0x1f#8).zeroExtend 16) ++
  leBytes16 (((b0 >>> 5).zeroExtend 16) ||| (((b1 &&& 0x03#8).zeroExtend 16) <<< 3)) ++
  leBytes16 (((b1 >>> 2) &&& 0x1f#8).zeroExtend 16) ++
  leBytes16 (((b1 >>> 7).zeroExtend 16) ||| (((b2 &&& 0x0f#8).zeroExtend 16) <<< 1)) ++
  leBytes16 (((b2 >>> 4).zeroExtend 16) ||| (((b3 &&& 0x01#8).zeroExtend 16) <<< 4)) ++
  leBytes16 (((b3 >>> 1) &&& 0x1f#8).zeroExtend 16) ++
  leBytes16 (((b3 >>> 6).zeroExtend 16) ||| (((b4 &&& 0x07#8).zeroExtend 16) <<< 2)) ++
  leBytes16 ((b4 >>> 3).zeroExtend 16)

/-- Explicit 10-byte → 32-byte (`16 × i16`) unpacker for `PortableVector::deserialize_5`. -/
@[expose] def deserialize5Out (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) : List (BitVec 8) :=
  deserialize5Half b0 b1 b2 b3 b4 ++ deserialize5Half b5 b6 b7 b8 b9

/-- `deserialize5Out` matches `deserializeChunk16Bytes 5` on the 10 input bytes. -/
theorem deserialize5Out_eq_chunk (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    deserialize5Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =
      deserializeChunk16Bytes 5 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  let bs : List (BitVec 8) := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  change deserialize5Half b0 b1 b2 b3 b4 ++ deserialize5Half b5 b6 b7 b8 b9 =
    ((List.range 16).map fun i => leBytes16 (decodeCoeff16 5 bs i)).flatten
  rw [hr]; simp only [deserialize5Half, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil]
  repeat (apply congrArg₂ (· ++ ·); swap)
  all_goals
    apply congrArg leBytes16; apply bv16_eq_of_bits; intro r hr'
    rw [getLsbD_decodeCoeff16 5 bs _ r (by decide) (by simp [bs])]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp [bs, List.getD_eq_getElem?_getD]

/-- AAPCS64 contract for `PortableVector::deserialize_5(bytes: &[u8]) -> PortableVector` (`x8` sret). -/
@[expose] def deserialize5Spec (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜10 ≤ rb.x1.toNat⌝ ∗
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
    ptsTo rb.x8 .full (deserialize5Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)

#derive_abi_frames deserialize5Spec

private def deser5Hints : Arm64AtomHints := markDeadBlock3Hints cryptoMlKemPortDeser2_hints
private def deser5Fn : V4Fn := markDeadBlock3Fn cryptoMlKemPortDeser2_l1

set_option maxRecDepth 2000 in
private theorem deser5_atom_ok_dead3 :
    checkArm64Atom
      rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
      cryptoMlKemPortDeser2_ccTable deser5Hints deser5Fn = true := by
  decide +kernel

theorem deserialize5_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom.id)
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl)
      (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty
      (fun _ => pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom.id)
      cryptoMlKemPortDeser2_ccTable
  let v4Spec : V4CallSpec SepProp :=
    { cc := deser5Fn.cc
      pre := fun args => match args with
        | [Val.int .w64 sret, Val.int .w64 x0, Val.int .w64 x1] =>
            ⌜10 ≤ x1.toNat⌝ ∗ ptsTo x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗ ptsToUninit sret 32
        | _ => ⌜False⌝
      post := fun args _ => match args with
        | [Val.int .w64 sret, Val.int .w64 x0, Val.int .w64 _] =>
            ptsTo x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
            ptsTo sret .full (deserialize5Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
        | _ => ⌜False⌝ }
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 16) (sym := 0)
    (ccId := deser5Fn.cc) (cc := cryptoMlKemPortDeser2_cc) (fn := deser5Fn) (spec := v4Spec)
    (fun _ _ _ _ _ h => False.elim h) rfl rfl
    (fun envCtx _ _ _ _ => (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit _ pl (CodeAtomLoaded _ pl) cryptoMlKemPortDeser2_ccTable cryptoMlKemPortDeser2_cc
      deser5Hints deser5Fn envCtx 0 (fun _ => 0)
      (by decide) (fun _ h => h) (by decide) Entails.rfl
      (AtomSep.Entails.trans (by sep_cancel) (liveVeneers_of_noLiveCalls _ _ pl (by decide)))
      deser5_atom_ok_dead3 (fun _ _ => Nat.le_refl _)
      (fun _ _ _ _ hmem => False.elim (List.not_mem_nil hmem))).forget) ?_
  intro args
  dsimp only [v4Spec]; split
  · rename_i sret x0 x1
    change BitVec 64 at sret x0 x1
    refine AtomSep.pure_sepConj_elim_left fun hx1 => ?_
    simp only [ptsTo_cons_split, List.length_cons, List.length_nil, Nat.reduceLeDiff, BitVec.add_assoc]
    rw [ptsToUninit_32_split16 sret]
    prog_inline; intro ab _
    prog_enter; prog_steps
    prog_branch_grind
    · prog_enter; prog_steps
      prog_branch_grind
      · prog_enter; prog_steps 128
        simp only [Val.encodeLE, deser_and_eq _ 31 (by decide), deser_shr_eq _ 3 (by decide),
          deser_shr_and31_eq _ 1 (by decide), deser_shr_and31_eq _ 2 (by decide),
          deser5_ins_eq _ _ 3 2 5 0x03#8 (by decide), deser5_ins_eq _ _ 1 4 7 0x0f#8 (by decide),
          deser5_ins_eq _ _ 4 1 4 0x01#8 (by decide), deser5_ins_eq _ _ 2 3 6 0x07#8 (by decide),
          deserialize5Out, deserialize5Half]
        repeat rw [← List.append_assoc]
        refine AtomSep.Entails.trans (by sep_perm)
          (AtomSep.sepConj_mono Entails.rfl (ptsTo_32_merge16 sret .full ..))
  · exact AtomSep.pure_elim False.elim

theorem deserialize5_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [AtomSep.SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl)
    (hsym : pl.symAddr deserialize5Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom.id := by decide)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize5Sym) ctx
      (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (deserialize5_atom_ok onExit pl dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)

end LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
