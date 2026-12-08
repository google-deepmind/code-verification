/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.MlkemPortableDeser4Decomp
import GeneratedLean.VDec.MlkemPortableDeser5Decomp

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
open VDec.Lift (calleeEnvOfList calleeAbiEnv_ofList liftFnAtom_abi_sret_sound irFnOk_abiSret2 irReaches_noAllocas)
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
)
open GeneratedLean.VDec.MlkemPortableDeser4Decomp (
  mlkemPortableDeser4MachCFG mlkemPortableDeser4Hints mlkemPortableDeser4IR
  mlkemPortableDeser4_decompiled mlkemPortableDeser4_all64
)
open GeneratedLean.VDec.MlkemPortableDeser5Decomp (
  mlkemPortableDeser5MachCFG mlkemPortableDeser5Hints mlkemPortableDeser5IR
  mlkemPortableDeser5_decompiled mlkemPortableDeser5_all64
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

/-! ## 1. `PortableVector::deserialize_4` (`0-sorry`, VDec) -/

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

private theorem bv8_getLsbD_ge (b : BitVec 8) (k : Nat) (h : 8 ≤ k) : b.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h))

private theorem testBit_eq_decide (n k : Nat) : Nat.testBit n k = decide (Nat.testBit n k = true) := by
  cases Nat.testBit n k <;> rfl

theorem deserialize4_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom.id)
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl)
      (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) := by
  refine liftFnAtom_abi_sret_sound
    rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom
    mlkemPortableDeser4MachCFG mlkemPortableDeser4Hints mlkemPortableDeser4IR
    (calleeEnvOfList pl [] []) (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) 2 0
    Entails.rfl mlkemPortableDeser4_decompiled mlkemPortableDeser4_all64 rfl rfl rfl rfl
    {} (calleeAbiEnv_ofList fun _ _ h => by simp at h) ?_
  apply irFnOk_abiSret2; intro ab sret a0 a1; apply irReaches_noAllocas rfl
  dsimp only [deserialize4Spec, deserialize4Out]
  ir_pure_left hx1
  ir_sep_rw [ptsToUninit_32_split16 sret]
  ir_enter; ir_branch_bv hbr1
  · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr1; omega
  · ir_enter; ir_branch_bv hbr2
    · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr2; omega
    · ir_enter; ir_steps_slice; ir_enter; ir_steps_slice
      ir_ptsTo_merge sret 32
      ir_abi_simp; sep_cancel
      refine Entails.of_eq (congrArg (ptsTo sret .full) ?_)
      simp only [List.append_assoc, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.headD_cons]
      repeat (apply congrArg₂ (· ++ ·); swap)
      all_goals
        apply congrArg leBytes16; apply bv16_eq_of_bits; intro r hr
        rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | omega | simp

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

/-! ## 2. `PortableVector::deserialize_5` (`0-sorry`, VDec) -/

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

theorem deserialize5_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom.id)
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl)
      (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) := by
  refine liftFnAtom_abi_sret_sound
    rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
    mlkemPortableDeser5MachCFG mlkemPortableDeser5Hints mlkemPortableDeser5IR
    (calleeEnvOfList pl [] []) (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 2 0
    Entails.rfl mlkemPortableDeser5_decompiled mlkemPortableDeser5_all64 rfl rfl rfl rfl
    {} (calleeAbiEnv_ofList fun _ _ h => by simp at h) ?_
  apply irFnOk_abiSret2; intro ab sret a0 a1; apply irReaches_noAllocas rfl
  dsimp only [deserialize5Spec, deserialize5Out, deserialize5Half]
  ir_pure_left hx1
  ir_sep_rw [ptsToUninit_32_split16 sret]
  ir_enter; ir_branch_bv hbr1
  · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr1; omega
  · ir_enter; ir_branch_bv hbr2
    · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr2; omega
    · ir_enter; ir_steps_slice; ir_enter; ir_steps_slice
      ir_ptsTo_merge sret 32
      ir_abi_simp; sep_cancel
      refine Entails.of_eq (congrArg (ptsTo sret .full) ?_)
      simp only [List.append_assoc, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.headD_cons]
      repeat (apply congrArg₂ (· ++ ·); swap)
      all_goals
        apply congrArg leBytes16; apply bv16_eq_of_bits; intro r hr
        try simp +decide only [Arm64.evalBitfield, ↓reduceIte]
        match r, hr with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
        | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
          simp +decide only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
            BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_ofNat, testBit_eq_decide, bv8_getLsbD_ge,
            Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceLeDiff,
            decide_true, decide_false, Bool.true_and, Bool.false_and,
            Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false,
            Bool.not_true, Bool.not_false]
        | _ + 16, _ => omega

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
