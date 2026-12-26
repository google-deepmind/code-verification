/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import GeneratedLean.CryptoAtoms
meta import Lean
meta import ProofLib.Arm64
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase

/-!
# Kyber-1024 NEON `compress_11 + serialize_11` Bit-Packing Step (`Ntt1024Ser11Aux`)

Sub-atoms, pure `compress_11` lane algebra, and the `22`-byte bit-packing step (`0x94..0x1d8`) for
`Ntt1024Ser11` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches regsOwn MachineRegs
  ptsTo ptsTo_append ptsToUninit ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 pack4x32 dup8x16 PolyVec128
  ext_lane16 ext_lane32 lane16_dup8x16 lane32_pack4x32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdCmltZero8h simdSqdmulh4s simdTrn1_8h
  lane16_and lane16_simdAdd8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress8h neonCompress11_orr_eq_add even_shl_extract32 odd_ushr_extract32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunkVec byteEncodeChunkVec_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid (
  neonSerialize11Half neonSerialize11Bytes neonSerialize11Bytes_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  simdShl4s simdUshr4s dup4x32
  lane32_simdShl4s lane32_simdUshr4s lane32_dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  lane32_and_local
  getSimdLane16_eq_zext trunc64_zext128_16 trunc8_zext64_32 trunc32_zext64_16
  ext16b_self_8_eq
)

/-! ## 1. Sub-Atoms `2101`, `2103` & Pure `compress_11` Algebra -/

@[expose] def ser11LoopAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 2101 (kyber_slice_bytes% kyberEncapsNeonAtom 0x8460 0x1dc)
theorem ser11LoopAtom_len : ser11LoopAtom.bytes.length = 0x1dc := by decide +kernel
theorem ser11LoopAtom_norel : ser11LoopAtom.relocs = [] := rfl
theorem ser11LoopAtom_align : Nat.max ser11LoopAtom.align 4 % 4 = 0 := rfl

theorem ser11LoopAtom_dec_bytes_eq :
    ser11LoopAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xbdc4).take 0x1dc := by
  decide +kernel

private def ser11PackAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 2103 (kyber_slice_bytes% kyberEncapsNeonAtom 0x84f4 0x144)
private theorem ser11PackAtom_len : ser11PackAtom.bytes.length = 0x144 := by decide +kernel
private theorem ser11PackAtom_norel : ser11PackAtom.relocs = [] := rfl
private theorem ser11PackAtom_align : Nat.max ser11PackAtom.align 4 % 4 = 0 := rfl

@[expose] def ser11ChunkAt (inBytes : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  byteEncodeChunkVec 11
    (neonCompress8h 11 (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16), by omega⟩))
    (neonCompress8h 11 (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16) + 1, by omega⟩))

theorem ser11ChunkAt_length (inBytes : List (BitVec 8)) (c : Nat) :
    (ser11ChunkAt inBytes c).length = 22 :=
  byteEncodeChunkVec_length 11 _ _

private theorem lane32_or_local (a b : BitVec 128) (j : Fin 4) :
    lane32 (a ||| b) j = lane32 a j ||| lane32 b j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane32, hk]

private theorem shl11_mask32_eq (w : BitVec 32) :
    (w <<< 11) &&& 0x07ffffff#32 = (w <<< 11) &&& (0x0000ffff#32 <<< 11) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases hb11 : b < 11
  · simp [hb11]
  · have hm : ∀ j : Fin 32, ¬ (j.val < 11) →
        (0x07ffffff#32).getLsbD j.val = (0x0000ffff#32 <<< 11).getLsbD j.val := by decide
    rw [hm ⟨b, hb⟩ hb11]

private theorem mask_0x07fff800_eq :
    (0x07fff800#32 : BitVec 32) = 0x0000ffff#32 <<< 11 := by decide

theorem mask_bic_0x07ffffff_128_eq :
    (~~~advSimdExpandImm true 7#4 248#8 ++ ~~~advSimdExpandImm true 7#4 248#8) =
      dup4x32 0x07ffffff#32 := by decide +kernel
private theorem mask_0x07ff_128_eq :
    (0x07ff07ff07ff07ff07ff07ff07ff07ff#128 : BitVec 128) = dup8x16 0x07ff#16 := by decide +kernel
theorem mask_bic_0x07ff_128_eq :
    (~~~advSimdExpandImm true 11#4 248#8 ++ ~~~advSimdExpandImm true 11#4 248#8) =
      dup8x16 0x07ff#16 := by decide +kernel

theorem ser11_compress_eq (vn : BitVec 128) :
    (simdTrn1_8h
      (simdUshr4s (simdSqdmulh4s
        (((simdShl4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 11) &&&
            dup4x32 0x07ffffff#32) ||| dup4x32 1664#32) (dup4x32 10321340#32)) 4)
      (simdUshr4s (simdSqdmulh4s
        (((simdUshr4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 5) &&&
            dup4x32 0x07fff800#32) ||| dup4x32 1664#32) (dup4x32 10321340#32)) 4) &&&
      dup8x16 0x07ff#16) = neonCompress8h 11 vn := by
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]
  set u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  have he_in : ((simdShl4s u 11 &&& dup4x32 0x07ffffff#32) ||| dup4x32 1664#32) =
      pack4x32 (fun j => ((lane32 u j <<< 11) &&& (0x0000ffff#32 <<< 11)) + 1664#32) := by
    apply ext_lane32; intro j
    simp only [lane32_or_local, lane32_and_local, lane32_simdShl4s, lane32_dup4x32,
      lane32_pack4x32, shl11_mask32_eq, even_shl_extract32 _ 11 (by decide), neonCompress11_orr_eq_add]
  have ho_in : ((simdUshr4s u 5 &&& dup4x32 0x07fff800#32) ||| dup4x32 1664#32) =
      pack4x32 (fun j => ((lane32 u j >>> (16 - 11)) &&& (0x0000ffff#32 <<< 11)) + 1664#32) := by
    apply ext_lane32; intro j
    simp only [lane32_or_local, lane32_and_local, lane32_simdUshr4s, lane32_dup4x32,
      lane32_pack4x32, mask_0x07fff800_eq, show (5 : Nat) = 16 - 11 from rfl,
      odd_ushr_extract32 _ 11 (by decide) (by decide), neonCompress11_orr_eq_add]
  unfold neonCompress8h simdUshr4s dup4x32 at *; dsimp only; rw [hu, he_in, ho_in]; rfl

theorem neonCompress8h_11_mask (vn : BitVec 128) :
    neonCompress8h 11 vn &&& dup8x16 0x07ff#16 = neonCompress8h 11 vn := by
  unfold neonCompress8h; apply ext_lane16; intro i
  simp [lane16_and, lane16_dup8x16, BitVec.and_assoc]

theorem cmp352_bne_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (22 * c) + 22#64 != 352#64) = true := by
  have hall : ∀ j : Fin 15, (BitVec.ofNat 64 (22 * j.val) + 22#64 != 352#64) = true := by decide
  exact hall ⟨c, hc⟩

theorem cmp352_bne_eq15 :
    (BitVec.ofNat 64 (22 * 15) + 22#64 != 352#64) = false := by decide

/-! ## 2. `22`-Byte Store Splitting & `64`-Bit NEON Lane-Packing Rewrites -/

private theorem ptsToUninit_ser11_split22 (dstPtr : BitVec 64) (c : Nat) (hc : c < 16) :
    ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c)) 22 =
      (ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c)) 8 ∗
       ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c + 8)) 1 ∗ ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c + 9)) 1 ∗
       ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c + 10)) 1 ∗ ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c + 11)) 8 ∗
       ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c + 19)) 1 ∗ ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c + 20)) 1 ∗
       ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c + 21)) 1) := by
  have _ := hc
  rw [ptsToUninit_add (m := 8) (n := 14) (by decide), ptsToUninit_add (m := 1) (n := 13) (by decide),
      ptsToUninit_add (m := 1) (n := 12) (by decide), ptsToUninit_add (m := 1) (n := 11) (by decide),
      ptsToUninit_add (m := 8) (n := 3) (by decide), ptsToUninit_add (m := 1) (n := 2) (by decide),
      ptsToUninit_add (m := 1) (n := 1) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show 22 * c + 8 + 1 = 22 * c + 9 by omega,
    show 22 * c + 9 + 1 = 22 * c + 10 by omega, show 22 * c + 10 + 1 = 22 * c + 11 by omega,
    show 22 * c + 11 + 8 = 22 * c + 19 by omega, show 22 * c + 19 + 1 = 22 * c + 20 by omega,
    show 22 * c + 20 + 1 = 22 * c + 21 by omega]

private theorem ptsTo_ser11_merge22 (dstPtr : BitVec 64) (c : Nat) (hc : c < 16)
    (d0 d1 : BitVec 64) (b8 b9 b10 b19 b20 b21 : BitVec 8) :
    (ptsTo (dstPtr + BitVec.ofNat 64 (22 * c)) .full (Arm64.leBytes64 d0) ∗
     ptsTo (dstPtr + BitVec.ofNat 64 (22 * c + 8)) .full [b8] ∗ ptsTo (dstPtr + BitVec.ofNat 64 (22 * c + 9)) .full [b9] ∗
     ptsTo (dstPtr + BitVec.ofNat 64 (22 * c + 10)) .full [b10] ∗ ptsTo (dstPtr + BitVec.ofNat 64 (22 * c + 11)) .full (Arm64.leBytes64 d1) ∗
     ptsTo (dstPtr + BitVec.ofNat 64 (22 * c + 19)) .full [b19] ∗ ptsTo (dstPtr + BitVec.ofNat 64 (22 * c + 20)) .full [b20] ∗
     ptsTo (dstPtr + BitVec.ofNat 64 (22 * c + 21)) .full [b21]) =
    ptsTo (dstPtr + BitVec.ofNat 64 (22 * c)) .full
      (Arm64.leBytes64 d0 ++ [b8, b9, b10] ++ Arm64.leBytes64 d1 ++ [b19, b20, b21]) := by
  have _ := hc
  have hd0 : (Arm64.leBytes64 d0).length = 8 := AtomSep.Pure.leBytes64_length d0
  have hd1 : (Arm64.leBytes64 d1).length = 8 := AtomSep.Pure.leBytes64_length d1
  have hrhs : (Arm64.leBytes64 d0 ++ [b8, b9, b10] ++ Arm64.leBytes64 d1 ++ [b19, b20, b21]) =
      Arm64.leBytes64 d0 ++ ([b8] ++ ([b9] ++ ([b10] ++ (Arm64.leBytes64 d1 ++ ([b19] ++ ([b20] ++ [b21])))))) := by simp
  rw [hrhs, ptsTo_append (bs1 := Arm64.leBytes64 d0) (by simp [hd0, hd1]),
      ptsTo_append (bs1 := [b8]) (by simp [hd1]), ptsTo_append (bs1 := [b9]) (by simp [hd1]),
      ptsTo_append (bs1 := [b10]) (by simp [hd1]), ptsTo_append (bs1 := Arm64.leBytes64 d1) (by simp [hd1]),
      ptsTo_append (bs1 := [b19]) (by simp), ptsTo_append (bs1 := [b20]) (by simp)]
  simp only [List.length_singleton, hd0, hd1, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 22 * c + 8 + 1 = 22 * c + 9 by omega, show 22 * c + 9 + 1 = 22 * c + 10 by omega,
    show 22 * c + 10 + 1 = 22 * c + 11 by omega, show 22 * c + 11 + 8 = 22 * c + 19 by omega,
    show 22 * c + 19 + 1 = 22 * c + 20 by omega, show 22 * c + 20 + 1 = 22 * c + 21 by omega]

private theorem mapSimdLanes_dup2s (w : BitVec 128) :
    mapSimdLanes false 32 0#128 (fun _ => w) =
      ((w &&& 0xffffffff#128) ||| ((w &&& 0xffffffff#128) <<< 32)) := by
  have hfold : mapSimdLanes false 32 0#128 (fun _ => w) =
      (List.range 2).foldl (fun acc j =>
        acc ||| ((w &&& 0xffffffff#128) <<< (j * 32))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.one_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or]

private theorem zipSimdLanes_false_eq {esize : Nat} (he : esize = 8 ∨ esize = 16 ∨ esize = 32)
    (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes false esize vn vm f =
      (List.range (64 / esize)).foldl (fun acc j =>
        acc ||| (((f ((vn >>> (j * esize)) &&& ((1#128 <<< esize) - 1#128))
                     ((vm >>> (j * esize)) &&& ((1#128 <<< esize) - 1#128))) &&&
                  ((1#128 <<< esize) - 1#128)) <<< (j * esize))) 0#128 := by
  rcases he with rfl | rfl | rfl <;> {
    dsimp only [zipSimdLanes]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']; rfl }

private theorem zipSimdLanes_ushl2s_v11 (src : BitVec 128) :
    zipSimdLanes false 32 src 0x0000000000000000fffffffe00000000#128
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 32 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 4294967295#128
        else if 32 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
        else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      ((src &&& 0xffffffff#128) |||
       (((((src >>> 32) &&& 0xffffffff#128) >>> 2) &&& 0xffffffff#128) <<< 32)) := by
  rw [zipSimdLanes_false_eq (Or.inr (Or.inr rfl)), show List.range (64 / 32) = [0, 1] from rfl,
      show ((1#128 <<< 32) - 1#128) = 4294967295#128 from rfl]
  have hs0 : (BitVec.truncate 8 (0x0000000000000000fffffffe00000000#128 &&& 4294967295#128)).toInt.toNat = 0 := by decide
  have hs1 : (-(BitVec.truncate 8 ((0x0000000000000000fffffffe00000000#128 >>> 32) &&& 4294967295#128)).toInt).toNat = 2 := by decide
  simp (config := { decide := true }) only [List.foldl_cons, List.foldl_nil, ↓reduceIte,
    Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
    BitVec.zero_or, BitVec.and_assoc, BitVec.and_self, hs0, hs1]

private theorem zipSimdLanes_ushl2s_v10 (src : BitVec 128) :
    zipSimdLanes false 32 src 0x0000000000000000fffffff9fffffff6#128
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 32 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 4294967295#128
        else if 32 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
        else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      ((((src &&& 0xffffffff#128) >>> 10) &&& 0xffffffff#128) |||
       (((((src >>> 32) &&& 0xffffffff#128) >>> 7) &&& 0xffffffff#128) <<< 32)) := by
  rw [zipSimdLanes_false_eq (Or.inr (Or.inr rfl)), show List.range (64 / 32) = [0, 1] from rfl,
      show ((1#128 <<< 32) - 1#128) = 4294967295#128 from rfl]
  have hs0 : (-(BitVec.truncate 8 (0x0000000000000000fffffff9fffffff6#128 &&& 4294967295#128)).toInt).toNat = 10 := by decide
  have hs1 : (-(BitVec.truncate 8 ((0x0000000000000000fffffff9fffffff6#128 >>> 32) &&& 4294967295#128)).toInt).toNat = 7 := by decide
  simp (config := { decide := true }) only [List.foldl_cons, List.foldl_nil, ↓reduceIte,
    Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, hs0, hs1]

private theorem zipSimdLanes_ushl4h_v8 (src : BitVec 128) :
    zipSimdLanes false 16 src 0x0000000000000000ffff000000000000#128
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 16 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 65535#128
        else if 16 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
        else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      ((src &&& 0xffff#128) ||| (((src >>> 16) &&& 0xffff#128) <<< 16) |||
       (((src >>> 32) &&& 0xffff#128) <<< 32) |||
       (((((src >>> 48) &&& 0xffff#128) >>> 1) &&& 0xffff#128) <<< 48)) := by
  rw [zipSimdLanes_false_eq (Or.inr (Or.inl rfl)), show List.range (64 / 16) = [0, 1, 2, 3] from rfl,
      show ((1#128 <<< 16) - 1#128) = 65535#128 from rfl]
  have hs0 : (BitVec.truncate 8 (0x0000000000000000ffff000000000000#128 &&& 65535#128)).toInt.toNat = 0 := by decide
  have hs1 : (BitVec.truncate 8 ((0x0000000000000000ffff000000000000#128 >>> 16) &&& 65535#128)).toInt.toNat = 0 := by decide
  have hs2 : (BitVec.truncate 8 ((0x0000000000000000ffff000000000000#128 >>> 32) &&& 65535#128)).toInt.toNat = 0 := by decide
  have hs3 : (-(BitVec.truncate 8 ((0x0000000000000000ffff000000000000#128 >>> 48) &&& 65535#128)).toInt).toNat = 1 := by decide
  simp (config := { decide := true }) only [List.foldl_cons, List.foldl_nil, ↓reduceIte,
    Nat.zero_mul, Nat.one_mul, Nat.reduceMul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
    BitVec.zero_or, BitVec.and_assoc, BitVec.and_self, hs0, hs1, hs2, hs3]

private theorem zipSimdLanes_ushl8b_v12 (src : BitVec 128) :
    zipSimdLanes false 8 src 0x00000000000000000007040100060300#128
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 8 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 255#128
        else if 8 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
        else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      ((src &&& 0xff#128) ||| ((((src >>> 8) &&& 0xff#128) <<< 3 &&& 0xff#128) <<< 8) |||
       ((((src >>> 16) &&& 0xff#128) <<< 6 &&& 0xff#128) <<< 16) ||| (((src >>> 24) &&& 0xff#128) <<< 24) |||
       ((((src >>> 32) &&& 0xff#128) <<< 1 &&& 0xff#128) <<< 32) ||| ((((src >>> 40) &&& 0xff#128) <<< 4 &&& 0xff#128) <<< 40) |||
       ((((src >>> 48) &&& 0xff#128) <<< 7 &&& 0xff#128) <<< 48) ||| (((src >>> 56) &&& 0xff#128) <<< 56)) := by
  rw [zipSimdLanes_false_eq (Or.inl rfl), show List.range (64 / 8) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
      show ((1#128 <<< 8) - 1#128) = 255#128 from rfl]
  have hs0 : (BitVec.truncate 8 (0x00000000000000000007040100060300#128 &&& 255#128)).toInt.toNat = 0 := by decide
  have hs1 : (BitVec.truncate 8 ((0x00000000000000000007040100060300#128 >>> 8) &&& 255#128)).toInt.toNat = 3 := by decide
  have hs2 : (BitVec.truncate 8 ((0x00000000000000000007040100060300#128 >>> 16) &&& 255#128)).toInt.toNat = 6 := by decide
  have hs3 : (BitVec.truncate 8 ((0x00000000000000000007040100060300#128 >>> 24) &&& 255#128)).toInt.toNat = 0 := by decide
  have hs4 : (BitVec.truncate 8 ((0x00000000000000000007040100060300#128 >>> 32) &&& 255#128)).toInt.toNat = 1 := by decide
  have hs5 : (BitVec.truncate 8 ((0x00000000000000000007040100060300#128 >>> 40) &&& 255#128)).toInt.toNat = 4 := by decide
  have hs6 : (BitVec.truncate 8 ((0x00000000000000000007040100060300#128 >>> 48) &&& 255#128)).toInt.toNat = 7 := by decide
  have hs7 : (BitVec.truncate 8 ((0x00000000000000000007040100060300#128 >>> 56) &&& 255#128)).toInt.toNat = 0 := by decide
  simp (config := { decide := true }) only [List.foldl_cons, List.foldl_nil, ↓reduceIte,
    Nat.zero_mul, Nat.one_mul, Nat.reduceMul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
    BitVec.zero_or, BitVec.and_assoc, BitVec.and_self, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]

private theorem permute_zip1_4h (vn vm : BitVec 128) :
    AtomSep.evalSimdPermuteVal false 1#2 3#3 vn vm =
      ((vn &&& 0xffff#128) |||
       ((vm &&& 0xffff#128) <<< 16) |||
       (((vn >>> 16) &&& 0xffff#128) <<< 32) |||
       (((vm >>> 16) &&& 0xffff#128) <<< 48)) := by
  dsimp only [AtomSep.evalSimdPermuteVal, getSimdLane]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [show List.range (64 / (8 <<< (1#2).toNat) / 2) = [0, 1] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_mul,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or]
  rfl

private theorem permute_zip1_2s (vn vm : BitVec 128) :
    AtomSep.evalSimdPermuteVal false 2#2 3#3 vn vm =
      ((vn &&& 0xffffffff#128) ||| ((vm &&& 0xffffffff#128) <<< 32)) := by
  dsimp only [AtomSep.evalSimdPermuteVal, getSimdLane]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [show List.range (64 / (8 <<< (2#2).toNat) / 2) = [0] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_mul,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or]
  rfl

private theorem permute_uzp1_8b (vn vm : BitVec 128) :
    AtomSep.evalSimdPermuteVal false 0#2 1#3 vn vm =
      (((((((vn &&& 0xff#128) ||| (((vm &&& 0xff#128) <<< 32))) |||
           (((vn >>> 16) &&& 0xff#128) <<< 8)) |||
          (((vm >>> 16) &&& 0xff#128) <<< 40)) |||
         (((vn >>> 32) &&& 0xff#128) <<< 16)) |||
        (((vm >>> 32) &&& 0xff#128) <<< 48)) |||
       (((vn >>> 48) &&& 0xff#128) <<< 24) |||
       (((vm >>> 48) &&& 0xff#128) <<< 56)) := by
  dsimp only [AtomSep.evalSimdPermuteVal, getSimdLane]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [show List.range (64 / (8 <<< (0#2).toNat) / 2) = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_mul,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or]
  rfl

/-! ## 3. Bit-Packing Step (`0x94..0x1d8`) -/

@[expose] def ser11Clobbered (rb0 rb : MachineRegs) (x8Val x9Val dstPtr : BitVec 64) : Prop :=
  ∃ x0 x1 x2 x3 x10 x11 x12 x13 x14 x15 x16 x17 x18 nz fp
      v0 v1 v2 v3 v4 v5 v6 v7 v16 v17 v18 v19,
    rb = { rb0 with
      x0 := x0, x1 := x1, x2 := x2, x3 := x3,
      x8 := x8Val, x9 := x9Val,
      x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
      x15 := x15, x16 := x16, x17 := x17, x18 := x18,
      x26 := dstPtr, pstate := nz, fpsr := fp,
      simd := { rb0.simd with
        v0 := v0, v1 := v1, v2 := v2, v3 := v3, v4 := v4, v5 := v5, v6 := v6, v7 := v7,
        v16 := v16, v17 := v17, v18 := v18, v19 := v19 } }

private theorem mask128_getLsbD (m : BitVec 128) (P : Nat → Prop) [DecidablePred P]
    (hf : ∀ j : Fin 128, m.getLsbD j.val = decide (P j.val))
    (hge : ∀ k, 128 ≤ k → ¬ P k) (k : Nat) : m.getLsbD k = decide (P k) :=
  if hk : k < 128 then hf ⟨k, hk⟩
  else by rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hge k (by omega)]

private theorem mask64_getLsbD (m : BitVec 64) (P : Nat → Prop) [DecidablePred P]
    (hf : ∀ j : Fin 64, m.getLsbD j.val = decide (P j.val))
    (hge : ∀ k, 64 ≤ k → ¬ P k) (k : Nat) : m.getLsbD k = decide (P k) :=
  if hk : k < 64 then hf ⟨k, hk⟩
  else by rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hge k (by omega)]

private theorem hm07ff_128 : ∀ k, (0x07ff07ff07ff07ff07ff07ff07ff07ff#128).getLsbD k = decide (k < 128 ∧ k % 16 < 11) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmff_128 : ∀ k, (255#128).getLsbD k = decide (k < 8) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmv9_128 : ∀ k, (281470681808895#128).getLsbD k = decide (k < 16 ∨ (32 ≤ k ∧ k < 48)) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmnh0_128 : ∀ k, (0xffffffffffffffffffffffffffff0000#128).getLsbD k = decide (16 ≤ k ∧ k < 128) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmnh2_128 : ∀ k, (0xffffffffffffffffffff0000ffffffff#128).getLsbD k = decide (k < 32 ∨ (48 ≤ k ∧ k < 128)) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmnb1_128 : ∀ k, (0xffffffffffffffffffffffffffff00ff#128).getLsbD k = decide (k < 8 ∨ (16 ≤ k ∧ k < 128)) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmnb2_128 : ∀ k, (0xffffffffffffffffffffffffff00ffff#128).getLsbD k = decide (k < 16 ∨ (24 ≤ k ∧ k < 128)) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmnb6_128 : ∀ k, (0xffffffffffffffffff00ffffffffffff#128).getLsbD k = decide (k < 48 ∨ (56 ≤ k ∧ k < 128)) := mask128_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hm63_64 : ∀ k, (63#64).getLsbD k = decide (k < 6) := mask64_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hm3_64 : ∀ k, (3#64).getLsbD k = decide (k < 2) := mask64_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hmn3_64 : ∀ k, (0xfffffffffffffffc#64).getLsbD k = decide (2 ≤ k ∧ k < 64) := mask64_getLsbD _ _ (by decide +kernel) (by omega)
private theorem hm2047_16 (k : Nat) : (2047#16).getLsbD k = decide (k < 11) :=
  if hk : k < 16 then (by decide : ∀ j : Fin 16, (2047#16).getLsbD j.val = decide (j.val < 11)) ⟨k, hk⟩
  else by rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show ¬ (k < 11) by omega]

local macro "prove_getLsbD_64 " k:ident : tactic => `(tactic| {
  by_cases hk : $k < 64
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hmff_128, Ntt1024Base.mask16_getLsbD]
    obtain ⟨q, _, r, _, hkr⟩ : ∃ q < 8, ∃ r < 8, $k = 8 * q + r :=
      ⟨$k / 8, by omega, $k % 8, by omega, (Nat.div_add_mod $k 8).symm⟩
    subst hkr
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> try omega
    all_goals simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      Nat.reduceLeDiff, ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or,
      Bool.or_true, Bool.or_false]
  · repeat rw [ite_eq_right (by omega)]
    by_cases h128 : $k < 128
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        hmff_128, Ntt1024Base.mask16_getLsbD, decide_false,
        show ¬ $k < 8 by omega, show ¬ $k < 16 by omega,
        show ¬ $k - 8 < 8 by omega, show ¬ $k - 16 < 8 by omega,
        show ¬ $k - 16 < 16 by omega, show ¬ $k - 24 < 8 by omega,
        show ¬ $k - 32 < 8 by omega, show ¬ $k - 32 < 16 by omega,
        show ¬ $k - 40 < 8 by omega, show ¬ $k - 48 < 8 by omega,
        show ¬ $k - 48 < 16 by omega, show ¬ $k - 56 < 8 by omega,
        Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
})

private theorem getLsbD_ushl4h_v8 (src : BitVec 128) (k : Nat) :
    (zipSimdLanes false 16 src 0x0000000000000000ffff000000000000#128
      (fun a b => if 0 ≤ (BitVec.setWidth 8 b).toInt then
          if 16 ≤ (BitVec.setWidth 8 b).toInt.toNat then 0#128 else a <<< (BitVec.setWidth 8 b).toInt.toNat &&& 65535#128
        else if 16 ≤ (-(BitVec.setWidth 8 b).toInt).toNat then 0#128 else a >>> (-(BitVec.setWidth 8 b).toInt).toNat)).getLsbD k =
      if k < 48 then src.getLsbD k else if k < 63 then src.getLsbD (k + 1) else false := by
  rw [zipSimdLanes_ushl4h_v8]; prove_getLsbD_64 k

set_option maxHeartbeats 300000 in
private theorem getLsbD_ushl8b_v12 (src : BitVec 128) (k : Nat) :
    (zipSimdLanes false 8 src 0x00000000000000000007040100060300#128
      (fun a b => if 0 ≤ (BitVec.setWidth 8 b).toInt then
          if 8 ≤ (BitVec.setWidth 8 b).toInt.toNat then 0#128 else a <<< (BitVec.setWidth 8 b).toInt.toNat &&& 255#128
        else if 8 ≤ (-(BitVec.setWidth 8 b).toInt).toNat then 0#128 else a >>> (-(BitVec.setWidth 8 b).toInt).toNat)).getLsbD k =
      if k < 8 then src.getLsbD k else if k < 11 then false else if k < 16 then src.getLsbD (k - 3)
      else if k < 22 then false else if k < 24 then src.getLsbD (k - 6) else if k < 32 then src.getLsbD k
      else if k < 33 then false else if k < 40 then src.getLsbD (k - 1) else if k < 44 then false
      else if k < 48 then src.getLsbD (k - 4) else if k < 55 then false else if k < 56 then src.getLsbD (k - 7)
      else if k < 64 then src.getLsbD k else false := by
  rw [zipSimdLanes_ushl8b_v12]; prove_getLsbD_64 k

private theorem getLsbD_uzp1_8b (vn vm : BitVec 128) (k : Nat) :
    (AtomSep.evalSimdPermuteVal false 0#2 1#3 vn vm).getLsbD k =
      if k < 8 then vn.getLsbD k else if k < 16 then vn.getLsbD (k + 8)
      else if k < 24 then vn.getLsbD (k + 16) else if k < 32 then vn.getLsbD (k + 24)
      else if k < 40 then vm.getLsbD (k - 32) else if k < 48 then vm.getLsbD (k - 24)
      else if k < 56 then vm.getLsbD (k - 16) else if k < 64 then vm.getLsbD (k - 8) else false := by
  rw [permute_uzp1_8b]; prove_getLsbD_64 k

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem ser11Pack_obj {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {inPtr dstPtr : BitVec 64} {nz0 : PState}
    {cVec0 cVec1 : BitVec 128} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16)
    (hv8 : rb0.simd.v8 = 0x0000000000000000ffff000000000000#128)
    (hv9 : rb0.simd.v9 = 0x00000000000000000000ffff0000ffff#128)
    (hv10 : rb0.simd.v10 = 0x0000000000000000fffffff9fffffff6#128)
    (hv11 : rb0.simd.v11 = 0x0000000000000000fffffffe00000000#128)
    (hv12 : rb0.simd.v12 = 0x00000000000000000007040100060300#128)
    (hc0_mask : cVec0 &&& dup8x16 0x07ff#16 = cVec0)
    (hc1_mask : cVec1 &&& dup8x16 0x07ff#16 = cVec1)
    (hrb : rb = { rb0 with
      x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3,
      x8 := BitVec.ofNat 64 (22 * c) + 22#64,
      x9 := inPtr + BitVec.ofNat 64 (32 * c + 48),
      x10 := rb.x10, x11 := rb.x11, x12 := rb.x12, x13 := rb.x13, x14 := rb.x14,
      x15 := rb.x15, x16 := rb.x16, x17 := rb.x17,
      x18 := dstPtr + BitVec.ofNat 64 (22 * c),
      x26 := dstPtr, pstate := nz0, fpsr := rb.fpsr,
      simd := { rb0.simd with
        v0 := cVec1, v1 := cVec0,
        v2 := rb.simd.v2, v3 := rb.simd.v3, v4 := rb.simd.v4,
        v5 := 0#128, v6 := rb.simd.v6, v7 := rb.simd.v7,
        v16 := 0#128, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19 } })
    (hcont : ∀ rb' : MachineRegs,
      ser11Clobbered rb0 rb' (BitVec.ofNat 64 (22 * c) + 22#64)
        (inPtr + BitVec.ofNat 64 (32 * c + 48)) dstPtr →
      rb'.pstate = nz0 →
      Reaches onExit (plSub.atomAddr ser11LoopAtom.id + 0x1d8#64)
        (CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rb' ∗
          ptsTo (dstPtr + BitVec.ofNat 64 (22 * c)) .full
            (byteEncodeChunkVec 11 cVec0 cVec1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr ser11LoopAtom.id + 0x94#64)
      (CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rb ∗
        ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c)) 22 ∗ R) post := by
  have hc0_ex : ∃ c0, cVec0 = c0 &&& 0x07ff07ff07ff07ff07ff07ff07ff07ff#128 :=
    ⟨cVec0, by rw [mask_0x07ff_128_eq]; exact hc0_mask.symm⟩
  have hc1_ex : ∃ c1, cVec1 = c1 &&& 0x07ff07ff07ff07ff07ff07ff07ff07ff#128 :=
    ⟨cVec1, by rw [mask_0x07ff_128_eq]; exact hc1_mask.symm⟩
  rcases hc0_ex with ⟨c0, rfl⟩
  rcases hc1_ex with ⟨c1, rfl⟩
  clear hc0_mask hc1_mask
  have hsub : CodeAtomLoaded ser11LoopAtom plSub ⊢
      CodeAtomLoaded ser11PackAtom (shiftPl plSub (plSub.atomAddr ser11LoopAtom.id + 0x94#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x144) ser11LoopAtom_len (by decide +kernel)
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero plSub (plSub.atomAddr ser11LoopAtom.id + 0x94#64) ser11PackAtom]
  have huninit22 := ptsToUninit_ser11_split22 dstPtr c hc
  rw [hrb]
  conv in regsOwn _ => dsimp only; rw [hv8, hv9, hv10, hv11, hv12]
  sym_kyber_seg ser11PackAtom ser11PackAtom_len ser11PackAtom_norel ser11PackAtom_align to 0xd0
  conv in ptsToUninit _ 22 => rw [huninit22]
  sym_kyber_seg ser11PackAtom ser11PackAtom_len ser11PackAtom_norel ser11PackAtom_align to 0x144
  apply reaches_drop_sub
  rw [shiftPl_addr_off plSub ser11LoopAtom.id ser11PackAtom 0x94 0x144 0x1d8 rfl]
  sep_rw [ptsTo_ser11_merge22 dstPtr c hc]
  let_goal_pts bsActual
  have hbytes_eq : bsActual = byteEncodeChunkVec 11
      (c0 &&& 0x07ff07ff07ff07ff07ff07ff07ff07ff#128)
      (c1 &&& 0x07ff07ff07ff07ff07ff07ff07ff07ff#128) := by
    unfold_local_lets
    clear bsActual hcont hrb hsub huninit22 hv8 hv9 hv10 hv11 hv12 hc
    simp only [
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl,
      show (BitfieldOp.BFM == BitfieldOp.UBFM) = false from rfl,
      show (BitfieldOp.BFM == BitfieldOp.SBFM) = false from rfl,
      show Nat.shiftLeft 1 2 - 1 = 3 from rfl,
      show Nat.shiftLeft 1 6 - 1 = 63 from rfl,
      Bool.false_eq_true, ↓reduceIte, ext16b_self_8_eq, mapSimdLanes_dup2s,
      zipSimdLanes_ushl2s_v11, zipSimdLanes_ushl2s_v10,
      permute_zip1_4h, permute_zip1_2s,
      getSimdLane16_eq_zext _ 0 (by decide), getSimdLane16_eq_zext _ 1 (by decide),
      getSimdLane16_eq_zext _ 2 (by decide), getSimdLane16_eq_zext _ 3 (by decide),
      getSimdLane16_eq_zext _ 4 (by decide), getSimdLane16_eq_zext _ 5 (by decide),
      getSimdLane16_eq_zext _ 6 (by decide), getSimdLane16_eq_zext _ 7 (by decide),
      trunc64_zext128_16, trunc8_zext64_32, trunc32_zext64_16]
    dsimp only [getSimdLane, setSimdLane, Arm64.leBytes64]
    simp only [show ((1#128 <<< 8) - 1#128) = 255#128 from rfl,
      show ((1#128 <<< 16) - 1#128) = 65535#128 from rfl,
      show ((1#128 <<< 32) - 1#128) = 4294967295#128 from rfl,
      Nat.reduceMul]
    rw [← neonSerialize11Bytes_eq]
    unfold neonSerialize11Bytes neonSerialize11Half
    simp only [lane16, Fin.val_zero, Fin.val_one,
      show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl, Nat.reduceMul,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.and_self,
      List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      rcases bit with _ | _ | _ | _ | _ | _ | _ | _ | bit <;>
        first | omega | simp only [
          ↓reduceIte, getLsbD_ushl4h_v8, getLsbD_ushl8b_v12, getLsbD_uzp1_8b,
          BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
          BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
          Ntt1024Base.mask16_getLsbD, Ntt1024Base.mask32_getLsbD,
          LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.getLsbD_0xffffffffffffffff_128,
          LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.getLsbD_0xffffffff_64,
          LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.getLsbD_0xffff_64,
          hm07ff_128, hmff_128, hmv9_128, hmnh0_128, hmnh2_128, hmnb1_128, hmnb2_128, hmnb6_128,
          hm63_64, hm3_64, hmn3_64, hm2047_16,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceLT, Nat.reduceLeDiff,
          and_self, true_and, and_true, false_and, and_false, or_self, true_or, or_true, false_or, or_false,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
          Bool.or_self, Bool.and_self]
  conv in ptsTo (dstPtr + _) .full _ => change ptsTo _ .full bsActual; rw [hbytes_eq]
  clear hbytes_eq bsActual
  let_goal_rb rbNext
  have hnext := hcont rbNext
    ⟨rbNext.x0, rbNext.x1, rbNext.x2, rbNext.x3, rbNext.x10, rbNext.x11, rbNext.x12,
     rbNext.x13, rbNext.x14, rbNext.x15, rbNext.x16, rbNext.x17, rbNext.x18, rbNext.pstate,
     rbNext.fpsr, rbNext.simd.v0, rbNext.simd.v1, rbNext.simd.v2, rbNext.simd.v3,
     rbNext.simd.v4, rbNext.simd.v5, rbNext.simd.v6, rbNext.simd.v7,
     rbNext.simd.v16, rbNext.simd.v17, rbNext.simd.v18, rbNext.simd.v19, by
       dsimp +zetaDelta only [rbNext]; rw [hv8, hv9, hv10, hv11, hv12]⟩ rfl
  refine AtomSep.Reaches.mono_pre ?_ hnext; sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux
