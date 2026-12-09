/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.UuidDefs

/-!
# `uuid` SIMD Hex-Formatting Helpers (`LibsignalBinary.Proofs.Wire.UuidAux`)

Internal SIMD `format_simple` equivalence supporting `LibsignalBinary.Proofs.Wire.Uuid`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.UuidAux

open Arm64
open AtomSep.Pure (lane8 lanes8 leBytes128_eq_lanes8)
open LibsignalBinary.Generated.Wire (cst16_off30Atom)
open LibsignalBinary.Proofs.Wire.UuidDefs (
  encodeHexNibble uuidFormatSimple
  mask8_getLsbD lane8_orr_and_shift lane8_mapSimdLanes_true8 lane8_mapSimdLanes_false8
  lane8_zipSimdLanes_true8 hex_encode_hi_byte hex_encode_lo_byte
  ult_zeroExtend128_8 setWidth8_add_zeroExtend128 setWidth8_ushr4_zeroExtend128
  setWidth8_ite_255_0 lane8_const_eq lane8_evalSimdPermute_zip1
)

private theorem lane8_zeroExtend128_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat)
    {i : Nat} (hi : i < 8) :
    lane8 (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) i = bs.getD (off + i) 0#8 := by
  have heq : lane8 (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) i =
      lane8 (word128OfBytesLE bs off) i := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [AtomSep.Pure.getLsbD_lane8 _ i k hk, AtomSep.Pure.getLsbD_lane8 _ i k hk]
    unfold word128OfBytesLE
    have hlt64 : i * 8 + k < 64 := by omega
    have hlt128 : i * 8 + k < 128 := by omega
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    simp [hlt64, hlt128]
  rw [heq, AtomSep.Pure.lane8_word128OfBytesLE bs off (by omega)]

@[expose] def ushll8ZeroVal (w : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:8] do
      let lane64 := (BitVec.truncate 64 w >>> (i * 8)) &&& 255#64
      acc := acc ||| (BitVec.zeroExtend 128 lane64 <<< (i * 16))
    return acc

private theorem zeroExtend128_trunc64_byte_eq (w : BitVec 128) {k : Nat} (hk : k < 8) :
    BitVec.zeroExtend 128 ((BitVec.truncate 64 w >>> (k * 8)) &&& 255#64) =
      ((lane8 w k).zeroExtend 128) &&& 0xff#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  simp only [BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.truncate_eq_setWidth, mask8_getLsbD]
  have h255 : (255#64 : BitVec 64) = (0xff#128).setWidth 64 := rfl
  rw [h255]; simp only [BitVec.getLsbD_setWidth, mask8_getLsbD]
  by_cases hb8 : b < 8
  · rw [AtomSep.Pure.getLsbD_lane8 w k b hb8]
    simp [hb8, show b < 64 by omega, show k * 8 + b < 64 by omega]
  · simp [hb8]

private theorem lane8_ushll8ZeroVal (w : BitVec 128) {j : Nat} (hj : j < 16) :
    lane8 (ushll8ZeroVal w) j = if j % 2 = 0 then lane8 w (j / 2) else 0#8 := by
  have heq : ushll8ZeroVal w =
      (List.range 8).foldl (fun acc i =>
        acc ||| ((((lane8 w i).zeroExtend 128) &&& 0xff#128) <<< ((2 * i) * 8))) 0#128 := by
    dsimp only [ushll8ZeroVal]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', show [:8].size = 8 from rfl,
      List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
      Id.run, Pure.pure, Bind.bind]
    dsimp only [List.range, List.range.loop, List.foldl]
    rw [zeroExtend128_trunc64_byte_eq w (by decide : 0 < 8),
        zeroExtend128_trunc64_byte_eq w (by decide : 1 < 8),
        zeroExtend128_trunc64_byte_eq w (by decide : 2 < 8),
        zeroExtend128_trunc64_byte_eq w (by decide : 3 < 8),
        zeroExtend128_trunc64_byte_eq w (by decide : 4 < 8),
        zeroExtend128_trunc64_byte_eq w (by decide : 5 < 8),
        zeroExtend128_trunc64_byte_eq w (by decide : 6 < 8),
        zeroExtend128_trunc64_byte_eq w (by decide : 7 < 8)]
  rw [heq]; dsimp only [List.range, List.range.loop, List.foldl]
  simp only [lane8_orr_and_shift _ _ _ hj]
  have htrunc8 : ∀ v : BitVec 8, (v.zeroExtend 128).setWidth 8 = v := fun v => by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  simp only [AtomSep.Pure.lane8_zero, BitVec.zero_or, htrunc8]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, h => omega

@[expose] def formatSimpleHalfVec (dHalf shiftVec : BitVec 128) : BitVec 128 :=
  let vZip := AndOp.and
    (AtomSep.evalSimdPermuteVal true 0#2 3#3 dHalf dHalf)
    21262780079976241823186373959458164735#128
  let vCmp := Arm64.zipSimdLanes true 8 vZip
    (word128OfBytesLE (AtomSep.Pure.readSlice cst16_off30Atom.bytes 0 16) 0)
    (fun a b => if b.ult a = true then 255#128 else 0#128)
  let vHi := ushll8ZeroVal (Arm64.mapSimdLanes false 8 dHalf (fun lane => lane >>> 4))
  let vNib := XorOp.xor vHi (AndOp.and (XorOp.xor vHi vZip)
    (1324055902416102970674609367438786815#128).not)
  Arm64.zipSimdLanes true 8 (vCmp &&& shiftVec)
    (Arm64.zipSimdLanes true 8 vNib 64053151420411946063694043751862251568#128 (fun a b => a + b))
    (fun a b => a + b)

private theorem lane8_shiftVec_eq (w2 : BitVec 64) {j : Nat} (hj : j < 16) :
    lane8
      (Arm64.mapSimdLanes true 8 0#128 (fun _ =>
        BitVec.zeroExtend 128
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitVec.truncate 32 w2 != BitVec.truncate 32 0#64) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 39#64)))) &&& 255#128)) j =
      (if (BitVec.truncate 32 w2 != 0#32) then 0x07#8 else 0x27#8) := by
  rw [lane8_mapSimdLanes_true8 _ _ hj]
  have hz : BitVec.truncate 32 0#64 = 0#32 := rfl
  rw [hz]; cases (BitVec.truncate 32 w2 != 0#32) <;> decide

private theorem lane8_formatSimpleHalfVec (bs : List (BitVec 8)) (off : Nat) (w2 : BitVec 64)
    {j : Nat} (hj : j < 16) :
    lane8
      (formatSimpleHalfVec
        (BitVec.zeroExtend 128 (word64OfBytesLE bs off))
        (Arm64.mapSimdLanes true 8 0#128 (fun _ =>
          BitVec.zeroExtend 128
            (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (if (BitVec.truncate 32 w2 != BitVec.truncate 32 0#64) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)
                else BitVec.zeroExtend 64 (BitVec.truncate 32 39#64)))) &&& 255#128))) j =
      (let b := bs.getD (off + j / 2) 0#8
       let upper := BitVec.truncate 32 w2 != 0#32
       if j % 2 = 0 then encodeHexNibble upper (b >>> 4)
       else encodeHexNibble upper (b &&& 0x0f#8)) := by
  have hc30 : lane8 64053151420411946063694043751862251568#128 j = 0x30#8 :=
    lane8_const_eq _ _ (by decide) hj
  have hbic : lane8 21262780079976241823186373959458164735#128 j =
      (if j % 2 = 0 then 0xff#8 else 0x0f#8) := by
    have h_all : ∀ k : Fin 16, lane8 21262780079976241823186373959458164735#128 k.val =
        (if k.val % 2 = 0 then 0xff#8 else 0x0f#8) := by decide
    exact h_all ⟨j, hj⟩
  have hv4 : lane8 1324055902416102970674609367438786815#128 j =
      (if j % 2 = 0 then 0xff#8 else 0x00#8) := by
    have h_all : ∀ k : Fin 16, lane8 1324055902416102970674609367438786815#128 k.val =
        (if k.val % 2 = 0 then 0xff#8 else 0x00#8) := by decide
    exact h_all ⟨j, hj⟩
  have hcst : lane8 (word128OfBytesLE (AtomSep.Pure.readSlice cst16_off30Atom.bytes 0 16) 0) j =
      (if j % 2 = 0 then 0x9f#8 else 0x09#8) := by
    have h_all : ∀ k : Fin 16,
        lane8 (word128OfBytesLE (AtomSep.Pure.readSlice cst16_off30Atom.bytes 0 16) 0) k.val =
        (if k.val % 2 = 0 then 0x9f#8 else 0x09#8) := by decide
    exact h_all ⟨j, hj⟩
  have hj2 : j / 2 < 8 := by omega
  unfold formatSimpleHalfVec
  change lane8 (
    Arm64.zipSimdLanes true 8
      ((Arm64.zipSimdLanes true 8
          (AtomSep.evalSimdPermuteVal true 0#2 3#3
            (BitVec.zeroExtend 128 (word64OfBytesLE bs off))
            (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) &&&
            21262780079976241823186373959458164735#128)
          (word128OfBytesLE (AtomSep.Pure.readSlice cst16_off30Atom.bytes 0 16) 0)
          (fun a b => if b.ult a = true then 255#128 else 0#128)) &&& _)
      (Arm64.zipSimdLanes true 8
        ((ushll8ZeroVal (Arm64.mapSimdLanes false 8
            (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) (fun lane => lane >>> 4))) ^^^
          (((ushll8ZeroVal (Arm64.mapSimdLanes false 8
              (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) (fun lane => lane >>> 4))) ^^^
            (AtomSep.evalSimdPermuteVal true 0#2 3#3
              (BitVec.zeroExtend 128 (word64OfBytesLE bs off))
              (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) &&&
              21262780079976241823186373959458164735#128)) &&&
            ~~~1324055902416102970674609367438786815#128))
        64053151420411946063694043751862251568#128 (fun a b => a + b))
      (fun a b => a + b)) j = _
  simp only [lane8_zipSimdLanes_true8 _ _ _ hj,
    AtomSep.Pure.lane8_and, AtomSep.Pure.lane8_eor, AtomSep.Pure.lane8_not _ hj,
    lane8_shiftVec_eq w2 hj, lane8_evalSimdPermute_zip1 _ _ hj, lane8_ushll8ZeroVal _ hj,
    lane8_mapSimdLanes_false8 _ _ (by omega : j / 2 < 16),
    lane8_zeroExtend128_word64OfBytesLE bs off hj2,
    setWidth8_ushr4_zeroExtend128, hc30, hbic, hv4, hcst,
    setWidth8_add_zeroExtend128, ult_zeroExtend128_8, setWidth8_ite_255_0]
  by_cases heven : j % 2 = 0
  · simp only [heven, hj2, ↓reduceIte]
    have h1 : bs.getD (off + j / 2) 0#8 &&& 0xff#8 = bs.getD (off + j / 2) 0#8 := by
      have : ∀ x : BitVec 8, x &&& 0xff#8 = x := by decide
      exact this _
    have h2 : ∀ x y : BitVec 8, x ^^^ ((x ^^^ y) &&& ~~~0xff#8) = x := by
      intro x y; have hn : (~~~0xff#8) = 0x00#8 := rfl; rw [hn, BitVec.and_zero, BitVec.xor_zero]
    rw [h1, h2]; exact hex_encode_hi_byte (BitVec.truncate 32 w2 != 0#32) (bs.getD (off + j / 2) 0#8)
  · simp only [heven, ↓reduceIte]
    have h2 : ∀ y : BitVec 8, 0#8 ^^^ ((0#8 ^^^ y) &&& ~~~0x00#8) = y := by
      intro y; have hn : (~~~0x00#8) = 0xff#8 := rfl
      have ha : ∀ z : BitVec 8, z &&& 0xff#8 = z := by decide
      rw [hn, BitVec.zero_xor, ha, BitVec.zero_xor]
    rw [h2]; exact hex_encode_lo_byte (BitVec.truncate 32 w2 != 0#32) (bs.getD (off + j / 2) 0#8)

theorem leBytes128_formatSimple_eq (bs : List (BitVec 8)) (w2 : BitVec 64) :
    let shiftVec := Arm64.mapSimdLanes true 8 0#128 (fun _ =>
      BitVec.zeroExtend 128
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (BitVec.truncate 32 w2 != BitVec.truncate 32 0#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 39#64)))) &&& 255#128)
    leBytes128 (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE bs 0)) shiftVec) ++
      leBytes128 (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE bs 8)) shiftVec) =
      uuidFormatSimple (BitVec.truncate 32 w2 != 0#32) bs := by
  intro shiftVec
  rw [leBytes128_eq_lanes8, leBytes128_eq_lanes8]
  apply List.ext_getElem
  · simp [uuidFormatSimple]
  · intro k _hk1 hk2
    have hk : k < 32 := by simpa [uuidFormatSimple] using hk2
    simp only [uuidFormatSimple, List.getElem_map, List.getElem_range]
    by_cases hk16 : k < 16
    · rw [List.getElem_append_left (by simp [hk16]), AtomSep.Pure.getElem_lanes8,
          lane8_formatSimpleHalfVec bs 0 w2 hk16]; simp
    · have hsub : k - 16 < 16 := by omega
      have hlen0 : (lanes8 (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE bs 0)) shiftVec)).length = 16 :=
        AtomSep.Pure.lanes8_length _
      rw [List.getElem_append_right (by omega)]
      simp only [hlen0]
      rw [AtomSep.Pure.getElem_lanes8, lane8_formatSimpleHalfVec bs 8 w2 hsub]
      simp [show 8 + (k - 16) / 2 = k / 2 by omega, show ((k - 16) % 2 = 0) ↔ (k % 2 = 0) by omega]

end LibsignalBinary.Proofs.Wire.UuidAux
