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
import ProofLib.SymExec.BlockChunk

/-!
# `uuid` SIMD Hex-Formatting & Hyphen-Insertion Helpers (`LibsignalBinary.Proofs.Wire.UuidAux`)

Internal SIMD `format_simple` equivalence and `<Uuid as Display>::fmt` tail helper lemmas
supporting `LibsignalBinary.Proofs.Wire.Uuid` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.UuidAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToUninit regsOwn StackBelow Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon.Pure (lane8 lanes8 leBytes128_eq_lanes8)
open LibsignalBinary.Generated.Wire (
  rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  cst16_off30Atom
)
open LibsignalBinary.Proofs.Wire.UuidDefs (
  formatterWriteStrSym formatterWriteStrSpec formatterWriteStrSpec_frameX16
  formatterWriteStrSpec_frameX30 encodeHexNibble uuidFormatSimple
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
    rw [Carbon.Pure.getLsbD_lane8 _ i k hk, Carbon.Pure.getLsbD_lane8 _ i k hk]
    unfold word128OfBytesLE
    have hlt64 : i * 8 + k < 64 := by omega
    have hlt128 : i * 8 + k < 128 := by omega
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    simp [hlt64, hlt128]
  rw [heq, Carbon.Pure.lane8_word128OfBytesLE bs off (by omega)]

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
  · rw [Carbon.Pure.getLsbD_lane8 w k b hb8]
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
  simp only [Carbon.Pure.lane8_zero, BitVec.zero_or, htrunc8]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, h => omega

@[expose] def formatSimpleHalfVec (dHalf shiftVec : BitVec 128) : BitVec 128 :=
  let vZip := AndOp.and
    (Carbon.evalSimdPermuteVal true 0#2 3#3 dHalf dHalf)
    21262780079976241823186373959458164735#128
  let vCmp := Arm64.zipSimdLanes true 8 vZip
    (word128OfBytesLE (Carbon.Pure.readSlice cst16_off30Atom.bytes 0 16) 0)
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
  have hcst : lane8 (word128OfBytesLE (Carbon.Pure.readSlice cst16_off30Atom.bytes 0 16) 0) j =
      (if j % 2 = 0 then 0x9f#8 else 0x09#8) := by
    have h_all : ∀ k : Fin 16,
        lane8 (word128OfBytesLE (Carbon.Pure.readSlice cst16_off30Atom.bytes 0 16) 0) k.val =
        (if k.val % 2 = 0 then 0x9f#8 else 0x09#8) := by decide
    exact h_all ⟨j, hj⟩
  have hj2 : j / 2 < 8 := by omega
  unfold formatSimpleHalfVec
  change lane8 (
    Arm64.zipSimdLanes true 8
      ((Arm64.zipSimdLanes true 8
          (Carbon.evalSimdPermuteVal true 0#2 3#3
            (BitVec.zeroExtend 128 (word64OfBytesLE bs off))
            (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) &&&
            21262780079976241823186373959458164735#128)
          (word128OfBytesLE (Carbon.Pure.readSlice cst16_off30Atom.bytes 0 16) 0)
          (fun a b => if b.ult a = true then 255#128 else 0#128)) &&& _)
      (Arm64.zipSimdLanes true 8
        ((ushll8ZeroVal (Arm64.mapSimdLanes false 8
            (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) (fun lane => lane >>> 4))) ^^^
          (((ushll8ZeroVal (Arm64.mapSimdLanes false 8
              (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) (fun lane => lane >>> 4))) ^^^
            (Carbon.evalSimdPermuteVal true 0#2 3#3
              (BitVec.zeroExtend 128 (word64OfBytesLE bs off))
              (BitVec.zeroExtend 128 (word64OfBytesLE bs off)) &&&
              21262780079976241823186373959458164735#128)) &&&
            ~~~1324055902416102970674609367438786815#128))
        64053151420411946063694043751862251568#128 (fun a b => a + b))
      (fun a b => a + b)) j = _
  simp only [lane8_zipSimdLanes_true8 _ _ _ hj,
    Carbon.Pure.lane8_and, Carbon.Pure.lane8_eor, Carbon.Pure.lane8_not _ hj,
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
    · rw [List.getElem_append_left (by simp [hk16]), Carbon.Pure.getElem_lanes8,
          lane8_formatSimpleHalfVec bs 0 w2 hk16]; simp
    · have hsub : k - 16 < 16 := by omega
      have hlen0 : (lanes8 (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE bs 0)) shiftVec)).length = 16 :=
        Carbon.Pure.lanes8_length _
      rw [List.getElem_append_right (by omega)]
      simp only [hlen0]
      rw [Carbon.Pure.getElem_lanes8, lane8_formatSimpleHalfVec bs 8 w2 hsub]
      simp [show 8 + (k - 16) / 2 = k / 2 by omega, show ((k - 16) % 2 = 0) ↔ (k % 2 = 0) by omega]

theorem stack_slot_bound {sp : BitVec 64} {frame off len : Nat}
    (hf : frame ≤ sp.toNat) (hsub : off + len ≤ frame) (hf64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le]
    · simp [Nat.mod_eq_of_lt hf64]
    · rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hf64, hf]
  have h2 : (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
    rw [BitVec.toNat_add, h1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem leBytes32_word32_4 (a0 a1 a2 a3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [a0, a1, a2, a3] 0) = [a0, a1, a2, a3] := by
  simpa using Carbon.Pure.leBytes32_word32OfBytesLE (xs := [a0, a1, a2, a3]) (off := 0) (by simp)

theorem leBytes64_word64_8 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) :
    leBytes64 (word64OfBytesLE [a0, a1, a2, a3, a4, a5, a6, a7] 0) =
      [a0, a1, a2, a3, a4, a5, a6, a7] := by
  simpa using Carbon.Pure.leBytes64_word64OfBytesLE
    (xs := [a0, a1, a2, a3, a4, a5, a6, a7]) (off := 0) (by simp)

theorem leBytes32_word32_8_0 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) :
    leBytes32 (word32OfBytesLE [a0, a1, a2, a3, a4, a5, a6, a7] 0) = [a0, a1, a2, a3] := by
  simpa using Carbon.Pure.leBytes32_word32OfBytesLE
    (xs := [a0, a1, a2, a3, a4, a5, a6, a7]) (off := 0) (by simp)

theorem leBytes32_word32_8_4 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) :
    leBytes32 (word32OfBytesLE [a0, a1, a2, a3, a4, a5, a6, a7] 4) = [a4, a5, a6, a7] := by
  simpa using Carbon.Pure.leBytes32_word32OfBytesLE
    (xs := [a0, a1, a2, a3, a4, a5, a6, a7]) (off := 4) (by simp)

theorem trunc8_45_eq_2d :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)) = 0x2d#8 := rfl

theorem trunc8_45_raw_eq_2d :
    BitVec.truncate 8 45#64 = 0x2d#8 := rfl

local macro "norm_fmt_buf" : tactic => `(tactic| (
  conv =>
    arg 3
    dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice,
      List.length, List.take, List.drop, List.nil_append, List.cons_append]
  repeat rw [Carbon.truncate32_zeroExtend64]
  repeat rw [leBytes32_word32_8_0]
  repeat rw [leBytes32_word32_8_4]
  repeat rw [leBytes32_word32_4]
  repeat rw [leBytes64_word64_8]
  repeat rw [trunc8_45_eq_2d]
  repeat rw [trunc8_45_raw_eq_2d]
  conv =>
    arg 3
    dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice,
      List.length, List.take, List.drop, List.nil_append, List.cons_append]
))

@[elab_as_elim]
theorem elim_list32 {P : List (BitVec 8) → Prop} {s : List (BitVec 8)}
    (hs : s.length = 32)
    (hk : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
            b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8,
      P [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) :
    P s := by
  rcases s with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15,
    _ | ⟨x16, _ | ⟨x17, _ | ⟨x18, _ | ⟨x19, _ | ⟨x20, _ | ⟨x21, _ | ⟨x22, _ | ⟨x23,
    _ | ⟨x24, _ | ⟨x25, _ | ⟨x26, _ | ⟨x27, _ | ⟨x28, _ | ⟨x29, _ | ⟨x30, _ | ⟨x31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp only [List.length_cons, List.length_nil] at hs; omega)
    | exact hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[expose] def insertUuidHyphens (s : List (BitVec 8)) : List (BitVec 8) :=
  s.take 8 ++ [0x2d#8] ++
  (s.drop 8).take 4 ++ [0x2d#8] ++
  (s.drop 12).take 4 ++ [0x2d#8] ++
  (s.drop 16).take 4 ++ [0x2d#8] ++
  s.drop 20

@[simp] theorem insertUuidHyphens_cons32_length
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (insertUuidHyphens
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]).length =
      36 := rfl

private theorem merge_ptsTo_insertHyphens_sp8 (sp0 : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (ptsTo (sp0 + 8#64) .full
       [b0, b1, b2, b3, b4, b5, b6, b7, 0x2d#8,
        b8, b9, b10, b11, 0x2d#8,
        b12, b13, b14, b15, 0x2d#8,
        b16, b17, b18, b19, 0x2d#8,
        b20, b21, b22, b23, b24, b25, b26, b27] ∗
     ptsTo (sp0 + 40#64) .full [b28, b29, b30, b31]) ⊢
      ptsTo (sp0 + 8#64) .full
        (insertUuidHyphens
          [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
           b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  dsimp only [insertUuidHyphens, List.take, List.drop, List.cons_append, List.nil_append]
  have hadd :
      sp0 + 8#64 +
        BitVec.ofNat 64
          ([b0, b1, b2, b3, b4, b5, b6, b7, 0x2d#8,
            b8, b9, b10, b11, 0x2d#8,
            b12, b13, b14, b15, 0x2d#8,
            b16, b17, b18, b19, 0x2d#8,
            b20, b21, b22, b23, b24, b25, b26, b27] : List (BitVec 8)).length =
      sp0 + 40#64 := by
    dsimp only [List.length]; rw [Carbon.atomAddr_add_off_add]
  rw [← hadd, ← Carbon.ptsTo_append (by dsimp only [List.length]; decide)]
  exact Entails.rfl

private theorem unfold_ptsTo_insertHyphens (addr : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo addr .full
      (insertUuidHyphens
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ⊢
    ptsTo addr .full
      [b0, b1, b2, b3, b4, b5, b6, b7, 0x2d#8,
       b8, b9, b10, b11, 0x2d#8,
       b12, b13, b14, b15, 0x2d#8,
       b16, b17, b18, b19, 0x2d#8,
       b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] :=
  Entails.rfl

theorem uuid_display_fmt_tail_60 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ)
    (rb rbMid : MachineRegs)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl)
    (hven_ws : pl.veneerAt
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id
      0x74 = none)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 96 ≤ rb.sp.toNat)
    (hdst36 : (rb.sp - 96#64 + 8#64).toNat + 36 ≤ 2 ^ 64)
    (hwrite_str : ∀ strPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
        (formatterWriteStrSpec writeStackNeed fmtRecv onWrite rb.x1 strPtr .full
          (insertUuidHyphens
            [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
             b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) s))
    (hx0 : rbMid.x0 = rb.x1)
    (hx1 : rbMid.x1 = rb.sp - 96#64 + 8#64)
    (hx2 : rbMid.x2 = 36#64)
    (hx8 : rbMid.x8 = BitVec.zeroExtend 64 (word32OfBytesLE [b28, b29, b30, b31] 0))
    (hx9 : rbMid.x9 = BitVec.zeroExtend 64 (word32OfBytesLE [b16, b17, b18, b19] 0))
    (hx10 : rbMid.x10 = 45#64)
    (hx11 : rbMid.x11 = word64OfBytesLE [b20, b21, b22, b23, b24, b25, b26, b27] 0)
    (hcs_mid : Carbon.CalleeSavedPreserved
      { rb with x19 := rbMid.x19, x29 := rbMid.x29, sp := rbMid.sp } rbMid)
    (hsp_mid : rbMid.sp = rb.sp - 96#64) :
    Reaches onExit
      (pl.atomAddr
        rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id +
        96#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsTo (rb.sp - 96#64 + 8#64) .full
          [b0, b1, b2, b3, b4, b5, b6, b7, 0x2d#8,
           b8, b9, b10, b11, 0x2d#8,
           b12, b13, b14, b15,
           b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ∗
        ptsTo (rb.sp - 96#64 + 56#64) .full [b28, b29, b30, b31] ∗
        StackBelow (rb.sp - 96#64) (96 + writeStackNeed - 96) ∗
        ptsTo rb.x0 dq uuid ∗
        ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 96#64 + 80#64 + 8#64) 8 ∗
        ptsToUninit (rb.sp - 96#64) 8 ∗
        ptsToUninit (rb.sp - 96#64 + 40#64) 4 ∗
        ptsToUninit (rb.sp - 96#64 + 44#64) 12 ∗
        ptsToUninit (rb.sp - 96#64 + 60#64) 4 ∗
        ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        fmtRecv rb.x1 s false)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        Carbon.sepExists fun rb' =>
          ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (96 + writeStackNeed) ∗
          ptsTo rb.x0 dq uuid ∗
          Carbon.sepExists fun failed =>
            Carbon.sepExists fun s' =>
              ⌜onWrite s
                  (insertUuidHyphens
                    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
                  s' failed ∧
                rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              fmtRecv rb.x1 s' failed) := by
  have hsp_mid_al : rbMid.sp.toNat % 16 = 0 := by
    rw [hsp_mid, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (96#64).toNat ≤ rb.sp.toNat from hsp_bound))]
    change (rb.sp.toNat - 96) % 16 = 0; omega
  have hdst32 : (rb.sp - 96#64 + 8#64).toNat + 32 ≤ 2 ^ 64 := by omega
  have hdst44 : (rb.sp - 96#64 + 40#64).toNat + 4 ≤ 2 ^ 64 :=
    stack_slot_bound hsp_bound (by decide) (by decide)
  sym_step; rw [hx8, hx9, hx10, hx11]; norm_fmt_buf
  sym_step; norm_fmt_buf
  sym_step; norm_fmt_buf
  sym_step; norm_fmt_buf
  sym_step; norm_fmt_buf
  sep_rw [merge_ptsTo_insertHyphens_sp8 (rb.sp - 96#64)
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31]
  have hws := hwrite_str (rb.sp - 96#64 + 8#64)
  rw [hx0, hx1, hx2,
      hcs_mid.x20_eq, hcs_mid.x21_eq, hcs_mid.x22_eq, hcs_mid.x23_eq, hcs_mid.x24_eq,
      hcs_mid.x25_eq, hcs_mid.x26_eq, hcs_mid.x27_eq, hcs_mid.x28_eq, hsp_mid]
  sym_call hws
  have h64_bound : (rb.sp - 96#64 + 64#64).toNat + 16 ≤ 2 ^ 64 :=
    stack_slot_bound hsp_bound (by decide) (by decide)
  have h80_bound : (rb.sp - 96#64 + 80#64).toNat + 8 ≤ 2 ^ 64 :=
    stack_slot_bound hsp_bound (by decide) (by decide)
  have hd8 : BitVec.truncate 64 rbMid.simd.v8 = BitVec.truncate 64 rb.simd.v8 := hcs_mid.d8_eq
  have hd9 : BitVec.truncate 64 rbMid.simd.v9 = BitVec.truncate 64 rb.simd.v9 := hcs_mid.d9_eq
  have hd10 : BitVec.truncate 64 rbMid.simd.v10 = BitVec.truncate 64 rb.simd.v10 := hcs_mid.d10_eq
  have hd11 : BitVec.truncate 64 rbMid.simd.v11 = BitVec.truncate 64 rb.simd.v11 := hcs_mid.d11_eq
  have hd12 : BitVec.truncate 64 rbMid.simd.v12 = BitVec.truncate 64 rb.simd.v12 := hcs_mid.d12_eq
  have hd13 : BitVec.truncate 64 rbMid.simd.v13 = BitVec.truncate 64 rb.simd.v13 := hcs_mid.d13_eq
  have hd14 : BitVec.truncate 64 rbMid.simd.v14 = BitVec.truncate 64 rb.simd.v14 := hcs_mid.d14_eq
  have hd15 : BitVec.truncate 64 rbMid.simd.v15 = BitVec.truncate 64 rb.simd.v15 := hcs_mid.d15_eq
  sym_steps
  sep_rw [unfold_ptsTo_insertHyphens (rb.sp - 96#64 + 8#64)
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31]
  sym_stack_free
  sym_ret

end LibsignalBinary.Proofs.Wire.UuidAux
