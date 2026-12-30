/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.AesV5Armv8ExpandKeyDecomp

/-!
# ARMv8 Hardware AES-256 Key Expansion (`LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand`)

ProofLib V5 (`v0.92.0`) Tier-1 `BufReaches` + `arm64BufRawSem` verification of
`aes::armv8::expand::expand_key::<32, 15>` (`armv8ExpandKeyAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand

open Arm64
open Arm64.Obj (RelocKind)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  ptsTo ptsToU128 ptsToUninit Entails ptsTo_uninit_of_full ptsToUninit_add
  sepConj_emp sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  pers_dup pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded CodeAtomLoadedG RelocSite
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord roDataAtomLoaded_noRelocs
  relaxableAdrpAddAt_some relaxableGotPairAt_some relaxableTlsIePairAt_some
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Core.V5 (
  Mem2RegPlan checkMem2Reg promoteFn planKeptRes BufCell BufMem BufReaches interpBufMem updateBytes
)
open ProofLib.Arm64.V5 (
  arm64BufRawSem abiCallOk_of_funcIR_promoted_noTpidr arm64WpPromotedBlock_of_bufReaches
  interpBufMem_arm64_init interpBufMem_arm64_uninit interpBufMem_arm64_nil
)
open GeneratedLean.VDec.AesV5Armv8ExpandKeyDecomp (
  aesArmv8ExpandKey_cc aesArmv8ExpandKey_ccTable aesArmv8ExpandKey_hints
  aesArmv8ExpandKey_l2 aesArmv8ExpandKey_lowerSound
)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  lanon_b2e906ae7460179022d5dd0225b3d3a2_12Atom lanon_b2e906ae7460179022d5dd0225b3d3a2_12AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_13AtomId
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  leBytes32_eq_u32ToBytesLE leBytes128_eq_u128ToBytesLE
  u32ToBytesLE_quad_eq u128ToBytesLE_bytesToU128LE roundKeys15_toList_eq roundKeys15At_eq_ptsTo
  uninit240_materialize_abi
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  aesRconWords bytesToU32LE u128OfU32sLE bytesToU128LE
  armv8SubWord armv8ExpandStep armv8ExpandKeyWords armv8PackRoundKeys
  armv8ExpandKey roundKeys15Bytes roundKeys15At
)

attribute [local irreducible] evalAesOp

/-- Short alias for the monomorphized `aes::armv8::expand::expand_key::<32, 15>` code atom. -/
abbrev armv8ExpandKeyAtom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the 40-byte `.rodata` `RCON` table atom (`[u32; 10]`). -/
abbrev aesRconAtom : AtomSep.ObjLink.ObjDataAtom :=
  lanon_b2e906ae7460179022d5dd0225b3d3a2_12Atom

/-! ## 1. `expandWords60At` 60-Word Stack Layout & 3-Slot Split/Fold -/

/-- Byte representation of 60 little-endian `u32` words (`240` B). -/
@[expose] def words60Bytes (ws : Vector (BitVec 32) 60) : List (BitVec 8) :=
  (ws.toList.map Arm64.leBytes32).flatten

/-- Flat 240-byte stack representation of the 60 `u32` words in `expand_key::<32, 15>`. -/
@[expose] def expandWords60At (base : BitVec 64) (ws : Vector (BitVec 32) 60) : SepProp :=
  ptsTo base .full (words60Bytes ws)

/-- Initial 60-word array `[key[0..8], 0, ..., 0]` materialized by the prologue. -/
@[expose] def armv8InitWords (keyBytes : List (BitVec 8)) : Vector (BitVec 32) 60 :=
  Vector.ofFn fun j : Fin 60 =>
    if j.val < 8 then bytesToU32LE keyBytes (4 * j.val) else 0#32

private theorem map_fixedLen_flatten_len {α : Type} (f : α → List (BitVec 8)) (k : Nat)
    (hf : ∀ x, (f x).length = k) (xs : List α) : (xs.map f).flatten.length = k * xs.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [hf, ih, Nat.mul_add, Nat.add_comm]

private theorem words60_toList_chunks (ws : Vector (BitVec 32) 60) :
    words60Bytes ws = roundKeys15Bytes (armv8PackRoundKeys ws) := by
  have h60 : ws.toList = List.ofFn (fun i : Fin 60 => ws[i.val]) :=
    List.ext_getElem (by simp) (fun _ _ _ => by rw [List.getElem_ofFn]; rfl)
  rw [words60Bytes, h60, roundKeys15Bytes, roundKeys15_toList_eq]
  simp only [armv8PackRoundKeys, Vector.getElem_ofFn, Nat.reduceMul, Nat.reduceAdd,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, leBytes32_eq_u32ToBytesLE,
    ← u32ToBytesLE_quad_eq, List.append_assoc]

theorem expandWords60At_eq_roundKeys15At (base : BitVec 64) (ws : Vector (BitVec 32) 60) :
    expandWords60At base ws = roundKeys15At base .full (armv8PackRoundKeys ws) := by
  rw [expandWords60At, roundKeys15At_eq_ptsTo, words60_toList_chunks]

private theorem words60Bytes_length (ws : Vector (BitVec 32) 60) :
    (words60Bytes ws).length = 240 := by
  rw [words60Bytes, map_fixedLen_flatten_len Arm64.leBytes32 4 (fun _ => rfl)]; simp

private theorem vec_flatten_split {α : Type} {n : Nat} (f : α → List (BitVec 8))
    (v : Vector α n) (i : Nat) (hi : i < n) :
    (v.toList.map f).flatten =
      ((v.toList.take i).map f).flatten ++ f v[i] ++ ((v.toList.drop (i + 1)).map f).flatten := by
  have hs : v.toList = v.toList.take i ++ [v[i]] ++ v.toList.drop (i + 1) := by
    have hd := List.drop_eq_getElem_cons (l := v.toList) (i := i) (by simp; omega)
    conv => lhs; rw [← List.take_append_drop i v.toList, hd]
    simp [Vector.getElem_toList]
  conv => lhs; rw [hs]
  simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem word32OfBytesLE_append_mid_at (a b c : List (BitVec 8)) (off : Nat) (hb : off + 4 ≤ b.length) :
    Arm64.word32OfBytesLE (a ++ b ++ c) (a.length + off) = Arm64.word32OfBytesLE b off := by
  unfold Arm64.word32OfBytesLE
  have hg (j : Nat) (hj : j < 4) : (a ++ b ++ c).getD (a.length + off + j) 0#8 = b.getD (off + j) 0#8 := by
    rw [Nat.add_assoc, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]

private theorem word128OfBytesLE_append_mid (a b c : List (BitVec 8)) (hb : b.length = 16) :
    Arm64.word128OfBytesLE (a ++ b ++ c) a.length = Arm64.word128OfBytesLE b 0 := by
  unfold Arm64.word128OfBytesLE Arm64.word64OfBytesLE
  simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
  have h0 := word32OfBytesLE_append_mid_at a b c 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, word32OfBytesLE_append_mid_at a b c 4 (by omega),
    word32OfBytesLE_append_mid_at a b c 8 (by omega), word32OfBytesLE_append_mid_at a b c 12 (by omega)]

private theorem updateBytes_append_mid (a b c b' : List (BitVec 8)) (hlen : b'.length = b.length) :
    updateBytes (a ++ b ++ c) a.length b' = a ++ b' ++ c := by
  unfold updateBytes
  have ht : (a ++ b ++ c).take a.length = a := by
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [ht, show a.length + b'.length = (a ++ b).length by rw [List.length_append, hlen],
    List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

private theorem roundKeys15Bytes_eq_map (rks : Vector (BitVec 128) 15) :
    roundKeys15Bytes rks = (rks.toList.map Arm64.leBytes128).flatten := by
  unfold roundKeys15Bytes; congr 1; apply List.map_congr_left
  intro x _; exact (leBytes128_eq_u128ToBytesLE x).symm

private theorem word32OfBytesLE_words60Bytes (ws : Vector (BitVec 32) 60) (i : Nat) (hi : i < 60) :
    Arm64.word32OfBytesLE (words60Bytes ws) (4 * i) = ws[i] := by
  have hlen : ((ws.toList.take i).map Arm64.leBytes32).flatten.length = 4 * i := by
    rw [map_fixedLen_flatten_len _ 4 (fun _ => rfl), List.length_take_of_le (by simp; omega)]
  have h := word32OfBytesLE_append_mid_at ((ws.toList.take i).map Arm64.leBytes32).flatten
    (Arm64.leBytes32 ws[i]) ((ws.toList.drop (i + 1)).map Arm64.leBytes32).flatten 0 (by simp [Arm64.leBytes32])
  rwa [hlen, Nat.add_zero, ← vec_flatten_split Arm64.leBytes32 ws i hi,
    AtomSep.Pure.word32OfBytesLE_leBytes32] at h

private theorem updateBytes_words60Bytes (ws : Vector (BitVec 32) 60) (i : Nat) (hi : i < 60) (v : BitVec 32) :
    updateBytes (words60Bytes ws) (4 * i) (Arm64.leBytes32 v) = words60Bytes (ws.setIfInBounds i v) := by
  have hlen : ((ws.toList.take i).map Arm64.leBytes32).flatten.length = 4 * i := by
    rw [map_fixedLen_flatten_len _ 4 (fun _ => rfl), List.length_take_of_le (by simp; omega)]
  have h := updateBytes_append_mid ((ws.toList.take i).map Arm64.leBytes32).flatten
    (Arm64.leBytes32 ws[i]) ((ws.toList.drop (i + 1)).map Arm64.leBytes32).flatten (Arm64.leBytes32 v)
    (by simp [Arm64.leBytes32])
  rw [hlen, ← vec_flatten_split Arm64.leBytes32 ws i hi] at h
  unfold words60Bytes
  rw [h, vec_flatten_split Arm64.leBytes32 (ws.setIfInBounds i v) i hi]
  simp only [Vector.toList_setIfInBounds, List.take_set_of_le (Nat.le_refl i),
    List.drop_set_of_lt (by omega : i < i + 1), Vector.getElem_setIfInBounds_self hi]

private theorem word128OfBytesLE_roundKeys15Bytes (rks : Vector (BitVec 128) 15) (i : Nat) (hi : i < 15) :
    Arm64.word128OfBytesLE (roundKeys15Bytes rks) (16 * i) = rks[i] := by
  have hlen : ((rks.toList.take i).map Arm64.leBytes128).flatten.length = 16 * i := by
    rw [map_fixedLen_flatten_len _ 16 (fun _ => rfl), List.length_take_of_le (by simp; omega)]
  have h := word128OfBytesLE_append_mid ((rks.toList.take i).map Arm64.leBytes128).flatten
    (Arm64.leBytes128 rks[i]) ((rks.toList.drop (i + 1)).map Arm64.leBytes128).flatten (by simp [Arm64.leBytes128])
  rwa [hlen, ← vec_flatten_split Arm64.leBytes128 rks i hi, ← roundKeys15Bytes_eq_map,
    AtomSep.Pure.word128OfBytesLE_leBytes128] at h

private theorem updateBytes_roundKeys15Bytes (rks : Vector (BitVec 128) 15) (i : Nat) (hi : i < 15) (v : BitVec 128) :
    updateBytes (roundKeys15Bytes rks) (16 * i) (Arm64.leBytes128 v) =
      roundKeys15Bytes (rks.setIfInBounds i v) := by
  have hlen : ((rks.toList.take i).map Arm64.leBytes128).flatten.length = 16 * i := by
    rw [map_fixedLen_flatten_len _ 16 (fun _ => rfl), List.length_take_of_le (by simp; omega)]
  have h := updateBytes_append_mid ((rks.toList.take i).map Arm64.leBytes128).flatten
    (Arm64.leBytes128 rks[i]) ((rks.toList.drop (i + 1)).map Arm64.leBytes128).flatten (Arm64.leBytes128 v)
    (by simp [Arm64.leBytes128])
  rw [hlen, ← vec_flatten_split Arm64.leBytes128 rks i hi, ← roundKeys15Bytes_eq_map] at h
  rw [h, roundKeys15Bytes_eq_map, vec_flatten_split Arm64.leBytes128 (rks.setIfInBounds i v) i hi]
  simp only [Vector.toList_setIfInBounds, List.take_set_of_le (Nat.le_refl i),
    List.drop_set_of_lt (by omega : i < i + 1), Vector.getElem_setIfInBounds_self hi]

private theorem word128OfBytesLE_key_0 {kb : List (BitVec 8)} (h : kb.length = 32) :
    Arm64.word128OfBytesLE kb 0 = bytesToU128LE (kb.take 16) := by
  have h16 : kb.take 16 = Arm64.leBytes128 (bytesToU128LE (kb.take 16)) := by
    rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_bytesToU128LE (by simp [h])]
  have hm := word128OfBytesLE_append_mid [] (Arm64.leBytes128 (bytesToU128LE (kb.take 16))) (kb.drop 16)
    (by simp [Arm64.leBytes128])
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128] at hm
  rwa [List.nil_append, ← h16, List.take_append_drop, List.length_nil] at hm

private theorem word128OfBytesLE_key_16 {kb : List (BitVec 8)} (h : kb.length = 32) :
    Arm64.word128OfBytesLE kb 16 = bytesToU128LE (kb.drop 16) := by
  have h16 : kb.drop 16 = Arm64.leBytes128 (bytesToU128LE (kb.drop 16)) := by
    rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_bytesToU128LE (by simp [h])]
  have hm := word128OfBytesLE_append_mid (kb.take 16) (Arm64.leBytes128 (bytesToU128LE (kb.drop 16))) []
    (by simp [Arm64.leBytes128])
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128] at hm
  rwa [List.append_nil, ← h16, List.take_append_drop, List.length_take_of_le (by omega)] at hm

/-! ## 2. `RCON` `.rodata` Lookup & Pure Loop Arithmetic Lemmas -/

private theorem checkAesRconWords :
    (List.finRange 10).all (fun i =>
      Arm64.word32OfBytesLE aesRconAtom.bytes (4 * i.val) == aesRconWords.getD i.val 0#32) =
    true := by decide +kernel

private theorem word32OfBytesLE_rcon (idx : Nat) (hidx : idx < 10) :
    Arm64.word32OfBytesLE aesRconAtom.bytes (4 * idx) = aesRconWords.getD idx 0#32 :=
  eq_of_beq (List.all_eq_true.mp checkAesRconWords ⟨idx, hidx⟩ (List.mem_finRange _))

private theorem k_and7_eq (k : Fin 52) :
    ((BitVec.ofNat 64 k.val + 8#64) &&& 7#64).toNat = (k.val + 8) % 8 := by
  have hk := k.isLt
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k.val + 8 < 2 ^ 64),
    show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem k_rcon_ea_eq (rconAddr : BitVec 64) (k : Fin 52) :
    (rconAddr + (((BitVec.ofNat 64 k.val + 8#64) >>> 3) <<< 2)) + 0xfffffffffffffffc#64 =
      rconAddr + BitVec.ofNat 64 (4 * ((k.val + 8) / 8 - 1)) := by
  rw [BitVec.add_assoc]; apply congrArg (rconAddr + ·); have hk := k.isLt
  have h1 : ((BitVec.ofNat 64 k.val + 8#64) >>> 3) <<< 2 = BitVec.ofNat 64 (4 * ((k.val + 8) / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
      show 8 % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega : k.val + 8 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm _ 4]
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * ((k.val + 8) / 8) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * ((k.val + 8) / 8 - 1) < 2 ^ 64),
    show (0xfffffffffffffffc : Nat) % 2 ^ 64 = 2 ^ 64 - 4 from rfl,
    show 4 * ((k.val + 8) / 8) + (2 ^ 64 - 4) = 2 ^ 64 + 4 * ((k.val + 8) / 8 - 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem trunc32_aese_dup_eq (w : BitVec 32) :
    (evalAesOp .AESE
      (mapSimdLanes true 32 0#128 (fun _ => (w.zeroExtend 64).zeroExtend 128 &&& (1#128 <<< 32 - 1#128)))
      0#128).truncate 32 = armv8SubWord w := by
  have hdup : mapSimdLanes true 32 0#128 (fun _ => (w.zeroExtend 64).zeroExtend 128 &&& (1#128 <<< 32 - 1#128)) =
      w ++ w ++ w ++ w := by
    have hmap : mapSimdLanes true 32 0#128 (fun _ => (w.zeroExtend 64).zeroExtend 128 &&& (1#128 <<< 32 - 1#128)) =
        let x := ((w.zeroExtend 64).zeroExtend 128 &&& (BitVec.allOnes 32).setWidth 128) &&& (BitVec.allOnes 32).setWidth 128
        (((0#128 ||| (x <<< 0)) ||| (x <<< 32)) ||| (x <<< 64)) ||| (x <<< 96) := by
      rw [show (1#128 <<< 32 - 1#128 : BitVec 128) = (BitVec.allOnes 32).setWidth 128 from rfl]
      dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    rw [hmap]; dsimp only; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp [h32, hi, show i < 64 by omega, show i < 96 by omega]
    · by_cases h64 : i < 64
      · simp [h32, h64, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
          show i - 32 < 128 by omega, show i < 96 by omega]
      · by_cases h96 : i < 96
        · simp [h32, h64, h96, hi, show ¬ (i - 32 < 32) by omega, show i - 32 < 64 by omega,
            show i - 64 < 32 by omega, show i - 64 < 64 by omega, show i - 64 < 128 by omega,
            show i - 32 - 32 = i - 64 by omega]
        · simp [h32, h64, h96, hi, show ¬ (i - 32 < 32) by omega, show ¬ (i - 64 < 32) by omega,
            show i - 96 < 32 by omega, show i - 96 < 64 by omega, show i - 96 < 128 by omega,
            show ¬ (i - 32 - 32 < 32) by omega, show i - 32 - 32 - 32 = i - 96 by omega]
  rw [hdup]; rfl

private def expandRemWords (ws : Vector (BitVec 32) 60) : (rem : Nat) → rem ≤ 52 → Vector (BitVec 32) 60
  | 0, _ => ws
  | rem + 1, _ => expandRemWords (armv8ExpandStep ws ⟨52 - (rem + 1), by omega⟩) rem (by omega)

private theorem expandRemWords_52_eq (keyBytes : List (BitVec 8)) :
    expandRemWords (armv8InitWords keyBytes) 52 (Nat.le_refl 52) = armv8ExpandKeyWords keyBytes := by
  have hgen : ∀ (rem : Nat) (hle : rem ≤ 52) (ws : Vector (BitVec 32) 60),
      expandRemWords ws rem hle =
        Fin.foldl rem (fun acc (j : Fin rem) => armv8ExpandStep acc ⟨52 - rem + j.val, by omega⟩) ws := by
    intro rem; induction rem with
    | zero => intros; rfl
    | succ rem ih =>
      intro hle ws; dsimp only [expandRemWords]
      rw [Fin.foldl_succ, ih (by omega)]
      congr 1; funext acc j; congr 1; ext; dsimp; omega
  simpa [armv8ExpandKeyWords, armv8InitWords] using hgen 52 (Nat.le_refl 52) (armv8InitWords keyBytes)

/-! ## 3. `AbiSpec` Contracts & Verification of `expand_key::<32, 15>` (`65` Reachable Insns) -/

/-- `AbiSpec` for `expand_key::<32, 15>` over initialized `roundKeys15At outPtr .full oldOut`. -/
@[expose] def armv8ExpandKey15Spec (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) (oldOut : Vector (BitVec 128) 15) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ keyBytes.length = 32⌝ ∗
    (roundKeys15At outPtr .full oldOut ∗ ptsTo keyPtr dqKey keyBytes)
  post := fun _ rb' =>
    ⌜rb'.x0 = outPtr⌝ ∗
    (roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes)

/-- `AbiSpec` for `expand_key::<32, 15>` over uninitialized `ptsToUninit outPtr 240`. -/
@[expose] def armv8ExpandKey15UninitSpec (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ keyBytes.length = 32⌝ ∗
    (ptsToUninit outPtr 240 ∗ ptsTo keyPtr dqKey keyBytes)
  post := fun _ rb' =>
    ⌜rb'.x0 = outPtr⌝ ∗
    (roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes)

@[simp] theorem armv8ExpandKey15UninitSpec_frameX16 (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) :
    (armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem armv8ExpandKey15UninitSpec_frameX30 (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) :
    (armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Persistent context for `expand_key::<32, 15>`: code atom + `.rodata` `RCON` table. -/
@[expose] def Armv8ExpandKeyCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded armv8ExpandKeyAtom pl ∗ RODataAtomLoaded aesRconAtom pl

instance instSepPersistentArmv8ExpandKeyCtx (pl : LinkPlacement) :
    SepPersistent (Armv8ExpandKeyCtx pl) := by unfold Armv8ExpandKeyCtx; infer_instance

/-! ## 4. Placement Veneer Erasure for Unreachable Panic Block & V5 Plan Setup -/

private def panicSubOverflowSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflow"

private def erasePanicVeneerPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun s =>
      if s == panicSubOverflowSym then
        (pl.veneerAt armv8ExpandKeyAtom.id 0x100).getD (pl.symAddr s)
      else pl.symAddr s
    veneerAt := fun id off =>
      if id == armv8ExpandKeyAtom.id then none else pl.veneerAt id off }

private theorem checkExpandAtomRelocs :
    armv8ExpandKeyAtom.relocs.all (fun r =>
      match r.target with
      | .atom _ _ => r.kind != .call26 && r.kind != .jump26
      | .sym s weak =>
        r.offset == 0x100 && r.kind == .call26 && s == panicSubOverflowSym && !weak && r.addend == 0) =
    true := by decide +kernel

private theorem codeAtomLoaded_erasePanicVeneerPl (pl : LinkPlacement) :
    CodeAtomLoaded armv8ExpandKeyAtom pl =
      CodeAtomLoaded armv8ExpandKeyAtom (erasePanicVeneerPl pl) := by
  have hrelOk : ∀ r ∈ armv8ExpandKeyAtom.relocs,
      match r.target with
      | .atom _ _ => r.kind ≠ .call26 ∧ r.kind ≠ .jump26
      | .sym s weak =>
        r.offset = 0x100 ∧ r.kind = .call26 ∧ s = panicSubOverflowSym ∧ weak = false ∧ r.addend = 0 := by
    intro r hr; have h := List.all_eq_true.mp checkExpandAtomRelocs r hr
    cases ht : r.target with
    | atom _ _ => simp only [ht, Bool.and_eq_true, bne_iff_ne] at h; exact h
    | sym _ _ => simp only [ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hsingle : ∀ (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite),
      r ∈ armv8ExpandKeyAtom.relocs → r.offset = off →
      singleRelocRealizesWord armv8ExpandKeyAtom.id pl pc off w0 wElf r =
        singleRelocRealizesWord armv8ExpandKeyAtom.id (erasePanicVeneerPl pl) pc off w0 wElf r := by
    intro pc off w0 wElf r hr hoff; have h := hrelOk r hr
    cases ht : r.target with
    | atom _ _ =>
      simp only [ht] at h; unfold singleRelocRealizesWord erasePanicVeneerPl
      cases hk : r.kind <;> try exact absurd hk h.1
      all_goals try exact absurd hk h.2
      all_goals simp [ht, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    | sym _ _ =>
      simp only [ht] at h; obtain ⟨hro, hrk, hrs, hrw, hra⟩ := h; subst hoff hrs hrw
      unfold singleRelocRealizesWord erasePanicVeneerPl
      simp [ht, hrk, hro, hra, LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
  have hpairTarget : ∀ (r : RelocSite), r ∈ armv8ExpandKeyAtom.relocs → r.kind ≠ .call26 →
      pl.targetBase r.target = (erasePanicVeneerPl pl).targetBase r.target ∧
      pl.resolveTarget r.target r.addend = (erasePanicVeneerPl pl).resolveTarget r.target r.addend := by
    intro r hr hnk; have h := hrelOk r hr
    cases ht : r.target with
    | atom _ _ => simp [erasePanicVeneerPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    | sym _ _ => simp only [ht] at h; exact absurd h.2.1 hnk
  have hwords : ∀ (base : BitVec 64) (n off : Nat) (a s : List (BitVec 8)),
      codeAtomRealizesWords armv8ExpandKeyAtom pl base n off a s =
        codeAtomRealizesWords armv8ExpandKeyAtom (erasePanicVeneerPl pl) base n off a s := by
    intro base n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => intros; rfl
      | 1 =>
        intro off a s; unfold codeAtomRealizesWords
        cases hr : AtomSep.ObjLink.relocSiteAt armv8ExpandKeyAtom.relocs off with
        | none => rfl
        | some r => exact hsingle _ off _ _ r (List.mem_of_find?_eq_some hr) (by simpa using List.find?_some hr)
      | n' + 2 =>
        intro off a s; unfold codeAtomRealizesWords
        cases ha : AtomSep.ObjLink.relaxableAdrpAddAt armv8ExpandKeyAtom off with
        | some pair =>
          rcases pair with ⟨_, r1⟩; have ⟨h1, hk, _⟩ := relaxableAdrpAddAt_some ha
          dsimp only; rw [(hpairTarget r1 (List.mem_of_find?_eq_some h1) (by rw [hk]; decide)).2, ih n' (by omega)]
        | none =>
          cases hg : AtomSep.ObjLink.relaxableGotPairAt armv8ExpandKeyAtom off with
          | some pair =>
            rcases pair with ⟨_, r1⟩; have ⟨h1, hk, _⟩ := relaxableGotPairAt_some hg
            dsimp only
            rw [(hpairTarget r1 (List.mem_of_find?_eq_some h1) (by rw [hk]; decide)).1,
              show (erasePanicVeneerPl pl).gotSlot r1.target = pl.gotSlot r1.target from rfl, ih n' (by omega)]
          | none =>
            cases ht : AtomSep.ObjLink.relaxableTlsIePairAt armv8ExpandKeyAtom off with
            | some pair =>
              rcases pair with ⟨_, r1⟩; have ⟨h1, hk, _⟩ := relaxableTlsIePairAt_some ht
              dsimp only
              rw [(hpairTarget r1 (List.mem_of_find?_eq_some h1) (by rw [hk]; decide)).1,
                show (erasePanicVeneerPl pl).gotSlot r1.target = pl.gotSlot r1.target from rfl, ih n' (by omega)]
            | none =>
              dsimp only
              cases hr : AtomSep.ObjLink.relocSiteAt armv8ExpandKeyAtom.relocs off with
              | none => dsimp only; rw [ih (n' + 1) (by omega)]
              | some r =>
                dsimp only
                rw [hsingle _ off _ _ r (List.mem_of_find?_eq_some hr) (by simpa using List.find?_some hr),
                  ih (n' + 1) (by omega)]
  refine CodeAtomLoadedG.eq_of_realizes (Prop_ := SepProp) (arch := AtomSep.ObjLink.arm64RelocArch) rfl fun slice => ?_
  unfold codeAtomRealizesSlice; simp only [erasePanicVeneerPl, hwords]; rfl

private def expandEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s == 0 then pl.atomAddr aesRconAtom.id
    else if s == 1 then pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_13AtomId
    else 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := aesArmv8ExpandKey_ccTable

private def expandPlan : Mem2RegPlan :=
  { kept := [{ slot := 0, off := 0, len := 240 }] }

private theorem expandPlan_ok : checkMem2Reg aesArmv8ExpandKey_l2 expandPlan = true := by
  have halloc : aesArmv8ExpandKey_l2.allocas = [{ size := 240, align := 16 }] :=
    (ProofLib.V4.L2.raiseFn_meta .erased _ _).2.2
  simp [checkMem2Reg, ProofLib.Core.V5.checkPlanValid, ProofLib.Core.V5.checkPlanLayout,
    ProofLib.Core.V5.checkEntryAbs, expandPlan, halloc]
  decide +kernel

private def expandPfn : ProofLib.Core.V5.PromotedFn :=
  promoteFn aesArmv8ExpandKey_l2 expandPlan

/-! ## 5. Pure Tier-1 `BufReaches` Verification (`Prologue`, `Loop`, `Epilogue`) -/

private theorem bufRead_words60 (ab0 addr : BitVec 64) (ws : Vector (BitVec 32) 60)
    (i : Nat) (hi : i < 60) (haddr : addr = ab0 + BitVec.ofNat 64 (4 * i)) :
    (BufCell.init ab0 .full (words60Bytes ws)).read addr .w32 = some (.int .w32 ws[i]) := by
  rw [haddr, BufCell.read_init_w32 _ _ _ _ (by rw [words60Bytes_length]; decide)
    (by rw [words60Bytes_length]; omega), word32OfBytesLE_words60Bytes ws i hi]

private theorem bufWrite_words60 (ab0 addr : BitVec 64) (ws : Vector (BitVec 32) 60)
    (i : Nat) (hi : i < 60) (v : BitVec 32) (haddr : addr = ab0 + BitVec.ofNat 64 (4 * i)) :
    (BufCell.init ab0 .full (words60Bytes ws)).write addr .w32 (.int .w32 v) =
      some [.init ab0 .full (words60Bytes (ws.setIfInBounds i v))] := by
  rw [haddr, BufCell.write_init_at _ _ _ _ _ (by rw [words60Bytes_length]; decide)
    (by rw [words60Bytes_length]; change 4 * i + 4 ≤ 240; omega)]
  change some [BufCell.init ab0 .full (updateBytes (words60Bytes ws) (4 * i) (Arm64.leBytes32 v))] = _
  rw [updateBytes_words60Bytes ws i hi v]

private theorem bufRead_rcon (rconAddr addr : BitVec 64) (idx : Nat) (hidx : idx < 10)
    (haddr : addr = rconAddr + BitVec.ofNat 64 (4 * idx)) :
    (BufCell.init rconAddr .discarded aesRconAtom.bytes).read addr .w32 =
      some (.int .w32 (aesRconWords.getD idx 0#32)) := by
  rw [haddr, BufCell.read_init_w32 _ _ _ _ (by decide +kernel)
    (by change 4 * idx + 4 ≤ 40; omega), word32OfBytesLE_rcon idx hidx]

private theorem bufRead_rk15 (base addr : BitVec 64) (rks : Vector (BitVec 128) 15)
    (i : Nat) (hi : i < 15) (haddr : addr = base + BitVec.ofNat 64 (16 * i)) :
    (BufCell.init base .full (roundKeys15Bytes rks)).read addr .w128 = some (.v128 rks[i]) := by
  rw [haddr, BufCell.read_init_w128 _ _ _ _ (by rw [Armv8ExpandBase.roundKeys15Bytes_length]; decide)
    (by rw [Armv8ExpandBase.roundKeys15Bytes_length]; omega),
    word128OfBytesLE_roundKeys15Bytes rks i hi]

private theorem bufWrite_rk15 (base addr : BitVec 64) (rks : Vector (BitVec 128) 15)
    (i : Nat) (hi : i < 15) (v : BitVec 128) (haddr : addr = base + BitVec.ofNat 64 (16 * i)) :
    (BufCell.init base .full (roundKeys15Bytes rks)).write addr .w128 (.v128 v) =
      some [.init base .full (roundKeys15Bytes (rks.setIfInBounds i v))] := by
  rw [haddr, BufCell.write_init_at _ _ _ _ _ (by rw [Armv8ExpandBase.roundKeys15Bytes_length]; decide)
    (by rw [Armv8ExpandBase.roundKeys15Bytes_length]; change 16 * i + 16 ≤ 240; omega)]
  change some [BufCell.init base .full (updateBytes (roundKeys15Bytes rks) (16 * i) (Arm64.leBytes128 v))] = _
  rw [updateBytes_roundKeys15Bytes rks i hi v]

private theorem bufWrite_uninit16 (base addr : BitVec 64) (v : BitVec 128) (haddr : addr = base) :
    (BufCell.uninit base 16).write addr .w128 (.v128 v) =
      some [.init base .full (Arm64.leBytes128 v)] :=
  ProofLib.Core.V5.bufCell_write_uninit_zero_eq_of haddr rfl

private theorem ab_off_k (ab0 : BitVec 64) (k : Fin 52) :
    ab0 + (BitVec.ofNat 64 k.val <<< 2) = ab0 + BitVec.ofNat 64 (4 * k.val) := by
  congr 1; have hk := k.isLt; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega

private theorem ab_off_k_add (ab0 : BitVec 64) (k : Fin 52) (d : Nat) (_hd : d ≤ 8) :
    (ab0 + (BitVec.ofNat 64 k.val <<< 2)) + BitVec.ofNat 64 (4 * d) = ab0 + BitVec.ofNat 64 (4 * (k.val + d)) := by
  rw [ab_off_k ab0 k, BitVec.add_assoc]; congr 1
  have hk := k.isLt; apply BitVec.eq_of_toNat_eq; simp; omega

private def loopMem (pl : LinkPlacement) (ab0 outPtr : BitVec 64)
    (ws : Vector (BitVec 32) 60) (outRk : Vector (BitVec 128) 15) : BufMem :=
  [.init ab0 .full (words60Bytes ws),
   .init (pl.atomAddr aesRconAtom.id) .discarded aesRconAtom.bytes,
   .init outPtr .full (roundKeys15Bytes outRk)]

private def expandStop (pl : LinkPlacement) (ab0 outPtr : BitVec 64)
    (finalWs : Vector (BitVec 32) 60) : ProofLib.Core.V5.StepOutcome → BufMem → Prop :=
  fun out m' =>
    (∃ nrs, out = .ret [.int .w64 outPtr] nrs) ∧ m' = loopMem pl ab0 outPtr finalWs (armv8PackRoundKeys finalWs)

private def uninit16x15 (b : BitVec 64) : BufMem :=
  [.uninit b 16, .uninit (b + 16#64) 16, .uninit (b + 32#64) 16, .uninit (b + 48#64) 16,
   .uninit (b + 64#64) 16, .uninit (b + 80#64) 16, .uninit (b + 96#64) 16, .uninit (b + 112#64) 16,
   .uninit (b + 128#64) 16, .uninit (b + 144#64) 16, .uninit (b + 160#64) 16, .uninit (b + 176#64) 16,
   .uninit (b + 192#64) 16, .uninit (b + 208#64) 16, .uninit (b + 224#64) 16]

private def initKey16x15 (b : BitVec 64) (kb : List (BitVec 8)) : BufMem :=
  [.init b .full (Arm64.leBytes128 (bytesToU128LE (kb.take 16))),
   .init (b + 16#64) .full (Arm64.leBytes128 (bytesToU128LE (kb.drop 16))),
   .init (b + 32#64) .full (Arm64.leBytes128 0#128), .init (b + 48#64) .full (Arm64.leBytes128 0#128),
   .init (b + 64#64) .full (Arm64.leBytes128 0#128), .init (b + 80#64) .full (Arm64.leBytes128 0#128),
   .init (b + 96#64) .full (Arm64.leBytes128 0#128), .init (b + 112#64) .full (Arm64.leBytes128 0#128),
   .init (b + 128#64) .full (Arm64.leBytes128 0#128), .init (b + 144#64) .full (Arm64.leBytes128 0#128),
   .init (b + 160#64) .full (Arm64.leBytes128 0#128), .init (b + 176#64) .full (Arm64.leBytes128 0#128),
   .init (b + 192#64) .full (Arm64.leBytes128 0#128), .init (b + 208#64) .full (Arm64.leBytes128 0#128),
   .init (b + 224#64) .full (Arm64.leBytes128 0#128)]

local macro "pro_zero_pair" i:num j:num : tactic =>
  `(tactic| (buf_pure 1; buf_store $i; (· exact bufWrite_uninit16 _ _ _ (by simp));
             buf_pure 2; buf_store $j; (· exact bufWrite_uninit16 _ _ _ rfl)))

private theorem expandKey_prologue_buf (pl : LinkPlacement) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (hkey : keyBytes.length = 32) :
    BufReaches expandPfn (expandEnvCtx pl).symAddr ab 0#64
      (fun out m' =>
        out = .jump 3 [.int .w64 outPtr, .int .w64 keyPtr, .int .w64 0#64, .int .w64 (ab 0),
          .int .w64 (pl.atomAddr aesRconAtom.id), .v128 0#128] [] ∧
        m' = initKey16x15 (ab 0) keyBytes ++ [.init keyPtr dqKey keyBytes])
      0 [.int .w64 outPtr, .int .w64 keyPtr] []
      (uninit16x15 (ab 0) ++ [.init keyPtr dqKey keyBytes]) arm64BufRawSem := by
  have hread0 : (BufCell.init keyPtr dqKey keyBytes).read keyPtr .w128 =
      some (.v128 (bytesToU128LE (keyBytes.take 16))) := by
    simpa [word128OfBytesLE_key_0 hkey] using BufCell.read_init_w128 keyPtr dqKey keyBytes 0 (by omega) (by omega)
  have hread16 : (BufCell.init keyPtr dqKey keyBytes).read (keyPtr + 16#64) .w128 =
      some (.v128 (bytesToU128LE (keyBytes.drop 16))) := by
    simpa [word128OfBytesLE_key_16 hkey] using BufCell.read_init_w128 keyPtr dqKey keyBytes 16 (by omega) (by omega)
  dsimp only [expandPfn, uninit16x15, initKey16x15, List.cons_append, List.nil_append]
  buf_enter
  buf_pure 1; buf_load 15; · exact hread0
  buf_pure 2; buf_load 15; · exact hread16
  buf_pure 4; buf_store 0; · exact bufWrite_uninit16 _ _ _ (by simp)
  buf_pure 2; buf_store 1; · exact bufWrite_uninit16 _ _ _ (by simp)
  pro_zero_pair 3 4; pro_zero_pair 5 6; pro_zero_pair 7 8
  pro_zero_pair 9 10; pro_zero_pair 11 12; pro_zero_pair 13 14
  buf_pure 1; buf_store 2; · exact bufWrite_uninit16 _ _ _ (by simp)
  buf_br; apply ProofLib.Core.V5.BufReaches.done; exact ⟨by simp [expandEnvCtx], rfl⟩

private theorem setIfInBounds_15_eq (old rks : Vector (BitVec 128) 15) :
    (((((((((((((((old.setIfInBounds 14 rks[14]).setIfInBounds 12 rks[12]).setIfInBounds 13 rks[13]).setIfInBounds
      8 rks[8]).setIfInBounds 9 rks[9]).setIfInBounds 10 rks[10]).setIfInBounds 11 rks[11]).setIfInBounds
      4 rks[4]).setIfInBounds 5 rks[5]).setIfInBounds 6 rks[6]).setIfInBounds 7 rks[7]).setIfInBounds
      0 rks[0]).setIfInBounds 1 rks[1]).setIfInBounds 2 rks[2]).setIfInBounds 3 rks[3]) = rks := by
  apply Vector.ext; intro i hi
  have hi15 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
              i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases hi15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

local macro "ep_pair" rks:ident a:num b:num : tactic =>
  `(tactic| (buf_pure 1; buf_load 0; (· exact bufRead_rk15 _ _ $rks $a (by omega) (by simp));
             buf_pure 2; buf_load 0; (· exact bufRead_rk15 _ _ $rks $b (by omega) rfl);
             buf_pure 2; buf_store 2; (· exact bufWrite_rk15 _ _ _ $a (by omega) _ rfl);
             buf_pure 2; buf_store 2; (· exact bufWrite_rk15 _ _ _ $b (by omega) _ rfl)))

private theorem expandKey_epilogue_buf (pl : LinkPlacement) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (outPtr : BitVec 64) (finalWs : Vector (BitVec 32) 60) (oldOut : Vector (BitVec 128) 15) :
    BufReaches expandPfn (expandEnvCtx pl).symAddr ab 0#64 (expandStop pl (ab 0) outPtr finalWs)
      7 [.int .w64 outPtr] [] (loopMem pl (ab 0) outPtr finalWs oldOut) arm64BufRawSem := by
  let rks := armv8PackRoundKeys finalWs
  dsimp only [expandPfn, expandStop, loopMem]; rw [words60_toList_chunks finalWs]
  buf_enter
  buf_pure 1; buf_load 0; · exact bufRead_rk15 _ _ rks 12 (by omega) (by simp)
  buf_pure 2; buf_load 0; · exact bufRead_rk15 _ _ rks 13 (by omega) rfl
  buf_pure 1; buf_load 0; · exact bufRead_rk15 _ _ rks 14 (by omega) (by simp)
  buf_pure 2; buf_store 2; · exact bufWrite_rk15 _ _ _ 14 (by omega) _ rfl
  buf_pure 2; buf_store 2; · exact bufWrite_rk15 _ _ _ 12 (by omega) _ rfl
  buf_pure 2; buf_store 2; · exact bufWrite_rk15 _ _ _ 13 (by omega) _ rfl
  ep_pair rks 8 9; ep_pair rks 10 11; ep_pair rks 4 5; ep_pair rks 6 7
  buf_pure 1; buf_load 0; · exact bufRead_rk15 _ _ rks 0 (by omega) (by simp)
  buf_pure 2; buf_load 0; · exact bufRead_rk15 _ _ rks 1 (by omega) (by simp)
  buf_store 2; · exact bufWrite_rk15 _ _ _ 0 (by omega) _ (by simp)
  buf_pure 2; buf_store 2; · exact bufWrite_rk15 _ _ _ 1 (by omega) _ rfl
  ep_pair rks 2 3
  buf_ret; refine ⟨⟨[], rfl⟩, ?_⟩
  dsimp only [loopMem]; rw [setIfInBounds_15_eq oldOut rks, words60_toList_chunks finalWs]

private theorem expandKey_block2_buf (pl : LinkPlacement) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (outPtr keyPtr : BitVec 64) (oldOut : Vector (BitVec 128) 15)
    (rem : Nat) (hle : rem + 1 ≤ 52) (ws : Vector (BitVec 32) 60) (temp : BitVec 32)
    (hstep : ws.setIfInBounds (52 - (rem + 1) + 8) (ws[52 - (rem + 1)] ^^^ temp) =
      armv8ExpandStep ws ⟨52 - (rem + 1), by omega⟩)
    (hNext : rem > 0 →
      BufReaches expandPfn (expandEnvCtx pl).symAddr ab 0#64
        (expandStop pl (ab 0) outPtr (expandRemWords ws (rem + 1) hle))
        3 [.int .w64 outPtr, .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 (52 - rem)),
           .int .w64 (ab 0), .int .w64 (pl.atomAddr aesRconAtom.id), .v128 0#128]
        [] (loopMem pl (ab 0) outPtr (armv8ExpandStep ws ⟨52 - (rem + 1), by omega⟩) oldOut) arm64BufRawSem) :
    let k : Fin 52 := ⟨52 - (rem + 1), by omega⟩
    BufReaches expandPfn (expandEnvCtx pl).symAddr ab 0#64
      (expandStop pl (ab 0) outPtr (expandRemWords ws (rem + 1) hle))
      2 [.int .w64 outPtr, .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 k.val),
         .int .w64 (ab 0), .int .w64 (pl.atomAddr aesRconAtom.id), .v128 0#128,
         .int .w64 (ab 0 + (BitVec.ofNat 64 k.val <<< 2)), .int .w64 (temp.zeroExtend 64)]
      [] (loopMem pl (ab 0) outPtr ws oldOut) arm64BufRawSem := by
  intro k; dsimp only [expandPfn, loopMem]
  buf_enter; buf_pure 3
  buf_load 0; · exact bufRead_words60 _ _ ws k.val (by omega) (ab_off_k (ab 0) k)
  buf_pure 12
  buf_store 0; · exact bufWrite_words60 _ _ ws (k.val + 8) (by omega) _ (ab_off_k_add (ab 0) k 8 (by omega))
  rw [show ws.setIfInBounds (k.val + 8) (ws[k.val] ^^^ temp) = armv8ExpandStep ws k from hstep]
  buf_branch
  · rename_i hdone
    have hr0 : rem = 0 := by
      have h1 : (BitVec.ofNat 64 k.val + 1#64).toNat = 52 := by simpa using congrArg BitVec.toNat (eq_of_beq hdone)
      have hk := k.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; dsimp [k] at h1; omega
    subst hr0; exact expandKey_epilogue_buf pl ab outPtr (armv8ExpandStep ws k) oldOut
  · rename_i hdone
    have hrpos : rem > 0 := Classical.byContradiction fun hle0 => by
      have hr0 : rem = 0 := by omega
      subst hr0; apply hdone; dsimp [k]; decide +kernel
    have hinc : BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (52 - rem) := by
      apply BitVec.eq_of_toNat_eq; dsimp [k]; simp; omega
    rw [hinc]; exact hNext hrpos

private theorem expandKey_loop_buf (pl : LinkPlacement) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (outPtr keyPtr : BitVec 64) (oldOut : Vector (BitVec 128) 15) :
    ∀ (rem : Nat) (hle : rem ≤ 52) (_hpos : 0 < rem) (ws : Vector (BitVec 32) 60),
      BufReaches expandPfn (expandEnvCtx pl).symAddr ab 0#64
        (expandStop pl (ab 0) outPtr (expandRemWords ws rem hle))
        3 [.int .w64 outPtr, .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 (52 - rem)),
           .int .w64 (ab 0), .int .w64 (pl.atomAddr aesRconAtom.id), .v128 0#128]
        [] (loopMem pl (ab 0) outPtr ws oldOut) arm64BufRawSem := by
  intro rem; induction rem with
  | zero => intro _ hpos; omega
  | succ rem ih =>
    intro hle _ ws
    let k : Fin 52 := ⟨52 - (rem + 1), by omega⟩
    dsimp only [expandPfn, loopMem]
    buf_enter; buf_pure 9
    buf_load 0; · exact bufRead_words60 _ _ ws (k.val + 7) (by omega) (ab_off_k_add (ab 0) k 7 (by omega))
    buf_pure 3; buf_branch
    · rename_i hb4
      have hmod4 : (k.val + 8) % 8 = 4 := by
        have := congrArg BitVec.toNat (eq_of_beq hb4); rwa [k_and7_eq k] at this
      buf_enter; buf_isa_raw; buf_isa_raw; buf_isa_raw; buf_br; rw [trunc32_aese_dup_eq]
      refine expandKey_block2_buf pl ab outPtr keyPtr oldOut rem hle ws (armv8SubWord ws[k.val + 7])
        (by dsimp only [k] at hmod4 ⊢; dsimp only [armv8ExpandStep]; simp only [hmod4, ↓reduceIte])
        (fun hrpos => ih (by omega) hrpos (armv8ExpandStep ws k))
    · rename_i hb4
      have hne4 : (k.val + 8) % 8 ≠ 4 := fun h =>
        hb4 (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [k_and7_eq k, h]; rfl)))
      buf_enter; buf_pure 2; buf_branch
      · rename_i hnz
        have hne0 : (k.val + 8) % 8 ≠ 0 := fun h => by
          have h0 : ((BitVec.ofNat 64 k.val + 8#64) &&& 7#64) = 0#64 :=
            BitVec.eq_of_toNat_eq (by rw [k_and7_eq k, h]; rfl)
          dsimp only [k] at h0; exact (bne_iff_ne.mp hnz) h0
        exact expandKey_block2_buf pl ab outPtr keyPtr oldOut rem hle ws ws[k.val + 7]
          (by dsimp only [k] at hne4 hne0 ⊢; dsimp only [armv8ExpandStep]; simp only [hne4, hne0, ↓reduceIte])
          (fun hrpos => ih (by omega) hrpos (armv8ExpandStep ws k))
      · rename_i hnz
        have hmod0 : (k.val + 8) % 8 = 0 := by
          have h0 : ((BitVec.ofNat 64 k.val + 8#64) &&& 7#64) = 0#64 := by dsimp only [k]; simpa using hnz
          have := congrArg BitVec.toNat h0; rwa [k_and7_eq k] at this
        buf_enter; buf_pure 4; buf_branch
        · rename_i hdiv0
          exfalso; have := congrArg BitVec.toNat (eq_of_beq hdiv0); have hk := k.isLt
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        · buf_enter; buf_isa_raw; buf_pure 5
          buf_load 1; ·
            have hk := k.isLt
            exact bufRead_rcon _ _ ((k.val + 8) / 8 - 1) (by omega) (k_rcon_ea_eq (pl.atomAddr aesRconAtom.id) k)
          buf_pure 1; buf_isa_raw; buf_isa_raw; buf_pure 6; buf_br; rw [trunc32_aese_dup_eq]
          refine expandKey_block2_buf pl ab outPtr keyPtr oldOut rem hle ws
            (aesRconWords.getD ((k.val + 8) / 8 - 1) 0#32 ^^^ (armv8SubWord ws[k.val + 7]).rotateRight 8)
            (by dsimp only [k] at hmod0 ⊢; dsimp only [armv8ExpandStep]; simp only [hmod0, show (0 : Nat) ≠ 4 by decide, ↓reduceIte])
            (fun hrpos => ih (by omega) hrpos (armv8ExpandStep ws k))

/-! ## 6. Closed Machine-Code Theorems (`armv8_expand_key15_atom_ok`) -/

private theorem ptsToUninit_240_eq_uninit16x15 (b : BitVec 64) :
    ptsToUninit b 240 = interpBufMem arm64V4Arch.logic (uninit16x15 b) := by
  have hstep (p : BitVec 64) (m n : Nat) (hm : m = 16 + n) (hn : 16 + n ≤ 2 ^ 64) :
      ptsToUninit p m = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) n) := hm ▸ ptsToUninit_add hn
  simp only [uninit16x15, interpBufMem_arm64_uninit, interpBufMem_arm64_nil, sepConj_emp]
  rw [hstep _ 240 224 rfl (by decide), hstep _ 224 208 rfl (by decide), hstep _ 208 192 rfl (by decide),
      hstep _ 192 176 rfl (by decide), hstep _ 176 160 rfl (by decide), hstep _ 160 144 rfl (by decide),
      hstep _ 144 128 rfl (by decide), hstep _ 128 112 rfl (by decide), hstep _ 112 96 rfl (by decide),
      hstep _ 96 80 rfl (by decide), hstep _ 80 64 rfl (by decide), hstep _ 64 48 rfl (by decide),
      hstep _ 48 32 rfl (by decide), hstep _ 32 16 rfl (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem initKey16x15_eq_words60 (b : BitVec 64) (kb : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic (initKey16x15 b kb) = ptsTo b .full (words60Bytes (armv8InitWords kb)) := by
  have h := expandWords60At_eq_roundKeys15At b (armv8InitWords kb)
  dsimp only [expandWords60At, roundKeys15At, ptsToU128] at h
  have htake (off : Nat) (h : off + 4 ≤ 16) : bytesToU32LE (kb.take 16) off = bytesToU32LE kb off := by
    simp [bytesToU32LE, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : off < 16), List.getElem?_take_of_lt (by omega : off + 1 < 16),
      List.getElem?_take_of_lt (by omega : off + 2 < 16), List.getElem?_take_of_lt (by omega : off + 3 < 16)]
  have hdrop (off : Nat) : bytesToU32LE (kb.drop 16) off = bytesToU32LE kb (16 + off) := by
    simp [bytesToU32LE, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  have hrk0 : (armv8PackRoundKeys (armv8InitWords kb))[0] = bytesToU128LE (kb.take 16) := by
    simp [armv8PackRoundKeys, armv8InitWords, bytesToU128LE,
      htake 0 (by omega), htake 4 (by omega), htake 8 (by omega), htake 12 (by omega)]
  have hrk1 : (armv8PackRoundKeys (armv8InitWords kb))[1] = bytesToU128LE (kb.drop 16) := by
    simp [armv8PackRoundKeys, armv8InitWords, bytesToU128LE, hdrop]
  have hrkZ (r : Nat) (hr1 : 2 ≤ r) (hr2 : r < 15) : (armv8PackRoundKeys (armv8InitWords kb))[r] = 0#128 := by
    simp [armv8PackRoundKeys, armv8InitWords, show ¬ (4 * r < 8) by omega,
      show ¬ (4 * r + 1 < 8) by omega, show ¬ (4 * r + 2 < 8) by omega,
      show ¬ (4 * r + 3 < 8) by omega, show u128OfU32sLE 0#32 0#32 0#32 0#32 = 0#128 by decide +kernel]
  rw [h]; simp only [hrk0, hrk1]
  repeat rw [hrkZ _ (by decide +kernel) (by decide +kernel)]
  simp only [initKey16x15, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]

private theorem interpBufMem_arm64_append (m1 m2 : BufMem) :
    interpBufMem arm64V4Arch.logic (m1 ++ m2) =
      (interpBufMem arm64V4Arch.logic m1 ∗ interpBufMem arm64V4Arch.logic m2) := by
  induction m1 with
  | nil => simp [interpBufMem_arm64_nil]
  | cons c rest ih =>
    cases c <;> simp only [List.cons_append, interpBufMem_arm64_init, interpBufMem_arm64_uninit, ih, AtomSep.sepConj_assoc]

private theorem planKeptRes_expandPlan (ab : ProofLib.V4.AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic aesArmv8ExpandKey_l2.allocas expandPlan ab =
      ptsToUninit (ab 0) 240 := by
  have halloc : aesArmv8ExpandKey_l2.allocas = [{ size := 240, align := 16 }] :=
    (ProofLib.V4.L2.raiseFn_meta .erased _ _).2.2
  have hpart : ProofLib.Core.V5.allSlotPartitions [{ size := 240, align := 16 }] expandPlan =
      [(0, [.kept 0 0 240])] := rfl
  rw [halloc]; simp [planKeptRes, hpart, ProofLib.Core.V5.slotKeptRes, arm64V4Arch]

/-- `armv8ExpandKeyAtom` satisfies `armv8ExpandKey15Spec` (`0-sorry`). -/
theorem armv8_expand_key15_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (oldOut : Vector (BitVec 128) 15) :
    AbiCallOk onExit (pl.atomAddr armv8ExpandKeyAtom.id) (Armv8ExpandKeyCtx pl ∗ AtomSep.cpuAes)
      (armv8ExpandKey15Spec outPtr keyPtr dqKey keyBytes oldOut) := by
  let pl' := erasePanicVeneerPl pl
  have hLower : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr armv8ExpandKeyAtom.id)
      (Armv8ExpandKeyCtx pl ∗ AtomSep.cpuAes) (expandEnvCtx pl) aesArmv8ExpandKey_cc 256 .sysv aesArmv8ExpandKey_l2 := by
    have hCode : (Armv8ExpandKeyCtx pl ∗ AtomSep.cpuAes) ⊢ CodeAtomLoaded armv8ExpandKeyAtom pl' := by
      rw [Armv8ExpandKeyCtx, ← codeAtomLoaded_erasePanicVeneerPl pl]
      exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
    have hVen : (Armv8ExpandKeyCtx pl ∗ AtomSep.cpuAes) ⊢ AtomVeneersLoaded armv8ExpandKeyAtom pl' :=
      Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_elim_right _ _)
          (atomVeneersLoaded_of_noVeneers fun _ => by simp [pl', erasePanicVeneerPl]))
    have hCpu : (Armv8ExpandKeyCtx pl ∗ AtomSep.cpuAes) ⊢
        AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports aesArmv8ExpandKey_hints.reqCpu c = true) :=
      Entails.trans (sepConj_elim_right _ _) (by
        rw [AtomSep.cpuAes_eq]
        exact AtomSep.cpuProp_mono fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8ExpandKey_hints,
            CpuProfile.pmullEnabled, CpuProfile.sha512Enabled, CpuProfile.lrcpc2Enabled, hc])
    exact aesArmv8ExpandKey_lowerSound onExit pl' (Armv8ExpandKeyCtx pl ∗ AtomSep.cpuAes) (expandEnvCtx pl) hCode hVen hCpu
      (fun _ _ _ _ _ _ _ h => False.elim h)
      (fun desc hmem => by
        simp only [aesArmv8ExpandKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp [expandEnvCtx, pl', erasePanicVeneerPl, aesRconAtom, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase]; rfl
        · simp [expandEnvCtx, pl', erasePanicVeneerPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [.int .w64 outPtr, .int .w64 keyPtr] ∧ keyBytes.length = 32⌝ ∗
        (RODataAtomLoaded aesRconAtom pl ∗ roundKeys15At outPtr .full oldOut ∗ ptsTo keyPtr dqKey keyBytes)
      post := fun _ rets =>
        ⌜rets = [.int .w64 outPtr]⌝ ∗
        (roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes) }
  have hOk := abiCallOk_of_funcIR_promoted_noTpidr expandPlan_ok hLower v4Spec fun args ab _hBounds => by
    dsimp only [v4Spec]
    rw [planKeptRes_expandPlan ab, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hargs, hkey⟩ => ?_
    subst hargs
    have hRo : RODataAtomLoaded aesRconAtom pl ⊢
        ptsTo (pl.atomAddr aesRconAtom.id) .discarded aesRconAtom.bytes :=
      roDataAtomLoaded_noRelocs rfl rfl
    have hPre0 :
        ((RODataAtomLoaded aesRconAtom pl ∗ roundKeys15At outPtr .full oldOut ∗ ptsTo keyPtr dqKey keyBytes) ∗
          ptsToUninit (ab 0) 240) ⊢
        (interpBufMem arm64V4Arch.logic (uninit16x15 (ab 0) ++ [.init keyPtr dqKey keyBytes]) ∗
          (ptsTo (pl.atomAddr aesRconAtom.id) .discarded aesRconAtom.bytes ∗
           roundKeys15At outPtr .full oldOut)) := by
      rw [ptsToUninit_240_eq_uninit16x15 (ab 0), interpBufMem_arm64_append]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hRo)) ?_
      sep_perm
    refine Entails.trans hPre0 ?_
    refine arm64WpPromotedBlock_of_bufReaches expandPlan_ok
      (expandKey_prologue_buf pl ab outPtr keyPtr dqKey keyBytes hkey)
      (fun nb nvs nrs m' hStop => ?_)
      (fun _ _ _ hStop => by cases hStop.1)
    rcases hStop with ⟨hOut, rfl⟩
    injection hOut with hnb hnvs hnrs; subst hnb hnvs hnrs
    have hPre1 :
        (interpBufMem arm64V4Arch.logic (initKey16x15 (ab 0) keyBytes ++ [.init keyPtr dqKey keyBytes]) ∗
          (ptsTo (pl.atomAddr aesRconAtom.id) .discarded aesRconAtom.bytes ∗ roundKeys15At outPtr .full oldOut)) ⊢
        (interpBufMem arm64V4Arch.logic (loopMem pl (ab 0) outPtr (armv8InitWords keyBytes) oldOut) ∗
          ptsTo keyPtr dqKey keyBytes) := by
      rw [interpBufMem_arm64_append, initKey16x15_eq_words60 (ab 0) keyBytes, roundKeys15At_eq_ptsTo]
      simp only [loopMem, interpBufMem_arm64_init, interpBufMem_arm64_nil]
      sep_perm
    refine Entails.trans hPre1 ?_
    have hLoop := expandKey_loop_buf pl ab outPtr keyPtr oldOut 52 (Nat.le_refl 52) (by decide)
      (armv8InitWords keyBytes)
    rw [expandRemWords_52_eq keyBytes] at hLoop
    refine arm64WpPromotedBlock_of_bufReaches expandPlan_ok hLoop
      (fun _ _ _ _ hStop => by rcases hStop.1 with ⟨_, h⟩; cases h)
      (fun vals nrs m' hStop => ?_)
    rcases hStop with ⟨⟨_, hRet⟩, rfl⟩; cases hRet
    rw [planKeptRes_expandPlan ab]
    simp only [loopMem, interpBufMem_arm64_init, interpBufMem_arm64_nil]
    have hReclaim : ptsTo (ab 0) .full (words60Bytes (armv8ExpandKeyWords keyBytes)) ⊢
        |==> ptsToUninit (ab 0) 240 := by
      have h := ptsTo_uninit_of_full (ab 0) (words60Bytes (armv8ExpandKeyWords keyBytes))
      rwa [words60Bytes_length] at h
    have hPostRest :
        (ptsTo (pl.atomAddr aesRconAtom.id) .discarded aesRconAtom.bytes ∗
          (ptsTo outPtr .full (roundKeys15Bytes (armv8PackRoundKeys (armv8ExpandKeyWords keyBytes))) ∗ AtomSep.emp) ∗
          ptsTo keyPtr dqKey keyBytes) ⊢
        (⌜True⌝ ∗ (roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes)) := by
      refine pure_sepConj_intro_left trivial ?_
      rw [roundKeys15At_eq_ptsTo]; dsimp only [armv8ExpandKey]
      refine Entails.trans (sepConj_elim_right _ _) ?_; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0) .full (words60Bytes (armv8ExpandKeyWords keyBytes)) ∗
      (ptsTo (pl.atomAddr aesRconAtom.id) .discarded aesRconAtom.bytes ∗
        (ptsTo outPtr .full (roundKeys15Bytes (armv8PackRoundKeys (armv8ExpandKeyWords keyBytes))) ∗ AtomSep.emp) ∗
        ptsTo keyPtr dqKey keyBytes)) ?_
    exact Entails.trans (AtomSep.sepConj_mono hReclaim hPostRest) (AtomSep.bupd_frame_r _ _)
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ ?_ (hOk rb cap hsp hcap)
  · dsimp only [armv8ExpandKey15Spec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, Armv8ExpandKeyCtx,
      ProofLib.Arm64.V4.readCallConvArgs, aesArmv8ExpandKey_cc, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_right _ (Entails.of_eq (pers_dup (RODataAtomLoaded aesRconAtom pl)))))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ keyBytes.length = 32⌝ ∗
        (((CodeAtomLoaded armv8ExpandKeyAtom pl ∗ RODataAtomLoaded aesRconAtom pl) ∗ AtomSep.cpuAes) ∗
         AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
         (RODataAtomLoaded aesRconAtom pl ∗ roundKeys15At outPtr .full oldOut ∗ ptsTo keyPtr dqKey keyBytes)))) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hlen⟩ => ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left
      ⟨by rw [show List.map (ProofLib.Arm64.V4.Arm64Loc.readMachineRegs rb) [.x0, .x1] =
          [.int .w64 rb.x0, .int .w64 rb.x1] from rfl, hx0, hx1], hlen⟩ (Entails.refl _)
  · intro pc'
    dsimp only [armv8ExpandKey15Spec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec,
      ProofLib.Arm64.V4.readCallConvRets, aesArmv8ExpandKey_cc, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_elim_left fun hret => by
          have hx0 : rb'.x0 = outPtr := by injection hret with h1; injection h1
          exact pure_sepConj_intro_left hx0 (Entails.refl _)))))

/-- `armv8ExpandKeyAtom` satisfies `armv8ExpandKey15UninitSpec` (`0-sorry`). -/
theorem armv8_expand_key15_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr armv8ExpandKeyAtom.id) (Armv8ExpandKeyCtx pl ∗ AtomSep.cpuAes)
      (armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes) :=
  uninit240_materialize_abi fun oldOut =>
    armv8_expand_key15_atom_ok onExit pl outPtr keyPtr dqKey keyBytes oldOut

end LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand
