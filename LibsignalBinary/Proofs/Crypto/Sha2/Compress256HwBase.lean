/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwPure
meta import ProofLib
meta import GeneratedLean.CryptoAtoms

/-!
# Single-Block Kernel & `.rodata.cst16` Helpers for `aarch64_sha2::compress` (`Compress256HwBase`)

Extracts the 16 `.rodata.cst16` quad-round constant vectors (`Sha2Cst16Loaded`), proves the
AdvSIMD/Crypto pure evaluator fold lemmas, and verifies the 99-instruction single-block body
(`0x94..0x220`) of `_RNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compress` in 4 segments
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac MachineRegs SimdRegs Reaches regsOwn ptsTo ptsToU128 Entails
  ptsTo_append sepConj_mono evalCryptoSha256Su0Val evalCryptoSha256Su1Val
  zipSimdLanes_true_32 lane32_foldl_range checkRODataRelocs realizeRODataBytes
  roDataAtomLoaded_realizes_bytes
)
open AtomSep.Pure (
  lanes8 lane8_eq_extractLsb' leBytes128_eq_lanes8 lane32_eq_extractLsb' eq_of_lane32_eq
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (ShaState)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom
  sha2_cst16_off0Atom sha2_cst16_off10Atom sha2_cst16_off20Atom sha2_cst16_off30Atom
  sha2_cst16_off40Atom sha2_cst16_off50Atom sha2_cst16_off60Atom sha2_cst16_off70Atom
  sha2_cst16_off80Atom sha2_cst16_off90Atom sha2_cst16_offa0Atom sha2_cst16_offb0Atom
  sha2_cst16_offc0Atom sha2_cst16_offd0Atom sha2_cst16_offe0Atom sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv (
  length_u128ToBytesLE u128ToBytesLE_bytesToU128LE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs (
  revBytes32 simdRev32 simdAdd4S sha256Su0 sha256Su1 sha256QuadStep sha256SchedStep
  sha256KQuad armv8Sha256Block128 packSha256State128 shaStateBytes
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwPure (
  armv8Sha256Block128_pack_eq packSha256State128_bytes
)

/-! ## 1. `.rodata.cst16` Round-Constant Bundle & 128-Bit Memory Slices -/

/-- Persistent `.rodata.cst16` ownership of the 16 quad-round constant vectors `K32[0..64]`. -/
@[expose] def Sha2Cst16Loaded (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded sha2_cst16_off0Atom pl ∗ RODataAtomLoaded sha2_cst16_off10Atom pl ∗
  RODataAtomLoaded sha2_cst16_off20Atom pl ∗ RODataAtomLoaded sha2_cst16_off30Atom pl ∗
  RODataAtomLoaded sha2_cst16_off40Atom pl ∗ RODataAtomLoaded sha2_cst16_off50Atom pl ∗
  RODataAtomLoaded sha2_cst16_off60Atom pl ∗ RODataAtomLoaded sha2_cst16_off70Atom pl ∗
  RODataAtomLoaded sha2_cst16_off80Atom pl ∗ RODataAtomLoaded sha2_cst16_off90Atom pl ∗
  RODataAtomLoaded sha2_cst16_offa0Atom pl ∗ RODataAtomLoaded sha2_cst16_offb0Atom pl ∗
  RODataAtomLoaded sha2_cst16_offc0Atom pl ∗ RODataAtomLoaded sha2_cst16_offd0Atom pl ∗
  RODataAtomLoaded sha2_cst16_offe0Atom pl ∗ RODataAtomLoaded sha2_cst16_offf0Atom pl

/-- Realized `ptsToU128` bundle for the 16 `.rodata.cst16` round-constant vectors. -/
@[expose] def Sha2Cst16PtsTo (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr sha2_cst16_off0Atom.id) .discarded (sha256KQuad 0) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off10Atom.id) .discarded (sha256KQuad 1) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off20Atom.id) .discarded (sha256KQuad 2) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off30Atom.id) .discarded (sha256KQuad 3) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off40Atom.id) .discarded (sha256KQuad 4) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off50Atom.id) .discarded (sha256KQuad 5) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off60Atom.id) .discarded (sha256KQuad 6) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off70Atom.id) .discarded (sha256KQuad 7) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off80Atom.id) .discarded (sha256KQuad 8) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_off90Atom.id) .discarded (sha256KQuad 9) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_offa0Atom.id) .discarded (sha256KQuad 10) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_offb0Atom.id) .discarded (sha256KQuad 11) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_offc0Atom.id) .discarded (sha256KQuad 12) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_offd0Atom.id) .discarded (sha256KQuad 13) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_offe0Atom.id) .discarded (sha256KQuad 14) ∗
  ptsToU128 (pl.atomAddr sha2_cst16_offf0Atom.id) .discarded (sha256KQuad 15)

private theorem realizeRODataBytes_noRelocs16 (atom : ObjDataAtom) (pl : LinkPlacement)
    (hrel : atom.relocs = []) (hsz : atom.size = 16) (hlen : atom.bytes.length = 16) :
    realizeRODataBytes atom pl = atom.bytes := by
  unfold realizeRODataBytes AtomSep.roDataChunks
  rw [hrel, hsz]
  dsimp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero, AtomSep.concatByteChunks]
  rw [List.drop_zero]
  exact List.take_of_length_le (by omega)

private theorem roData_cst16_one (atom : ObjDataAtom) (pl : LinkPlacement) (q : Nat)
    (hrel : atom.relocs = [] := by rfl)
    (hsz : atom.size = 16 := by rfl)
    (hlen : atom.bytes.length = 16 := by rfl)
    (hok : checkRODataRelocs atom = true := by decide)
    (hbytes : atom.bytes = Arm64.leBytes128 (sha256KQuad q) := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsToU128 (pl.atomAddr atom.id) .discarded (sha256KQuad q) := by
  have h := roDataAtomLoaded_realizes_bytes atom pl hok
  rw [realizeRODataBytes_noRelocs16 atom pl hrel hsz hlen, hbytes] at h
  exact h

theorem sha2Cst16Loaded_ptsTo (pl : LinkPlacement) :
    Sha2Cst16Loaded pl ⊢ Sha2Cst16PtsTo pl := by
  unfold Sha2Cst16Loaded Sha2Cst16PtsTo
  exact sepConj_mono (roData_cst16_one sha2_cst16_off0Atom pl 0) (sepConj_mono
    (roData_cst16_one sha2_cst16_off10Atom pl 1) (sepConj_mono (roData_cst16_one sha2_cst16_off20Atom pl 2)
    (sepConj_mono (roData_cst16_one sha2_cst16_off30Atom pl 3) (sepConj_mono
    (roData_cst16_one sha2_cst16_off40Atom pl 4) (sepConj_mono (roData_cst16_one sha2_cst16_off50Atom pl 5)
    (sepConj_mono (roData_cst16_one sha2_cst16_off60Atom pl 6) (sepConj_mono
    (roData_cst16_one sha2_cst16_off70Atom pl 7) (sepConj_mono (roData_cst16_one sha2_cst16_off80Atom pl 8)
    (sepConj_mono (roData_cst16_one sha2_cst16_off90Atom pl 9) (sepConj_mono
    (roData_cst16_one sha2_cst16_offa0Atom pl 10) (sepConj_mono (roData_cst16_one sha2_cst16_offb0Atom pl 11)
    (sepConj_mono (roData_cst16_one sha2_cst16_offc0Atom pl 12) (sepConj_mono
    (roData_cst16_one sha2_cst16_offd0Atom pl 13) (sepConj_mono (roData_cst16_one sha2_cst16_offe0Atom pl 14)
      (roData_cst16_one sha2_cst16_offf0Atom pl 15)))))))))))))))

private theorem leBytes128_eq_u128ToBytesLE (v : BitVec 128) :
    Arm64.leBytes128 v = u128ToBytesLE v := by
  rw [leBytes128_eq_lanes8]
  apply List.ext_getElem
  · simp [lanes8]
  · intro i _ _
    simp only [lanes8, List.getElem_map, List.getElem_range, lane8_eq_extractLsb',
      u128ToBytesLE, List.getElem_ofFn, Nat.mul_comm]

private theorem ptsTo_u128ToBytesLE_eq (ptr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo ptr dq (u128ToBytesLE v) = ptsToU128 ptr dq v := by
  unfold ptsToU128; rw [leBytes128_eq_u128ToBytesLE]

theorem shaStateBytes_ptsTo_pair (ptr : BitVec 64) (dq : Dfrac) (st : ShaState) :
    ptsTo ptr dq (shaStateBytes st) =
      (ptsToU128 ptr dq (packSha256State128 st).1 ∗
       ptsToU128 (ptr + 16#64) dq (packSha256State128 st).2) := by
  have hbytes : shaStateBytes st =
      u128ToBytesLE (packSha256State128 st).1 ++ u128ToBytesLE (packSha256State128 st).2 :=
    (packSha256State128_bytes st).symm
  rw [hbytes, ptsTo_append (by simp), length_u128ToBytesLE,
      ptsTo_u128ToBytesLE_eq, ptsTo_u128ToBytesLE_eq]

private theorem blk64_decomp (blk : List (BitVec 8)) (h64 : blk.length = 64) :
    blk =
      u128ToBytesLE (bytesToU128LE (blk.take 16)) ++
      (u128ToBytesLE (bytesToU128LE ((blk.drop 16).take 16)) ++
      (u128ToBytesLE (bytesToU128LE ((blk.drop 32).take 16)) ++
       u128ToBytesLE (bytesToU128LE ((blk.drop 48).take 16)))) := by
  rw [u128ToBytesLE_bytesToU128LE (by simp [h64]),
      u128ToBytesLE_bytesToU128LE (by simp [h64]),
      u128ToBytesLE_bytesToU128LE (by simp [h64]),
      u128ToBytesLE_bytesToU128LE (by simp [h64])]
  have h48 : (blk.drop 48).take 16 = blk.drop 48 := List.take_of_length_le (by simp [h64])
  rw [h48]
  have s3 : blk.drop 32 = (blk.drop 32).take 16 ++ blk.drop 48 := by
    conv_lhs => rw [← List.take_append_drop 16 (blk.drop 32), List.drop_drop]
  have s2 : blk.drop 16 = (blk.drop 16).take 16 ++ blk.drop 32 := by
    conv_lhs => rw [← List.take_append_drop 16 (blk.drop 16), List.drop_drop]
  rw [← s3, ← s2, List.take_append_drop]

private theorem blk64_ptsTo_quad (ptr : BitVec 64) (dq : Dfrac) (blk : List (BitVec 8))
    (h64 : blk.length = 64) :
    ptsTo ptr dq blk =
      (ptsToU128 ptr dq (bytesToU128LE (blk.take 16)) ∗
       ptsToU128 (ptr + 0x10#64) dq (bytesToU128LE ((blk.drop 16).take 16)) ∗
       ptsToU128 (ptr + 0x20#64) dq (bytesToU128LE ((blk.drop 32).take 16)) ∗
       ptsToU128 (ptr + 0x30#64) dq (bytesToU128LE ((blk.drop 48).take 16))) := by
  conv_lhs => rw [blk64_decomp blk h64]
  rw [ptsTo_append (by simp), length_u128ToBytesLE,
      ptsTo_append (by simp), length_u128ToBytesLE,
      ptsTo_append (by simp), length_u128ToBytesLE]
  simp only [ptsTo_u128ToBytesLE_eq, AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

/-! ## 2. Pure AdvSIMD / Crypto Evaluator Fold Lemmas -/

private theorem shl_or_rev32 (w : BitVec 32) :
    ((((0#32 ||| ((w >>> 0 &&& BitVec.truncate 32 255#64) <<< 24)) |||
        ((w >>> 8 &&& BitVec.truncate 32 255#64) <<< 16)) |||
        ((w >>> 16 &&& BitVec.truncate 32 255#64) <<< 8)) |||
        ((w >>> 24 &&& BitVec.truncate 32 255#64) <<< 0)) = revBytes32 w := by
  have hm : BitVec.truncate 32 255#64 = 0xff#32 := rfl
  rw [hm]
  have hbyte : ∀ (s d k : Nat), k < 32 →
      (((w >>> s) &&& 0xff#32) <<< d).getLsbD k =
        (decide (d ≤ k) && decide (k < d + 8) && w.getLsbD (s + (k - d))) := by
    intro s d k hk
    have hff : ∀ j : Nat, (0xff#32).getLsbD j = decide (j < 8) := by
      intro j
      by_cases hj : j < 32
      · revert hj; have hf : ∀ m : Fin 32, (0xff#32).getLsbD m.val = decide (m.val < 8) := by decide
        exact fun hj => hf ⟨j, hj⟩
      · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show ¬(j < 8) by omega]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      hff, hk, decide_true, Bool.true_and]
    by_cases hd : k < d
    · simp [hd, show ¬(d ≤ k) by omega]
    · by_cases hlt : k < d + 8
      · simp [hd, hlt, show d ≤ k by omega, show k - d < 8 by omega]
      · simp [hd, hlt, show ¬(k - d < 8) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_zero,
      hbyte 0 24 k hk, hbyte 8 16 k hk, hbyte 16 8 k hk, hbyte 24 0 k hk]
  dsimp only [revBytes32, Bool.false_or, Nat.zero_add, Nat.sub_zero]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : k < 8
  · have a1 : ¬(24 ≤ k) := (by omega); have a2 : ¬(16 ≤ k) := (by omega); have a3 : ¬(8 ≤ k) := by omega
    simp only [h8, a1, a2, a3, Nat.zero_le, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, ↓reduceIte]
  · by_cases h16 : k < 16
    · have a1 : ¬(24 ≤ k) := (by omega); have a2 : ¬(16 ≤ k) := by omega
      have a3 : 8 ≤ k := (by omega); have a4 : k - 8 < 8 := by omega
      simp only [h8, h16, a1, a2, a3, a4, decide_true, decide_false,
        Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, ↓reduceIte]
    · by_cases h24 : k < 24
      · have a1 : ¬(24 ≤ k) := (by omega); have a2 : 16 ≤ k := (by omega); have a3 : ¬(k - 8 < 8) := by omega
        have a4 : k - 8 - 8 < 8 := (by omega); have a5 : k - 16 = k - 8 - 8 := by omega
        simp only [h8, h16, h24, a1, a2, a3, a4, a5, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, ↓reduceIte]
      · have a1 : 24 ≤ k := (by omega); have a2 : ¬(k - 8 < 8) := by omega
        have a3 : ¬(k - 8 - 8 < 8) := (by omega); have a4 : k - 8 - 8 - 8 < 8 := by omega
        have a5 : k - 24 = k - 8 - 8 - 8 := by omega
        simp only [h8, h16, h24, hk, a1, a2, a3, a4, a5, Nat.zero_add, decide_true, decide_false,
          Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false, ↓reduceIte]

private theorem revBytes32_quad_eq (v : BitVec 128) :
    revBytes32 (v.extractLsb' 96 32) ++ revBytes32 (v.extractLsb' 64 32) ++
      revBytes32 (v.extractLsb' 32 32) ++ revBytes32 (v.extractLsb' 0 32) = simdRev32 v := rfl

private theorem zipSimdLanes_add4s_eq (x y : BitVec 128) :
    Arm64.zipSimdLanes true 32 x y (fun a b => a + b) = simdAdd4S x y := by
  have hadd32 : ∀ a b : BitVec 128, (a + b).setWidth 32 = a.setWidth 32 + b.setWidth 32 := by
    intro a b; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have htrunc : ∀ (u : BitVec 128) (s : Nat),
      ((u >>> s) &&& 0xffffffff#128).setWidth 32 = u.extractLsb' s 32 := by
    intro u s; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hm : (0xffffffff#32)[k] = true := by revert k hk; decide
    simp [hk, hm]
  apply eq_of_lane32_eq; intro i hi
  rw [zipSimdLanes_true_32, lane32_foldl_range 4 _ hi]
  simp only [hi, ↓reduceIte, hadd32, htrunc, lane32_eq_extractLsb']
  unfold simdAdd4S
  interval_cases i
  · exact BitVec.extractLsb'_append_eq_right.symm
  · rw [BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 32), Nat.sub_self,
        BitVec.extractLsb'_append_eq_right]
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega), show 64 - 32 = 32 from rfl,
        BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 32), Nat.sub_self,
        BitVec.extractLsb'_append_eq_right]
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega), show 96 - 32 = 64 from rfl,
        BitVec.extractLsb'_append_eq_of_le (by omega), show 64 - 32 = 32 from rfl,
        BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 32), Nat.sub_self]
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

private theorem evalSu0_eq (vd vn : BitVec 128) :
    evalCryptoSha256Su0Val vd vn = sha256Su0 vd vn := rfl

private theorem evalSu1_su0_eq (s0 s1 s2 s3 : BitVec 128) :
    evalCryptoSha256Su1Val (sha256Su0 s0 s1) s2 s3 = sha256SchedStep s0 s1 s2 s3 := rfl

private theorem sha256Hash_true_eq (a e wk : BitVec 128) :
    Arm64.sha256Hash a e wk true = (sha256QuadStep a e wk).1 := rfl

private theorem sha256Hash_false_eq (a e wk : BitVec 128) :
    Arm64.sha256Hash a e wk false = (sha256QuadStep a e wk).2 := rfl

attribute [local irreducible]
  revBytes32 simdRev32 simdAdd4S sha256Su0 sha256Su1 sha256QuadStep sha256SchedStep sha256KQuad
  Arm64.sha256Hash AtomSep.evalCryptoSha256Su0Val AtomSep.evalCryptoSha256Su1Val Arm64.zipSimdLanes

/-! ## 3. Four-Segment Verification of the 99-Instruction Single-Block Kernel (`0x94..0x220`) -/

/-- Round-constant SIMD registers `q2..q7, q16..q25` loaded once before the block loop. -/
structure HwConstRegs (s : SimdRegs) : Prop where
  (k0 : s.v2 = sha256KQuad 0) (k1 : s.v3 = sha256KQuad 1) (k2 : s.v4 = sha256KQuad 2)
  (k3 : s.v5 = sha256KQuad 3) (k4 : s.v6 = sha256KQuad 4) (k5 : s.v7 = sha256KQuad 5)
  (k6 : s.v16 = sha256KQuad 6) (k7 : s.v17 = sha256KQuad 7) (k8 : s.v18 = sha256KQuad 8)
  (k9 : s.v19 = sha256KQuad 9) (k10 : s.v20 = sha256KQuad 10) (k11 : s.v21 = sha256KQuad 11)
  (k12 : s.v22 = sha256KQuad 12) (k13 : s.v23 = sha256KQuad 13) (k14 : s.v24 = sha256KQuad 14)
  (k15 : s.v25 = sha256KQuad 15)

/-- Callee-saved GPRs, `sp`, and untouched SIMD registers `d11..d15` (`d8..d10` are spilled). -/
structure HwSavedRegs (a b : MachineRegs) : Prop where
  (x19 : a.x19 = b.x19) (x20 : a.x20 = b.x20) (x21 : a.x21 = b.x21) (x22 : a.x22 = b.x22)
  (x23 : a.x23 = b.x23) (x24 : a.x24 = b.x24) (x25 : a.x25 = b.x25) (x26 : a.x26 = b.x26)
  (x27 : a.x27 = b.x27) (x28 : a.x28 = b.x28) (x29 : a.x29 = b.x29) (sp : a.sp = b.sp)
  (d11 : a.simd.v11.truncate 64 = b.simd.v11.truncate 64)
  (d12 : a.simd.v12.truncate 64 = b.simd.v12.truncate 64)
  (d13 : a.simd.v13.truncate 64 = b.simd.v13.truncate 64)
  (d14 : a.simd.v14.truncate 64 = b.simd.v14.truncate 64)
  (d15 : a.simd.v15.truncate 64 = b.simd.v15.truncate 64)

theorem HwSavedRegs.refl (rb : MachineRegs) : HwSavedRegs rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HwSavedRegs.trans {a b c : MachineRegs} (h1 : HwSavedRegs a b) (h2 : HwSavedRegs b c) :
    HwSavedRegs a c :=
  ⟨h1.x19.trans h2.x19, h1.x20.trans h2.x20, h1.x21.trans h2.x21, h1.x22.trans h2.x22,
   h1.x23.trans h2.x23, h1.x24.trans h2.x24, h1.x25.trans h2.x25, h1.x26.trans h2.x26,
   h1.x27.trans h2.x27, h1.x28.trans h2.x28, h1.x29.trans h2.x29, h1.sp.trans h2.sp,
   h1.d11.trans h2.d11, h1.d12.trans h2.d12, h1.d13.trans h2.d13, h1.d14.trans h2.d14,
   h1.d15.trans h2.d15⟩

/-- Loop-invariant register bundle across `0x94..0x220` in `aarch64_sha2::compress`. -/
structure HwSavedInv (rbSave rb : MachineRegs) (statePtr endPtr : BitVec 64) : Prop where
  (cs : HwSavedRegs rbSave rb) (x30 : rb.x30 = rbSave.x30)
  (x0 : rb.x0 = statePtr) (x8 : rb.x8 = endPtr) (ks : HwConstRegs rb.simd)

private theorem hwSavedInv_step {rbSave rb : MachineRegs} {statePtr endPtr : BitVec 64}
    (h : HwSavedInv rbSave rb statePtr endPtr) {rb' : MachineRegs}
    (hcs : HwSavedRegs rb rb') (hx30 : rb'.x30 = rb.x30)
    (hx0 : rb'.x0 = rb.x0) (hx8 : rb'.x8 = rb.x8) (hks : HwConstRegs rb'.simd) :
    HwSavedInv rbSave rb' statePtr endPtr :=
  ⟨h.cs.trans hcs, hx30.trans h.x30, hx0.trans h.x0, hx8.trans h.x8, hks⟩

set_option maxHeartbeats 400000 in
private theorem hw_seg0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rbSave rb : MachineRegs} {statePtr bPtr endPtr : BitVec 64} {dqBlk : Dfrac}
    {abcd0 efgh0 m0 m1 m2 m3 : BitVec 128} {R : SepProp} {post : BitVec 64 → SepProp}
    (hinv : HwSavedInv rbSave rb statePtr endPtr)
    (hx1 : rb.x1 = bPtr) (hv1 : rb.simd.v1 = abcd0) (hv0 : rb.simd.v0 = efgh0)
    (hcont : ∀ rb1 : MachineRegs,
      let s0_0 := simdRev32 m0; let s1_0 := simdRev32 m1
      let s2_0 := simdRev32 m2; let s3_0 := simdRev32 m3
      let q1 := sha256QuadStep abcd0 efgh0 (simdAdd4S s0_0 (sha256KQuad 0))
      let q2 := sha256QuadStep q1.1 q1.2 (simdAdd4S s1_0 (sha256KQuad 1))
      let s0_1 := sha256SchedStep s0_0 s1_0 s2_0 s3_0
      let s1_1 := sha256SchedStep s1_0 s2_0 s3_0 s0_1
      HwSavedInv rbSave rb1 statePtr endPtr → rb1.x1 = bPtr + 64#64 →
      rb1.pstate = AtomSep.subPState (bPtr + 64#64) endPtr →
      rb1.simd.v1 = abcd0 → rb1.simd.v0 = efgh0 → rb1.simd.v10 = q2.1 → rb1.simd.v31 = q2.2 →
      rb1.simd.v30 = simdAdd4S s2_0 (sha256KQuad 2) → rb1.simd.v26 = s0_1 → rb1.simd.v27 = s1_1 →
      rb1.simd.v28 = sha256Su0 s2_0 s3_0 → rb1.simd.v29 = s3_0 →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0xf0#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
         regsOwn rb1 ∗ ptsToU128 bPtr dqBlk m0 ∗ ptsToU128 (bPtr + 0x10#64) dqBlk m1 ∗
         ptsToU128 (bPtr + 0x20#64) dqBlk m2 ∗ ptsToU128 (bPtr + 0x30#64) dqBlk m3 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x94#64)
      (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
       regsOwn rb ∗ ptsToU128 bPtr dqBlk m0 ∗ ptsToU128 (bPtr + 0x10#64) dqBlk m1 ∗
       ptsToU128 (bPtr + 0x20#64) dqBlk m2 ∗ ptsToU128 (bPtr + 0x30#64) dqBlk m3 ∗ R) post := by
  rcases hinv.ks with ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13, hk14, hk15⟩
  have hrb : rb = { rb with x1 := bPtr, x8 := endPtr, simd := { rb.simd with
      v1 := abcd0, v0 := efgh0, v2 := sha256KQuad 0, v3 := sha256KQuad 1,
      v4 := sha256KQuad 2, v5 := sha256KQuad 3, v6 := sha256KQuad 4, v7 := sha256KQuad 5,
      v16 := sha256KQuad 6, v17 := sha256KQuad 7, v18 := sha256KQuad 8, v19 := sha256KQuad 9,
      v20 := sha256KQuad 10, v21 := sha256KQuad 11, v22 := sha256KQuad 12, v23 := sha256KQuad 13,
      v24 := sha256KQuad 14, v25 := sha256KQuad 15 } } := by
    have hx8 := hinv.x8; cases rb; cases ‹SimdRegs›; dsimp only at *; subst_vars; rfl
  rw [hrb]; sym_steps to 0xf0
  simp only [BitVec.or_self, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, List.range',
    List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, Id.run,
    shl_or_rev32, revBytes32_quad_eq,
    zipSimdLanes_add4s_eq, evalSu0_eq, evalSu1_su0_eq, sha256Hash_true_eq, sha256Hash_false_eq]
  sym_bind_regs rbOut
  refine Reaches.mono_pre ?_ (hcont rbOut ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · sep_perm
  · exact hwSavedInv_step hinv
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl hinv.x8.symm
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem hw_seg1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rbSave rb1 : MachineRegs} {statePtr bPtr endPtr : BitVec 64}
    {abcd0 efgh0 abcd2 efgh2 s2_0 s3_0 s0_1 s1_1 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hinv : HwSavedInv rbSave rb1 statePtr endPtr)
    (hx1 : rb1.x1 = bPtr + 64#64) (hps : rb1.pstate = AtomSep.subPState (bPtr + 64#64) endPtr)
    (hv1 : rb1.simd.v1 = abcd0) (hv0 : rb1.simd.v0 = efgh0)
    (hv10 : rb1.simd.v10 = abcd2) (hv31 : rb1.simd.v31 = efgh2)
    (hv30 : rb1.simd.v30 = simdAdd4S s2_0 (sha256KQuad 2))
    (hv26 : rb1.simd.v26 = s0_1) (hv27 : rb1.simd.v27 = s1_1)
    (hv28 : rb1.simd.v28 = sha256Su0 s2_0 s3_0) (hv29 : rb1.simd.v29 = s3_0)
    (hcont : ∀ rb2 : MachineRegs,
      let q3 := sha256QuadStep abcd2 efgh2 (simdAdd4S s2_0 (sha256KQuad 2))
      let q4 := sha256QuadStep q3.1 q3.2 (simdAdd4S s3_0 (sha256KQuad 3))
      let s2_1 := sha256SchedStep s2_0 s3_0 s0_1 s1_1
      let s3_1 := sha256SchedStep s3_0 s0_1 s1_1 s2_1
      let q5 := sha256QuadStep q4.1 q4.2 (simdAdd4S s0_1 (sha256KQuad 4))
      let q6 := sha256QuadStep q5.1 q5.2 (simdAdd4S s1_1 (sha256KQuad 5))
      let s0_2 := sha256SchedStep s0_1 s1_1 s2_1 s3_1
      let s1_2 := sha256SchedStep s1_1 s2_1 s3_1 s0_2
      HwSavedInv rbSave rb2 statePtr endPtr → rb2.x1 = bPtr + 64#64 →
      rb2.pstate = AtomSep.subPState (bPtr + 64#64) endPtr →
      rb2.simd.v1 = abcd0 → rb2.simd.v0 = efgh0 → rb2.simd.v9 = q6.1 → rb2.simd.v31 = q6.2 →
      rb2.simd.v30 = simdAdd4S s2_1 (sha256KQuad 6) → rb2.simd.v26 = s0_2 → rb2.simd.v27 = s1_2 →
      rb2.simd.v28 = sha256Su0 s2_1 s3_1 → rb2.simd.v29 = s3_1 →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x150#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
         regsOwn rb2 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0xf0#64)
      (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
       regsOwn rb1 ∗ R) post := by
  rcases hinv.ks with ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13, hk14, hk15⟩
  have hrb1 : rb1 = { rb1 with
      x1 := bPtr + 64#64, pstate := AtomSep.subPState (bPtr + 64#64) endPtr,
      simd := { rb1.simd with
        v1 := abcd0, v0 := efgh0, v10 := abcd2, v31 := efgh2,
        v30 := simdAdd4S s2_0 (sha256KQuad 2), v26 := s0_1, v27 := s1_1,
        v28 := sha256Su0 s2_0 s3_0, v29 := s3_0, v2 := sha256KQuad 0, v3 := sha256KQuad 1,
        v4 := sha256KQuad 2, v5 := sha256KQuad 3, v6 := sha256KQuad 4, v7 := sha256KQuad 5,
        v16 := sha256KQuad 6, v17 := sha256KQuad 7, v18 := sha256KQuad 8, v19 := sha256KQuad 9,
        v20 := sha256KQuad 10, v21 := sha256KQuad 11, v22 := sha256KQuad 12, v23 := sha256KQuad 13,
        v24 := sha256KQuad 14, v25 := sha256KQuad 15 } } := by
    cases rb1; cases ‹SimdRegs›; dsimp only at *; subst_vars; rfl
  rw [hrb1]; sym_steps to 0x150
  simp only [BitVec.or_self, zipSimdLanes_add4s_eq,
    evalSu0_eq, evalSu1_su0_eq, sha256Hash_true_eq, sha256Hash_false_eq]
  refine hcont _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hwSavedInv_step hinv
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem hw_seg2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rbSave rb2 : MachineRegs} {statePtr bPtr endPtr : BitVec 64}
    {abcd0 efgh0 abcd6 efgh6 s2_1 s3_1 s0_2 s1_2 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hinv : HwSavedInv rbSave rb2 statePtr endPtr)
    (hx1 : rb2.x1 = bPtr + 64#64) (hps : rb2.pstate = AtomSep.subPState (bPtr + 64#64) endPtr)
    (hv1 : rb2.simd.v1 = abcd0) (hv0 : rb2.simd.v0 = efgh0)
    (hv9 : rb2.simd.v9 = abcd6) (hv31 : rb2.simd.v31 = efgh6)
    (hv30 : rb2.simd.v30 = simdAdd4S s2_1 (sha256KQuad 6))
    (hv26 : rb2.simd.v26 = s0_2) (hv27 : rb2.simd.v27 = s1_2)
    (hv28 : rb2.simd.v28 = sha256Su0 s2_1 s3_1) (hv29 : rb2.simd.v29 = s3_1)
    (hcont : ∀ rb3 : MachineRegs,
      let s2_2 := sha256SchedStep s2_1 s3_1 s0_2 s1_2
      let q7 := sha256QuadStep abcd6 efgh6 (simdAdd4S s2_1 (sha256KQuad 6))
      let s3_2 := sha256SchedStep s3_1 s0_2 s1_2 s2_2
      let q8 := sha256QuadStep q7.1 q7.2 (simdAdd4S s3_1 (sha256KQuad 7))
      let s0_3 := sha256SchedStep s0_2 s1_2 s2_2 s3_2
      let q9 := sha256QuadStep q8.1 q8.2 (simdAdd4S s0_2 (sha256KQuad 8))
      let s1_3 := sha256SchedStep s1_2 s2_2 s3_2 s0_3
      let q10 := sha256QuadStep q9.1 q9.2 (simdAdd4S s1_2 (sha256KQuad 9))
      HwSavedInv rbSave rb3 statePtr endPtr → rb3.x1 = bPtr + 64#64 →
      rb3.pstate = AtomSep.subPState (bPtr + 64#64) endPtr →
      rb3.simd.v1 = abcd0 → rb3.simd.v0 = efgh0 → rb3.simd.v31 = q10.1 → rb3.simd.v8 = q10.2 →
      rb3.simd.v30 = simdAdd4S s2_2 (sha256KQuad 10) → rb3.simd.v26 = s0_3 → rb3.simd.v27 = s1_3 →
      rb3.simd.v28 = sha256Su0 s2_2 s3_2 → rb3.simd.v29 = s3_2 →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x1b0#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
         regsOwn rb3 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x150#64)
      (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
       regsOwn rb2 ∗ R) post := by
  rcases hinv.ks with ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13, hk14, hk15⟩
  have hrb2 : rb2 = { rb2 with
      x1 := bPtr + 64#64, pstate := AtomSep.subPState (bPtr + 64#64) endPtr,
      simd := { rb2.simd with
        v1 := abcd0, v0 := efgh0, v9 := abcd6, v31 := efgh6,
        v30 := simdAdd4S s2_1 (sha256KQuad 6), v26 := s0_2, v27 := s1_2,
        v28 := sha256Su0 s2_1 s3_1, v29 := s3_1, v2 := sha256KQuad 0, v3 := sha256KQuad 1,
        v4 := sha256KQuad 2, v5 := sha256KQuad 3, v6 := sha256KQuad 4, v7 := sha256KQuad 5,
        v16 := sha256KQuad 6, v17 := sha256KQuad 7, v18 := sha256KQuad 8, v19 := sha256KQuad 9,
        v20 := sha256KQuad 10, v21 := sha256KQuad 11, v22 := sha256KQuad 12, v23 := sha256KQuad 13,
        v24 := sha256KQuad 14, v25 := sha256KQuad 15 } } := by
    cases rb2; cases ‹SimdRegs›; dsimp only at *; subst_vars; rfl
  rw [hrb2]; sym_steps to 0x1b0
  simp only [BitVec.or_self, zipSimdLanes_add4s_eq,
    evalSu0_eq, evalSu1_su0_eq, sha256Hash_true_eq, sha256Hash_false_eq]
  refine hcont _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hwSavedInv_step hinv
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem hw_seg3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rbSave rb3 : MachineRegs} {statePtr bPtr endPtr : BitVec 64}
    {abcd0 efgh0 abcd10 efgh10 s2_2 s3_2 s0_3 s1_3 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hinv : HwSavedInv rbSave rb3 statePtr endPtr)
    (hx1 : rb3.x1 = bPtr + 64#64) (hps : rb3.pstate = AtomSep.subPState (bPtr + 64#64) endPtr)
    (hv1 : rb3.simd.v1 = abcd0) (hv0 : rb3.simd.v0 = efgh0)
    (hv31 : rb3.simd.v31 = abcd10) (hv8 : rb3.simd.v8 = efgh10)
    (hv30 : rb3.simd.v30 = simdAdd4S s2_2 (sha256KQuad 10))
    (hv26 : rb3.simd.v26 = s0_3) (hv27 : rb3.simd.v27 = s1_3)
    (hv28 : rb3.simd.v28 = sha256Su0 s2_2 s3_2) (hv29 : rb3.simd.v29 = s3_2)
    (hcont : ∀ rb4 : MachineRegs,
      let s2_3 := sha256SchedStep s2_2 s3_2 s0_3 s1_3
      let q11 := sha256QuadStep abcd10 efgh10 (simdAdd4S s2_2 (sha256KQuad 10))
      let s3_3 := sha256SchedStep s3_2 s0_3 s1_3 s2_3
      let q12 := sha256QuadStep q11.1 q11.2 (simdAdd4S s3_2 (sha256KQuad 11))
      let q13 := sha256QuadStep q12.1 q12.2 (simdAdd4S s0_3 (sha256KQuad 12))
      let q14 := sha256QuadStep q13.1 q13.2 (simdAdd4S s1_3 (sha256KQuad 13))
      let q15 := sha256QuadStep q14.1 q14.2 (simdAdd4S s2_3 (sha256KQuad 14))
      let q16 := sha256QuadStep q15.1 q15.2 (simdAdd4S s3_3 (sha256KQuad 15))
      HwSavedInv rbSave rb4 statePtr endPtr → rb4.x1 = bPtr + 64#64 →
      rb4.pstate = AtomSep.subPState (bPtr + 64#64) endPtr →
      rb4.simd.v1 = simdAdd4S q16.1 abcd0 → rb4.simd.v0 = simdAdd4S q16.2 efgh0 →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x220#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
         regsOwn rb4 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x1b0#64)
      (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
       regsOwn rb3 ∗ R) post := by
  rcases hinv.ks with ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13, hk14, hk15⟩
  have hrb3 : rb3 = { rb3 with
      x1 := bPtr + 64#64, pstate := AtomSep.subPState (bPtr + 64#64) endPtr,
      simd := { rb3.simd with
        v1 := abcd0, v0 := efgh0, v31 := abcd10, v8 := efgh10,
        v30 := simdAdd4S s2_2 (sha256KQuad 10), v26 := s0_3, v27 := s1_3,
        v28 := sha256Su0 s2_2 s3_2, v29 := s3_2, v2 := sha256KQuad 0, v3 := sha256KQuad 1,
        v4 := sha256KQuad 2, v5 := sha256KQuad 3, v6 := sha256KQuad 4, v7 := sha256KQuad 5,
        v16 := sha256KQuad 6, v17 := sha256KQuad 7, v18 := sha256KQuad 8, v19 := sha256KQuad 9,
        v20 := sha256KQuad 10, v21 := sha256KQuad 11, v22 := sha256KQuad 12, v23 := sha256KQuad 13,
        v24 := sha256KQuad 14, v25 := sha256KQuad 15 } } := by
    cases rb3; cases ‹SimdRegs›; dsimp only at *; subst_vars; rfl
  rw [hrb3]; sym_steps to 0x220
  simp only [BitVec.or_self, zipSimdLanes_add4s_eq,
    evalSu0_eq, evalSu1_su0_eq, sha256Hash_true_eq, sha256Hash_false_eq]
  refine hcont _ ?_ rfl rfl rfl rfl
  exact hwSavedInv_step hinv
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-block execution of `0x94..0x220` in `aarch64_sha2::compress`, advancing `(v1, v0)` from
`packSha256State128 curSt` to `packSha256State128 (sha256CompressState curSt blk)`. -/
theorem hw_one_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rbSave rb : MachineRegs} {statePtr bPtr endPtr : BitVec 64} {dqBlk : Dfrac}
    {curSt : ShaState} {blk : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hinv : HwSavedInv rbSave rb statePtr endPtr)
    (h64 : blk.length = 64)
    (hx1 : rb.x1 = bPtr)
    (hv1 : rb.simd.v1 = (packSha256State128 curSt).1)
    (hv0 : rb.simd.v0 = (packSha256State128 curSt).2)
    (hcont : ∀ rb' : MachineRegs,
      HwSavedInv rbSave rb' statePtr endPtr →
      rb'.x1 = bPtr + 64#64 →
      rb'.pstate = AtomSep.subPState (bPtr + 64#64) endPtr →
      rb'.simd.v1 = (packSha256State128 (sha256CompressState curSt blk)).1 →
      rb'.simd.v0 = (packSha256State128 (sha256CompressState curSt blk)).2 →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x220#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
         regsOwn rb' ∗ ptsTo bPtr dqBlk blk ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x94#64)
      (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
       regsOwn rb ∗ ptsTo bPtr dqBlk blk ∗ R) post := by
  have hquad := blk64_ptsTo_quad bPtr dqBlk blk h64
  refine Reaches.mono_pre (by rw [hquad]; sep_perm) ?_
  refine hw_seg0 hinv hx1 hv1 hv0 fun rb1 hinv1 hx1_1 hps1 hv1_1 hv0_1 hv10_1 hv31_1 hv30_1 hv26_1 hv27_1 hv28_1 hv29_1 => ?_
  refine hw_seg1 hinv1 hx1_1 hps1 hv1_1 hv0_1 hv10_1 hv31_1 hv30_1 hv26_1 hv27_1 hv28_1 hv29_1
    fun rb2 hinv2 hx1_2 hps2 hv1_2 hv0_2 hv9_2 hv31_2 hv30_2 hv26_2 hv27_2 hv28_2 hv29_2 => ?_
  refine hw_seg2 hinv2 hx1_2 hps2 hv1_2 hv0_2 hv9_2 hv31_2 hv30_2 hv26_2 hv27_2 hv28_2 hv29_2
    fun rb3 hinv3 hx1_3 hps3 hv1_3 hv0_3 hv31_3 hv8_3 hv30_3 hv26_3 hv27_3 hv28_3 hv29_3 => ?_
  refine hw_seg3 hinv3 hx1_3 hps3 hv1_3 hv0_3 hv31_3 hv8_3 hv30_3 hv26_3 hv27_3 hv28_3 hv29_3
    fun rb4 hinv4 hx1_4 hps4 hv1_4 hv0_4 => ?_
  have hblk_eq :
      (rb4.simd.v1, rb4.simd.v0) =
        armv8Sha256Block128 (packSha256State128 curSt).1 (packSha256State128 curSt).2 blk := by
    rw [hv1_4, hv0_4]; rfl
  rw [armv8Sha256Block128_pack_eq curSt blk h64] at hblk_eq
  refine Reaches.mono_pre ?_
    (hcont rb4 hinv4 hx1_4 hps4 (congrArg Prod.fst hblk_eq) (congrArg Prod.snd hblk_eq))
  rw [hquad]; sep_perm

end LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase
