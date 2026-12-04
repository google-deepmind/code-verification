/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm

/-!
# Shared NEON `cbd2` Algebra & Stack/Call Helpers for Phase 3 (`Encaps1NoiseBase`)

Shared `.rodata` `leBytes128` bundle, pure NEON `cbd2` algebra, and Phase 3 `subAtom` / `bl` call
helpers reused by `Encaps1NoiseE1` and `Encaps1NoiseE2` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE simdDeinterleaveReg)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac Entails MachineRegs Reaches AbiSpec AbiCallOk CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  bupd_frame_r bupd_sepConj decodeSimdSizedPure word128OfBytesLE_append_leBytes128_zero)
open Carbon.ObjLink (LinkPlacement TargetRef CodeAtomLoaded ObjDataAtom relocSiteAt step_atom_call26_frameX30)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (zeroPoly samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack8x16 pack4x32 PolyVec128
  lane16_pack8x16 lane32_pack4x32 lane16_polyVec128 ext_lane16 fin8_cases)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdTbl16b simdSub8h simdUshr8h simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h
  simdTrn1_8h simdTrn2_8h lane16_simdSub8h lane16_and lane16_simdUshr8h lane16_simdUzp1_8h
  lane16_simdUzp2_8h lane16_simdZip1_8h lane16_simdZip2_8h lane16_simdTrn1_8h lane16_simdTrn2_8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  cbd2SwarSum cbd2CoeffFromWord readU32LE neonCbd2Poly16)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser
  dup_ctx_roData cbd2CstSlots uninitSlots16 ptsToUninit_eq_uninitSlots16
  polySlots128 polySlots128_eq_ptsTo vecs128Bytes vecs128Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  simdAdd4s simdUshr4s simdAddhn4h simdAddhn2_8h simdIns32 simdIns64 simdTbl2_16b
  lane32_simdIns32 lane64_simdIns64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (lane8_pack16x8)

/-! ## 1. `.rodata` `leBytes128` Form & Pure NEON `cbd2` Algebra -/

@[expose] def cbd2CstVecSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x750#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗ ptsTo (sp + 0x800#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

theorem cbd2CstSlots_eq_vecSlots (sp : BitVec 64) : cbd2CstSlots sp = cbd2CstVecSlots sp := by
  unfold cbd2CstSlots cbd2CstVecSlots
  have hb (a : ObjDataAtom) (v : BitVec 128) (h : a.bytes = leBytes128 v := by decide) := h
  rw [hb libcrux_ml_kem_cst16_off180Atom 0xfffefffe1f1e0f0efffefffefffefffe#128, hb libcrux_ml_kem_cst16_off170Atom 0xfffefffefffefffefffefffe1f1e0f0e#128,
      hb libcrux_ml_kem_cst16_off160Atom 0xfffefffefffefffe1f1e0f0efffefffe#128, hb libcrux_ml_kem_cst16_off150Atom 0xfffefffefffefffefffefffe1d1c0d0c#128,
      hb libcrux_ml_kem_cst16_off140Atom 0xfffefffefffefffe1d1c0d0cfffefffe#128, hb libcrux_ml_kem_cst16_off130Atom 0x1b1a0b0afffefffefffefffefffefffe#128,
      hb libcrux_ml_kem_cst16_off120Atom 0xfffefffefffefffefffefffe1b1a0b0a#128, hb libcrux_ml_kem_cst16_off110Atom 0x19180908fffefffefffefffefffefffe#128,
      hb libcrux_ml_kem_cst16_off100Atom 0xfffefffefffefffe19180908fffefffe#128, hb libcrux_ml_kem_cst16_offf0Atom  0xfffefffe17160706fffefffefffefffe#128,
      hb libcrux_ml_kem_cst16_offe0Atom  0xfffefffefffefffefffefffe17160706#128, hb libcrux_ml_kem_cst16_offd0Atom  0x15140504fffefffefffefffefffefffe#128,
      hb libcrux_ml_kem_cst16_offc0Atom  0xfffefffefffefffefffefffe15140504#128, hb libcrux_ml_kem_cst16_offb0Atom  0xfffefffe13120302fffefffefffefffe#128,
      hb libcrux_ml_kem_cst16_offa0Atom  0x13120302fffefffefffefffefffefffe#128, hb libcrux_ml_kem_cst16_off70Atom  0xfffefffefffefffe11100100fffefffe#128,
      hb libcrux_ml_kem_cst16_off60Atom  0xffffff03ffffff02ffffff01ffffff00#128, hb libcrux_ml_kem_cst16_off50Atom  0xffffff07ffffff06ffffff05ffffff04#128,
      hb libcrux_ml_kem_cst16_off40Atom  0xffffff0bffffff0affffff09ffffff08#128, hb libcrux_ml_kem_cst16_off30Atom  0xffffff0fffffff0effffff0dffffff0c#128,
      hb libcrux_ml_kem_cst16_off90Atom  0xfffefffe11100100fffefffefffefffe#128, hb libcrux_ml_kem_cst16_off80Atom  0x11100100fffefffefffefffefffefffe#128]

theorem decodeSimd_q128_0 (v0 : BitVec 128) (rest : List (BitVec 8)) :
    decodeSimdSizedPure .Q128 (leBytes128 v0 ++ rest) 0 = v0 := by
  simp [decodeSimdSizedPure, word128OfBytesLE_append_leBytes128_zero]

theorem decodeSimd_q128_step (v0 : BitVec 128) (rest : List (BitVec 8)) (k : Nat) :
    decodeSimdSizedPure .Q128 (leBytes128 v0 ++ rest) (16 + k) =
      decodeSimdSizedPure .Q128 rest k := by
  have hlen : (leBytes128 v0).length = 16 := Carbon.length_leBytes128 v0
  have hw32 (m : Nat) :
      word32OfBytesLE (leBytes128 v0 ++ rest) (16 + m) = word32OfBytesLE rest m := by
    simp only [word32OfBytesLE, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp only [hlen, show 16 + m - 16 = m by omega, show 16 + m + 1 - 16 = m + 1 by omega,
      show 16 + m + 2 - 16 = m + 2 by omega, show 16 + m + 3 - 16 = m + 3 by omega]
  dsimp only [decodeSimdSizedPure, word128OfBytesLE, word64OfBytesLE]
  rw [show 16 + k + 8 + 4 = 16 + (k + 8 + 4) by omega,
      show 16 + k + 8 = 16 + (k + 8) by omega, show 16 + k + 4 = 16 + (k + 4) by omega,
      hw32 (k + 8 + 4), hw32 (k + 8), hw32 (k + 4), hw32 k]

theorem decodeSimd_q128_single (v0 : BitVec 128) :
    decodeSimdSizedPure .Q128 (leBytes128 v0) 0 = v0 := by simp [decodeSimdSizedPure]
theorem lane32_orr (a b : BitVec 128) (i : Fin 4) : lane32 (a ||| b) i = lane32 a i ||| lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane32, hk]
theorem lane32_and (a b : BitVec 128) (i : Fin 4) : lane32 (a &&& b) i = lane32 a i &&& lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane32, hk]

private theorem lane8_orr_shift8 (acc : BitVec 128) (b : BitVec 8) (j : Nat) (e : Fin 16) :
    lane8 (acc ||| (b.zeroExtend 128 <<< (j * 8))) e = if e.val = j then lane8 acc e ||| b else lane8 acc e := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane8, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, show 8 * e.val + k < 128 by omega]
  by_cases hej : e.val = j
  · subst hej; simp [hk, show ¬(8 * e.val + k < e.val * 8) by omega,
      show 8 * e.val + k - e.val * 8 = k by omega, show k < 128 by omega]
  · by_cases hlt : 8 * e.val + k < j * 8
    · simp [hej, hlt, hk]
    · simp [hej, hlt, hk, BitVec.getLsbD_of_ge b (8 * e.val + k - j * 8) (by omega)]

private theorem lane8_foldl_bytes (n : Nat) (f : Nat → BitVec 8) (e : Fin 16) :
    lane8 ((List.range n).foldl (fun acc j => acc ||| ((f j).zeroExtend 128 <<< (j * 8))) 0#128) e =
      if e.val < n then f e.val else 0#8 := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane8, hk]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lane8_orr_shift8, ih]
    by_cases hem : e.val = m
    · subst hem; simp
    · simp [hem, show (e.val < m + 1) ↔ (e.val < m) by omega]

private theorem getSimdLane8_eq_zext (v : BitVec 128) (i : Fin 16) :
    Arm64.getSimdLane v 8 i.val = (lane8 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [Arm64.getSimdLane, lane8, BitVec.zeroExtend, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hk, decide_true, Bool.true_and]
  have hm : ((1#128 <<< 8) - 1#128).getLsbD k = decide (k < 8) := by
    show (0xff#128).getLsbD k = decide (k < 8)
    by_cases h8 : k < 8
    · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | decide
    · simp [h8, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 255 / 2 ^ k = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega)
      omega
  rw [hm]
  by_cases h8 : k < 8
  · simp [h8]; congr 1; omega
  · simp [h8]

private theorem lane8_deinterleave4 (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (e : Fin 16) :
    lane8 (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3) e =
      lane8 (match e.val / 4 with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3)
        ⟨(4 * e.val + sIdx.val) % 16, by omega⟩ := by
  dsimp only [simdDeinterleaveReg]
  have h16 : (if true then 128 else 64) / (8 <<< (0#2 : BitVec 2).toNat) = 16 := rfl
  have he8 : (8 <<< (0#2 : BitVec 2).toNat) = 8 := rfl
  have hstep (acc v : BitVec 128) (j : Nat) :
      acc ||| (Arm64.getSimdLane v 8 ((j * 4 + sIdx.val) % 16) <<< (j * 8)) =
      acc ||| ((lane8 v ⟨(j * 4 + sIdx.val) % 16, by omega⟩).zeroExtend 128 <<< (j * 8)) := by
    rw [getSimdLane8_eq_zext v ⟨(j * 4 + sIdx.val) % 16, by omega⟩]
  rw [h16]; simp only [he8, hstep]
  rw [lane8_foldl_bytes 16 _ e]
  simp only [e.isLt, ↓reduceIte, show e.val * 4 = 4 * e.val by omega,
    show (4 * e.val + sIdx.val) / 16 = e.val / 4 by omega]
  rcases e.val / 4 with _ | _ | _ | _ <;> rfl

private theorem getLsbD_zext32_shl (b : BitVec 8) (s k : Nat) (hk : k < 32) :
    (b.zeroExtend 32 <<< s).getLsbD k = (decide (s ≤ k ∧ k < s + 8) && b.getLsbD (k - s)) := by
  simp only [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hk, decide_true, Bool.true_and]
  by_cases hs : k < s
  · simp [hs, show ¬(s ≤ k) by omega]
  · by_cases h8 : k < s + 8
    · simp [hs, h8, show s ≤ k by omega, show k - s < 32 by omega]
    · simp [hs, h8, BitVec.getLsbD_of_ge b (k - s) (by omega)]

theorem reassemble_lane32 (u : BitVec 128) (w : Fin 4) :
    (((lane8 u ⟨4 * w.val + 1, by omega⟩).zeroExtend 32 <<< 8) |||
      (lane8 u ⟨4 * w.val, by omega⟩).zeroExtend 32) |||
    (((lane8 u ⟨4 * w.val + 2, by omega⟩).zeroExtend 32 <<< 16) |||
      ((lane8 u ⟨4 * w.val + 3, by omega⟩).zeroExtend 32 <<< 24)) = lane32 u w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hz0 : (lane8 u ⟨4 * w.val, by omega⟩).zeroExtend 32 =
      (lane8 u ⟨4 * w.val, by omega⟩).zeroExtend 32 <<< 0 := by simp
  rw [hz0]
  simp only [BitVec.getLsbD_or, getLsbD_zext32_shl _ _ k hk, lane32, lane8,
    BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
    congr 1; omega
  · by_cases h16 : k < 16
    · simp [h8, show k < 8 + 8 by omega, show 8 ≤ k by omega, show k - 8 < 8 by omega,
        show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
      congr 1; omega
    · by_cases h24 : k < 24
      · simp [h8, show ¬(k < 8 + 8) by omega, show k < 16 + 8 by omega, show 16 ≤ k by omega,
          show k - 16 < 8 by omega, show ¬(24 ≤ k) by omega]
        congr 1; omega
      · simp [h8, show ¬(k < 8 + 8) by omega, show ¬(k < 16 + 8) by omega,
          show 24 ≤ k by omega, show k - 24 < 8 by omega]
        congr 1; omega

private theorem lane32_tbl_deint_gen {mask : BitVec 128} {g : Fin 4}
    (sIdx : Fin 4) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4)
    (hm : ∀ k : Fin 4, (lane8 mask ⟨4 * k.val, by omega⟩).toNat = 4 * g.val + k.val)
    (hm_other : ∀ i : Fin 16, i.val % 4 ≠ 0 → 16 ≤ (lane8 mask i).toNat) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3) mask) w =
      (lane8 (match g.val with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3)
        ⟨4 * w.val + sIdx.val, by omega⟩).zeroExtend 32 := by
  let ug := match g.val with | 0 => u0 | 1 => u1 | 2 => u2 | _ => u3
  have htbl : ∀ i : Fin 16,
      lane8 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx.val u0 u1 u2 u3) mask) i =
        if h : i.val % 4 = 0 then lane8 ug ⟨4 * (i.val / 4) + sIdx.val, by omega⟩ else 0#8 := by
    intro i; dsimp only [simdTbl16b]; rw [lane8_pack16x8]
    by_cases hmod : i.val % 4 = 0
    · have hi : i = ⟨4 * (i.val / 4), by omega⟩ := by ext; dsimp; omega
      have hmk := hm ⟨i.val / 4, by omega⟩
      dsimp only at hmk; rw [← hi] at hmk
      have hlt : 4 * g.val + i.val / 4 < 16 := by omega
      simp only [hmod, ↓reduceDIte, hmk, hlt]
      rw [lane8_deinterleave4 sIdx u0 u1 u2 u3 ⟨4 * g.val + i.val / 4, hlt⟩]
      simp only [ug, show (4 * g.val + i.val / 4) / 4 = g.val by omega]
      congr 1; ext; dsimp; omega
    · have hge := hm_other i hmod
      simp [hmod, show ¬((lane8 mask i).toNat < 16) by omega]
  have hz8 : (0#8).zeroExtend 32 <<< 8 = 0#32 := rfl
  have hz16 : (0#8).zeroExtend 32 <<< 16 = 0#32 := rfl
  have hz24 : (0#8).zeroExtend 32 <<< 24 = 0#32 := rfl
  rw [← reassemble_lane32 _ w,
      htbl ⟨4 * w.val + 1, by omega⟩, htbl ⟨4 * w.val, by omega⟩,
      htbl ⟨4 * w.val + 2, by omega⟩, htbl ⟨4 * w.val + 3, by omega⟩]
  simp only [show (4 * w.val + 1) % 4 ≠ 0 by omega, show (4 * w.val) % 4 = 0 by omega,
    show (4 * w.val + 2) % 4 ≠ 0 by omega, show (4 * w.val + 3) % 4 ≠ 0 by omega,
    ↓reduceDIte, hz8, hz16, hz24, BitVec.zero_or, BitVec.or_zero]
  apply congrArg (BitVec.zeroExtend 32); apply congrArg (lane8 ug); ext; dsimp; omega

theorem lane32_tbl_deint_off60 (sIdx : Nat) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) (hs : sIdx < 4 := by decide) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx u0 u1 u2 u3) 0xffffff03ffffff02ffffff01ffffff00#128) w =
      (lane8 u0 ⟨4 * w.val + sIdx, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 0) ⟨sIdx, hs⟩ u0 u1 u2 u3 w (by decide) (by decide)

theorem lane32_tbl_deint_off50 (sIdx : Nat) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) (hs : sIdx < 4 := by decide) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx u0 u1 u2 u3) 0xffffff07ffffff06ffffff05ffffff04#128) w =
      (lane8 u1 ⟨4 * w.val + sIdx, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 1) ⟨sIdx, hs⟩ u0 u1 u2 u3 w (by decide) (by decide)

theorem lane32_tbl_deint_off40 (sIdx : Nat) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) (hs : sIdx < 4 := by decide) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx u0 u1 u2 u3) 0xffffff0bffffff0affffff09ffffff08#128) w =
      (lane8 u2 ⟨4 * w.val + sIdx, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 2) ⟨sIdx, hs⟩ u0 u1 u2 u3 w (by decide) (by decide)

theorem lane32_tbl_deint_off30 (sIdx : Nat) (u0 u1 u2 u3 : BitVec 128) (w : Fin 4) (hs : sIdx < 4 := by decide) :
    lane32 (simdTbl16b (simdDeinterleaveReg true 0#2 4 sIdx u0 u1 u2 u3) 0xffffff0fffffff0effffff0dffffff0c#128) w =
      (lane8 u3 ⟨4 * w.val + sIdx, by omega⟩).zeroExtend 32 :=
  lane32_tbl_deint_gen (g := 3) ⟨sIdx, hs⟩ u0 u1 u2 u3 w (by decide) (by decide)

/-! ### Stage B1 & B2 (`swarLo`, `swarHi`, `coeffRow`) -/

@[expose] def uPairWord (x y : BitVec 128) (w : Fin 8) : BitVec 32 :=
  if h : w.val < 4 then lane32 x ⟨w.val, h⟩ else lane32 y ⟨w.val - 4, by omega⟩
@[expose] def swarLo (x y : BitVec 128) : BitVec 128 := pack8x16 fun w => (cbd2SwarSum (uPairWord x y w)).truncate 16
@[expose] def swarHi (x y : BitVec 128) : BitVec 128 := pack8x16 fun w => (cbd2SwarSum (uPairWord x y w) >>> 16).truncate 16
@[expose] def coeffRow (x y : BitVec 128) (j : Fin 8) : BitVec 128 := pack8x16 fun w => cbd2CoeffFromWord (uPairWord x y w) j

theorem lane32_mask_0x55 : ∀ i : Fin 4, lane32 0x55555555555555555555555555555555#128 i = 0x55555555#32 := by decide

theorem lane16_eq_of_lane32 (v : BitVec 128) (i : Fin 8) :
    lane16 v i = if i.val % 2 = 0 then (lane32 v ⟨i.val / 2, by omega⟩).truncate 16
      else (lane32 v ⟨i.val / 2, by omega⟩ >>> 16).truncate 16 := by
  by_cases hev : i.val % 2 = 0 <;> (
    simp only [hev, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and,
      show b < 32 by omega, show 16 + b < 32 by omega]; congr 1; omega)

theorem stageB1_swar_eq (x y : BitVec 128) :
    let dx := simdAdd4s (simdUshr4s x 1 &&& 0x55555555555555555555555555555555#128) (x &&& 0x55555555555555555555555555555555#128)
    let dy := simdAdd4s (simdUshr4s y 1 &&& 0x55555555555555555555555555555555#128) (y &&& 0x55555555555555555555555555555555#128)
    simdUzp1_8h dx dy = swarLo x y ∧ simdUzp2_8h dx dy = swarHi x y ∧
    simdAddhn2_8h (simdAddhn4h (simdUshr4s x 1 &&& 0x55555555555555555555555555555555#128)
        (x &&& 0x55555555555555555555555555555555#128))
      (simdUshr4s y 1 &&& 0x55555555555555555555555555555555#128)
      (y &&& 0x55555555555555555555555555555555#128) = swarHi x y := by
  dsimp only
  have hdx (k : Fin 4) : lane32 (simdAdd4s (simdUshr4s x 1 &&& 0x55555555555555555555555555555555#128)
      (x &&& 0x55555555555555555555555555555555#128)) k = cbd2SwarSum (lane32 x k) := by
    simp [lane32_and, lane32_mask_0x55, cbd2SwarSum]
  have hdy (k : Fin 4) : lane32 (simdAdd4s (simdUshr4s y 1 &&& 0x55555555555555555555555555555555#128)
      (y &&& 0x55555555555555555555555555555555#128)) k = cbd2SwarSum (lane32 y k) := by
    simp [lane32_and, lane32_mask_0x55, cbd2SwarSum]
  refine ⟨?_, ?_, ?_⟩
  · apply ext_lane16; intro w; rw [lane16_simdUzp1_8h, swarLo, lane16_pack8x16]
    induction w using fin8_cases <;> (split_ifs <;> first | omega | (rw [lane16_eq_of_lane32]; simp [uPairWord, hdx, hdy]))
  · apply ext_lane16; intro w; rw [lane16_simdUzp2_8h, swarHi, lane16_pack8x16]
    induction w using fin8_cases <;> (split_ifs <;> first | omega | (rw [lane16_eq_of_lane32]; simp [uPairWord, hdx, hdy]))
  · apply ext_lane16; intro w; induction w using fin8_cases <;> simp [swarHi, uPairWord, lane32_and, lane32_mask_0x55, cbd2SwarSum]

private theorem bic16_ushr8 (h : BitVec 16) : (h >>> 8) &&& 0xff03#16 = (h >>> 8) &&& 3#16 := by
  apply BitVec.eq_of_toNat_eq; have hh := h.isLt
  exact (by decide +kernel : ∀ n : Fin 256, (n.val &&& 65283) = (n.val &&& 3)) ⟨h.toNat >>> 8, by rw [Nat.shiftRight_eq_div_pow]; omega⟩
private theorem bic16_ushr10 (h : BitVec 16) : (h >>> 10) &&& 0xffc3#16 = (h >>> 10) &&& 3#16 := by
  apply BitVec.eq_of_toNat_eq; have hh := h.isLt
  exact (by decide +kernel : ∀ n : Fin 64, (n.val &&& 65475) = (n.val &&& 3)) ⟨h.toNat >>> 10, by rw [Nat.shiftRight_eq_div_pow]; omega⟩
private theorem bic16_ushr12 (h : BitVec 16) : (h >>> 12) &&& 0xfff3#16 = (h >>> 12) &&& 3#16 := by
  apply BitVec.eq_of_toNat_eq; have hh := h.isLt
  exact (by decide +kernel : ∀ n : Fin 16, (n.val &&& 65523) = (n.val &&& 3)) ⟨h.toNat >>> 12, by rw [Nat.shiftRight_eq_div_pow]; omega⟩
private theorem nobic16_ushr14 (h : BitVec 16) : h >>> 14 = (h >>> 14) &&& 3#16 := by
  apply BitVec.eq_of_toNat_eq; have hh := h.isLt
  exact (by decide : ∀ n : Fin 4, n.val = (n.val &&& 3)) ⟨h.toNat >>> 14, by rw [Nat.shiftRight_eq_div_pow]; omega⟩
private theorem setWidth16_sub32 (a b : BitVec 32) : (a - b).truncate 16 = a.truncate 16 - b.truncate 16 := by
  apply BitVec.eq_of_toNat_eq; have := a.isLt; have := b.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub]; omega

private theorem trunc16_shr_and3_lo (d : BitVec 32) (s : Nat)
    (hs : s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8 ∨ s = 10 ∨ s = 12 ∨ s = 14) :
    ((d.truncate 16 >>> s) &&& 3#16) = (((d >>> s) &&& 3#32).truncate 16) := by
  apply BitVec.eq_of_toNat_eq
  have hand3 (n : Nat) : n &&& 3 = n % 4 := Nat.and_two_pow_sub_one_eq_mod n 2
  have hp16 : 2 ^ 16 = 65536 := rfl
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, show (3#16 : BitVec 16).toNat = 3 from rfl,
    show (3#32 : BitVec 32).toNat = 3 from rfl, hand3, Nat.shiftRight_eq_div_pow, hp16]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reducePow]; omega)

private theorem trunc16_shr_and3_hi (d : BitVec 32) (s : Nat)
    (hs : s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8 ∨ s = 10 ∨ s = 12 ∨ s = 14) :
    ((((d >>> 16).truncate 16) >>> s) &&& 3#16) = ((((d >>> (16 + s)) &&& 3#32)).truncate 16) := by
  apply BitVec.eq_of_toNat_eq; have := d.isLt
  have hand3 (n : Nat) : n &&& 3 = n % 4 := Nat.and_two_pow_sub_one_eq_mod n 2
  have hp16 : 2 ^ 16 = 65536 := rfl
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, show (3#16 : BitVec 16).toNat = 3 from rfl,
    show (3#32 : BitVec 32).toNat = 3 from rfl, hand3, Nat.shiftRight_eq_div_pow, hp16]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.reduceAdd, Nat.reducePow]; omega)

theorem stageB2_rows_eq (x y : BitVec 128) :
    let m3 := 0x00030003000300030003000300030003#128
    let mfc := 0xff03ff03ff03ff03ff03ff03ff03ff03#128
    let m3c := 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128
    let m0c := 0xfff3fff3fff3fff3fff3fff3fff3fff3#128
    let sL := swarLo x y; let sH := swarHi x y
    simdSub8h (sL &&& m3) (simdUshr8h sL 2 &&& m3) = coeffRow x y 0 ∧
    simdSub8h (simdUshr8h sL 4 &&& m3) (simdUshr8h sL 6 &&& m3) = coeffRow x y 1 ∧
    simdSub8h (simdUshr8h sL 8 &&& mfc) (simdUshr8h sL 10 &&& m3c) = coeffRow x y 2 ∧
    simdSub8h (simdUshr8h sL 12 &&& m0c) (simdUshr8h sL 14) = coeffRow x y 3 ∧
    simdSub8h (sH &&& m3) (simdUshr8h sH 2 &&& m3) = coeffRow x y 4 ∧
    simdSub8h (simdUshr8h sH 4 &&& m3) (simdUshr8h sH 6 &&& m3) = coeffRow x y 5 ∧
    simdSub8h (simdUshr8h sH 8 &&& mfc) (simdUshr8h sH 10 &&& m3c) = coeffRow x y 6 ∧
    simdSub8h (simdUshr8h sH 12 &&& m0c) (simdUshr8h sH 14) = coeffRow x y 7 := by
  have hm3  : ∀ i : Fin 8, lane16 0x00030003000300030003000300030003#128 i = 3#16 := by decide
  have hmfc : ∀ i : Fin 8, lane16 0xff03ff03ff03ff03ff03ff03ff03ff03#128 i = 0xff03#16 := by decide
  have hm3c : ∀ i : Fin 8, lane16 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 i = 0xffc3#16 := by decide
  have hm0c : ∀ i : Fin 8, lane16 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 i = 0xfff3#16 := by decide
  have hlo0 (d : BitVec 32) : (d.truncate 16 &&& 3#16) = (d &&& 3#32).truncate 16 := by
    have h := trunc16_shr_and3_lo d 0 (by omega); simp only [BitVec.ushiftRight_zero] at h; exact h
  have hhi0 (d : BitVec 32) : ((d >>> 16).truncate 16 &&& 3#16) = ((d >>> 16) &&& 3#32).truncate 16 := by
    have h := trunc16_shr_and3_hi d 0 (by omega); simp only [BitVec.ushiftRight_zero, Nat.add_zero] at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply ext_lane16; intro w
    simp only [coeffRow, swarLo, swarHi, cbd2CoeffFromWord, lane16_simdSub8h, lane16_and,
      lane16_simdUshr8h, lane16_pack8x16, hm3, hmfc, hm3c, hm0c,
      bic16_ushr8, bic16_ushr10, bic16_ushr12,
      Fin.val_zero, Nat.mul_zero, Nat.zero_add, BitVec.ushiftRight_zero])
  · rw [hlo0, trunc16_shr_and3_lo _ 2 (by omega), ← setWidth16_sub32]
  · rw [trunc16_shr_and3_lo _ 4 (by omega), trunc16_shr_and3_lo _ 6 (by omega), ← setWidth16_sub32]; rfl
  · rw [trunc16_shr_and3_lo _ 8 (by omega), trunc16_shr_and3_lo _ 10 (by omega), ← setWidth16_sub32]; rfl
  · rw [nobic16_ushr14, trunc16_shr_and3_lo _ 12 (by omega), trunc16_shr_and3_lo _ 14 (by omega), ← setWidth16_sub32]; rfl
  · rw [hhi0, trunc16_shr_and3_hi _ 2 (by omega), ← setWidth16_sub32]; rfl
  · rw [trunc16_shr_and3_hi _ 4 (by omega), trunc16_shr_and3_hi _ 6 (by omega), ← setWidth16_sub32]; rfl
  · rw [trunc16_shr_and3_hi _ 8 (by omega), trunc16_shr_and3_hi _ 10 (by omega), ← setWidth16_sub32]; rfl
  · rw [nobic16_ushr14, trunc16_shr_and3_hi _ 12 (by omega), trunc16_shr_and3_hi _ 14 (by omega), ← setWidth16_sub32]; rfl

/-! ### Stage C (`8 × 8` `i16` Transpose & `PolyVec128` Bridge) -/

@[expose] def lane8Nat (v : BitVec 128) (n : Nat) : BitVec 8 := v.extractLsb' (8 * n) 8

@[expose] def tbl2Byte (t0 t1 : BitVec 128) (n : Nat) : BitVec 8 :=
  if n < 16 then lane8Nat t0 n
  else if n < 32 then lane8Nat t1 (n - 16)
  else 0#8

theorem lane16_simdTbl2_16b (t0 t1 vm : BitVec 128) (i : Fin 8) :
    lane16 (simdTbl2_16b t0 t1 vm) i =
      tbl2Byte t0 t1 (lane8 vm ⟨2 * i.val + 1, by omega⟩).toNat ++
        tbl2Byte t0 t1 (lane8 vm ⟨2 * i.val, by omega⟩).toNat := by
  have hbyte : ∀ k : Fin 16, lane8 (simdTbl2_16b t0 t1 vm) k = tbl2Byte t0 t1 (lane8 vm k).toNat := by
    intro k; dsimp only [simdTbl2_16b, tbl2Byte, lane8Nat]; rw [lane8_pack16x8]
    simp only [lane8]; split_ifs <;> rfl
  rw [← hbyte ⟨2 * i.val + 1, by omega⟩, ← hbyte ⟨2 * i.val, by omega⟩]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  by_cases h8 : b < 8
  · simp [h8]; congr 1; omega
  · simp [h8, show b - 8 < 8 by omega]; congr 1; omega

private theorem toNat_lane8 (v : BitVec 128) (k : Fin 16) :
    (lane8 v k).toNat = (v.toNat >>> (8 * k.val)) % 256 := by
  simp [lane8, BitVec.extractLsb']

theorem lane8_pair_eq_lane16 (v : BitVec 128) (m : Fin 8) :
    lane8Nat v (2 * m.val + 1) ++ lane8Nat v (2 * m.val) = lane16 v m := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane8Nat, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  by_cases h8 : b < 8
  · simp [h8]; congr 1; omega
  · simp [h8, show b - 8 < 8 by omega]; congr 1; omega

theorem lane16_simdIns32_lane32 (vd : BitVec 128) (dstIdx : Nat) (vn : BitVec 128)
    (srcIdx : Fin 4) (i : Fin 8) :
    lane16 (simdIns32 vd dstIdx (lane32 vn srcIdx)) i =
      if i.val / 2 = dstIdx then lane16 vn ⟨2 * srcIdx.val + i.val % 2, by omega⟩ else lane16 vd i := by
  rw [lane16_eq_of_lane32 (simdIns32 vd dstIdx (lane32 vn srcIdx)) i, lane32_simdIns32]
  by_cases h : i.val / 2 = dstIdx
  · simp only [h, ↓reduceIte]; rw [lane16_eq_of_lane32 vn ⟨2 * srcIdx.val + i.val % 2, by omega⟩]
    have hdiv : (⟨(2 * srcIdx.val + i.val % 2) / 2, by omega⟩ : Fin 4) = srcIdx := by ext; dsimp; omega
    simp [hdiv, show (2 * srcIdx.val + i.val % 2) % 2 = i.val % 2 by omega]
  · simp only [h, ↓reduceIte]; rw [lane16_eq_of_lane32 vd i]

private theorem lane16_eq_of_lane64 (v : BitVec 128) (i : Fin 8) :
    lane16 v i = (lane64 v ⟨i.val / 4, by omega⟩).extractLsb' (16 * (i.val % 4)) 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane64, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    show 16 * (i.val % 4) + b < 64 by omega]; congr 1; omega

theorem lane16_simdIns64_lane64 (vd : BitVec 128) (dstIdx : Nat) (vn : BitVec 128)
    (srcIdx : Fin 2) (i : Fin 8) :
    lane16 (simdIns64 vd dstIdx (lane64 vn srcIdx)) i =
      if i.val / 4 = dstIdx then lane16 vn ⟨4 * srcIdx.val + i.val % 4, by omega⟩ else lane16 vd i := by
  rw [lane16_eq_of_lane64 (simdIns64 vd dstIdx (lane64 vn srcIdx)) i, lane64_simdIns64]
  by_cases h : i.val / 4 = dstIdx
  · simp only [h, ↓reduceIte]; rw [lane16_eq_of_lane64 vn ⟨4 * srcIdx.val + i.val % 4, by omega⟩]
    have hdiv : (⟨(4 * srcIdx.val + i.val % 4) / 4, by omega⟩ : Fin 2) = srcIdx := by ext; dsimp; omega
    simp [hdiv, show (4 * srcIdx.val + i.val % 4) % 4 = i.val % 4 by omega]
  · simp only [h, ↓reduceIte]; rw [lane16_eq_of_lane64 vd i]

@[expose] def transposeRow (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 128) (w : Fin 8) : BitVec 128 :=
  pack8x16 fun j =>
    lane16 (match j.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7) w

theorem stageC_transpose_eq (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 128) :
    simdIns64 (simdIns32 (simdZip1_8h a0 a1) 1 (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe11100100fffefffefffefffe#128) 3
        (lane32 (simdTbl2_16b a6 a7 0x11100100fffefffefffefffefffefffe#128) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 0 ∧
    simdIns64 (simdIns32 (simdTrn2_8h a0 a1) 1 (lane32 (simdZip1_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe13120302fffefffefffefffe#128) 3
        (lane32 (simdTbl2_16b a6 a7 0x13120302fffefffefffefffefffefffe#128) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 1 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe15140504#128) 1 (lane32 (simdTrn1_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdZip1_8h a4 a5) 3
        (lane32 (simdTbl2_16b a6 a7 0x15140504fffefffefffefffefffefffe#128) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 2 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe17160706#128) 1 (lane32 (simdTrn2_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe17160706fffefffefffefffe#128) 3
        (lane32 (simdZip1_8h a6 a7) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 3 ∧
    simdIns64 (simdIns32 (simdZip2_8h a0 a1) 1 (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe19180908fffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTrn1_8h a4 a5) 3
        (lane32 (simdTbl2_16b a6 a7 0x19180908fffefffefffefffefffefffe#128) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 4 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1b1a0b0a#128) 1 (lane32 (simdZip2_8h a2 a3) 1)) 1
      (lane64 (simdIns32 (simdTrn2_8h a4 a5) 3
        (lane32 (simdTbl2_16b a6 a7 0x1b1a0b0afffefffefffefffefffefffe#128) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 5 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1d1c0d0c#128) 1
        (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe1d1c0d0cfffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdZip2_8h a4 a5) 3 (lane32 (simdTrn1_8h a6 a7) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 6 ∧
    simdIns64 (simdIns32 (simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1f1e0f0e#128) 1
        (lane32 (simdTbl2_16b a2 a3 0xfffefffefffefffe1f1e0f0efffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b a4 a5 0xfffefffe1f1e0f0efffefffefffefffe#128) 3
        (lane32 (simdZip2_8h a6 a7) 3)) 1) = transposeRow a0 a1 a2 a3 a4 a5 a6 a7 7 := by
  have hp0 (v : BitVec 128) : lane8Nat v 1  ++ lane8Nat v 0  = lane16 v 0 := lane8_pair_eq_lane16 v 0; have hp1 (v : BitVec 128) : lane8Nat v 3  ++ lane8Nat v 2  = lane16 v 1 := lane8_pair_eq_lane16 v 1
  have hp2 (v : BitVec 128) : lane8Nat v 5  ++ lane8Nat v 4  = lane16 v 2 := lane8_pair_eq_lane16 v 2; have hp3 (v : BitVec 128) : lane8Nat v 7  ++ lane8Nat v 6  = lane16 v 3 := lane8_pair_eq_lane16 v 3
  have hp4 (v : BitVec 128) : lane8Nat v 9  ++ lane8Nat v 8  = lane16 v 4 := lane8_pair_eq_lane16 v 4; have hp5 (v : BitVec 128) : lane8Nat v 11 ++ lane8Nat v 10 = lane16 v 5 := lane8_pair_eq_lane16 v 5
  have hp6 (v : BitVec 128) : lane8Nat v 13 ++ lane8Nat v 12 = lane16 v 6 := lane8_pair_eq_lane16 v 6; have hp7 (v : BitVec 128) : lane8Nat v 15 ++ lane8Nat v 14 = lane16 v 7 := lane8_pair_eq_lane16 v 7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply ext_lane16; intro j; induction j using fin8_cases <;>
      simp [lane16_simdIns64_lane64, lane16_simdIns32_lane32, lane16_simdTbl2_16b, tbl2Byte,
        toNat_lane8, transposeRow, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7])

private theorem hw32_eq_readU32LE (bs : List (BitVec 8)) (m : Nat) :
    word32OfBytesLE bs (4 * m) = readU32LE bs m := by
  dsimp only [word32OfBytesLE, readU32LE]
  have ha (idx : Nat) : bs.toArray.getD idx 0#8 = bs.getD idx 0#8 := by
    by_cases h : idx < bs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]
  rw [ha, ha, ha, ha]

private theorem lane32_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat) (k : Fin 4) :
    lane32 (word128OfBytesLE bs off) k = word32OfBytesLE bs (off + 4 * k.val) := by
  have hpack : word128OfBytesLE bs off = pack4x32 (fun i => word32OfBytesLE bs (off + 4 * i.val)) := by
    dsimp only [word128OfBytesLE, word64OfBytesLE, pack4x32]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    rw [show off + 8 + 4 = off + 4 * 3 by omega, show off + 8 = off + 4 * 2 by omega]
    let w0 := word32OfBytesLE bs off; let w1 := word32OfBytesLE bs (off + 4)
    let w2 := word32OfBytesLE bs (off + 4 * 2); let w3 := word32OfBytesLE bs (off + 4 * 3)
    show (w3 ++ w2) ++ (w1 ++ w0) = w3 ++ w2 ++ w1 ++ w0
    apply BitVec.eq_of_getLsbD_eq; intro b _hb; simp only [BitVec.getLsbD_append]
    split_ifs <;> first | omega | rfl
  rw [hpack, lane32_pack4x32]

theorem transposeRow_coeffRow_eq {bs : List (BitVec 8)} (_hbs : bs.length = 128)
    (iter half : Nat) (hiter : iter < 2) (hhalf : half < 2) (w : Fin 8) :
    let x := word128OfBytesLE bs (64 * iter + 32 * half)
    let y := word128OfBytesLE bs (64 * iter + 32 * half + 16)
    transposeRow
      (coeffRow x y 0) (coeffRow x y 1) (coeffRow x y 2) (coeffRow x y 3)
      (coeffRow x y 4) (coeffRow x y 5) (coeffRow x y 6) (coeffRow x y 7) w =
      PolyVec128 (neonCbd2Poly16 bs) ⟨16 * iter + 8 * half + w.val, by omega⟩ := by
  intro x y; apply ext_lane16; intro j; rw [lane16_polyVec128]
  have hidx : 8 * (16 * iter + 8 * half + w.val) + j.val < 256 := by omega
  have hget : (neonCbd2Poly16 bs).getD (8 * (16 * iter + 8 * half + w.val) + j.val) 0#16 =
      cbd2CoeffFromWord (readU32LE bs ((8 * (16 * iter + 8 * half + w.val) + j.val) / 8))
        ⟨(8 * (16 * iter + 8 * half + w.val) + j.val) % 8, by omega⟩ := by
    unfold neonCbd2Poly16; simp [Array.getD, hidx]
  rw [hget, show (8 * (16 * iter + 8 * half + w.val) + j.val) / 8 = 16 * iter + 8 * half + w.val by omega,
      show (⟨(8 * (16 * iter + 8 * half + w.val) + j.val) % 8, by omega⟩ : Fin 8) = j by ext; simp]
  have hrow : lane16 (transposeRow
      (coeffRow x y 0) (coeffRow x y 1) (coeffRow x y 2) (coeffRow x y 3)
      (coeffRow x y 4) (coeffRow x y 5) (coeffRow x y 6) (coeffRow x y 7) w) j =
      cbd2CoeffFromWord (uPairWord x y w) j := by
    induction j using fin8_cases <;> simp [transposeRow, coeffRow]
  rw [hrow]; apply congrArg (cbd2CoeffFromWord · j); rw [← hw32_eq_readU32LE]
  dsimp only [uPairWord, x, y]; split_ifs with hw4
  · rw [lane32_word128OfBytesLE _ _ ⟨w.val, hw4⟩]; exact congrArg (word32OfBytesLE bs) (by dsimp only; omega)
  · rw [lane32_word128OfBytesLE _ _ ⟨w.val - 4, by omega⟩]; exact congrArg (word32OfBytesLE bs) (by dsimp only; omega)

theorem sampleVecCbd2_3_getD {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    (sampleVecCbd2 3 coins 3).getD 0 zeroPoly = samplePolyCbd2 (shake256List 128 (coins ++ [3#8])) ∧
    (sampleVecCbd2 3 coins 3).getD 1 zeroPoly = samplePolyCbd2 (shake256List 128 (coins ++ [4#8])) ∧
    (sampleVecCbd2 3 coins 3).getD 2 zeroPoly = samplePolyCbd2 (shake256List 128 (coins ++ [5#8])) := by
  have htake : coins.take 32 = coins := by rw [← hcoins, List.take_length]
  unfold sampleVecCbd2; rw [htake]; refine ⟨?_, ?_, ?_⟩ <;> simp [Array.getD]

/-! ## 2. Shared Stack, Byte-Slice, `subAtom`, & Phase 3 Call Helpers -/

theorem sp_add_align16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (off : Nat) (hoff : off % 16 = 0 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hp64]; omega

theorem sp_off_bnd {sp : BitVec 64} (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 17000 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show sp.toNat + off < 2 ^ 64 by omega)]; omega

theorem sp_uninit_split (sp : BitVec 64) (m n k : Nat) (hnk : n + k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 m) (n + k) =
      (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗ ptsToUninit (sp + BitVec.ofNat 64 (m + n)) k) := by
  rw [ptsToUninit_add hnk, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by apply List.take_of_length_le; simp [hbs],
      List.take_append_drop]

theorem coins_pair_sp (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) dq coins =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE coins 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE coins 16))) := by
  conv => lhs; rw [← leBytes128_pair_32 hcoins, ptsTo_append (by simp)]
  simp only [Carbon.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem coins_msg33_sp (sp : BitVec 64) (off : Nat) {coins : List (BitVec 8)}
    (b : BitVec 8) (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE coins 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE coins 16)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (coins ++ [b]) := by
  conv => rhs; rw [ptsTo_append (by simp [hcoins])]
  rw [hcoins, BitVec.add_assoc, ← BitVec.ofNat_add, coins_pair_sp sp off .full hcoins]; sep_perm

theorem slicePair_sp (sp : BitVec 64) (off : Nat) (p0 p1 : BitVec 64)
    {msg0 msg1 : List (BitVec 8)} (hm0 : msg0.length = 33) (hm1 : msg1.length = 33) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 33#64) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 33#64)) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (keccakSlicePairBytes p0 msg0.length p1 msg1.length) := by
  rw [hm0, hm1]; unfold keccakSlicePairBytes
  have h64_len : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => Carbon.length_leBytes64 _
  rw [ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len])]
  simp only [List.length_append, h64_len, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm

theorem quad_64_bytes {bs : List (BitVec 8)} {off : Nat} (hbs : off + 64 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) ++ (leBytes128 (word128OfBytesLE bs (off + 16)) ++
    (leBytes128 (word128OfBytesLE bs (off + 32)) ++ leBytes128 (word128OfBytesLE bs (off + 48)))) =
      (bs.drop off).take 64 := by
  repeat rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop]; omega
  · intro idx h1 _h2
    simp only [List.length_append, List.length_take, List.length_drop] at h1
    simp only [List.getElem_append, List.length_take, List.length_drop]
    split_ifs <;> simp [List.getElem_take, List.getElem_drop] <;> congr 1 <;> omega

theorem oct_128_bytes {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    leBytes128 (word128OfBytesLE bs 0) ++ (leBytes128 (word128OfBytesLE bs 16) ++
    (leBytes128 (word128OfBytesLE bs 32) ++ (leBytes128 (word128OfBytesLE bs 48) ++
    (leBytes128 (word128OfBytesLE bs 64) ++ (leBytes128 (word128OfBytesLE bs 80) ++
    (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))))) = bs := by
  repeat rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  apply List.ext_getElem; · simp [hbs]
  intro idx h1 _h2
  simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, hbs] at h1 ⊢
  split_ifs <;> simp [List.getElem_take, List.getElem_drop] <;> congr 1 <;> omega

theorem oct_128_ptsTo (sp : BitVec 64) (off : Nat) (dq : Dfrac) {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    ptsTo (sp + BitVec.ofNat 64 off) dq bs =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) dq (leBytes128 (word128OfBytesLE bs 32)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 48)) dq (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) dq (leBytes128 (word128OfBytesLE bs 64)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 80)) dq (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) dq (leBytes128 (word128OfBytesLE bs 96)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 112)) dq (leBytes128 (word128OfBytesLE bs 112))) := by
  conv => lhs; rw [← oct_128_bytes hbs]
  repeat rw [ptsTo_append (by simp)]
  simp only [Carbon.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rw_sep_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact Entails.refl _)) hcont

theorem forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post)
    (hp : P ⊢ ptsTo addr .full bs ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (hp.trans (Entails.trans (Carbon.sepConj_mono_left _ (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ _))) hcont

theorem forget_zero8_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (off : Nat) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 off) 128 ∗ R) post)
    (hp : P ⊢
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 48)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 80)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 112)) .full (leBytes128 0#128)) ∗ R := by
      sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  have hz (k : Nat) (h : word128OfBytesLE (List.replicate 128 0#8) k = 0#128 := by decide) := h
  have ho := (oct_128_ptsTo sp off .full (bs := List.replicate 128 0#8) (by simp)).symm
  rw [hz 0, hz 16, hz 32, hz 48, hz 64, hz 80, hz 96, hz 112] at ho
  refine rw_sep_at ho ?_ hp
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 off) (bs := List.replicate 128 0#8) ?_
  simpa using hcont

theorem forget_polySlots128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (base : BitVec 64) (vecs : Fin 32 → BitVec 128) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit base 0x200 ∗ R) post)
    (hp : P ⊢ polySlots128 base .full vecs ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  refine rw_sep_at (polySlots128_eq_ptsTo base .full vecs) ?_ hp
  refine forget_ptsTo_at (addr := base) (bs := vecs128Bytes vecs) ?_
  simpa [vecs128Bytes_length] using hcont

private theorem bupd_ptsTo16_cons {addr : BitVec 64} {v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) : (ptsTo addr .full (leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 16 ∗ Q) := by
  have h1 : ptsTo addr .full (leBytes128 v) ⊢ |==> ptsToUninit addr 16 := by
    simpa [Carbon.length_leBytes128] using ptsTo_uninit_of_full addr (leBytes128 v)
  exact (Carbon.sepConj_mono h1 h).trans (bupd_sepConj _ _)

theorem forget_cbd2CstSlots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + 0x750#64) 0x160 ∗ R) post)
    (hp : P ⊢ cbd2CstSlots sp ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  have hcst : cbd2CstSlots sp ⊢ |==> ptsToUninit (sp + 0x750#64) 0x160 := by
    rw [cbd2CstSlots_eq_vecSlots sp, show (0x160 : Nat) = 16 * 22 from rfl,
        ptsToUninit_eq_uninitSlots16 sp 0x750 22 (by decide)]
    unfold cbd2CstVecSlots; dsimp only [uninitSlots16, Nat.reduceAdd]
    repeat refine bupd_ptsTo16_cons ?_
    rw [Carbon.sepConj_emp]
    simpa [Carbon.length_leBytes128] using
      ptsTo_uninit_of_full (sp + 0x8a0#64) (leBytes128 0x11100100fffefffefffefffefffefffe#128)
  exact Reaches.bupd_left
    (hp.trans (Entails.trans (Carbon.sepConj_mono_left _ hcst) (bupd_frame_r _ _))) hcont

@[expose] def p3RegionBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x4bfc 0x1050

set_option maxRecDepth 262144 in
private theorem p3RegionBytes_eq : p3RegionBytes = (encapsulate1SerializedAtom.bytes.drop 0x4bfc).take 0x1050 := rfl

set_option maxRecDepth 262144 in
private theorem parent_ser_len : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private theorem p3_slice_eq {start sub len : Nat} {bs : List (BitVec 8)}
    (hstart : 0x4bfc + sub = start) (hbnd : sub + len ≤ 0x1050)
    (hbs : bs = (p3RegionBytes.drop sub).take len) :
    bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by
  subst hstart; rw [hbs, p3RegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

theorem p3_word32_eq {off : Nat} (hbnd : off - 0x4bfc + 4 ≤ 0x1050) (hge : 0x4bfc ≤ off) :
    word32OfBytesLE encapsulate1SerializedAtom.bytes off =
      word32OfBytesLE p3RegionBytes (off - 0x4bfc) := by
  have htake := p3_slice_eq (start := off) (sub := off - 0x4bfc) (by omega) hbnd
    (bs := (p3RegionBytes.drop (off - 0x4bfc)).take 4) rfl
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw encapsulate1SerializedAtom.bytes off, ← htake, ← hw p3RegionBytes (off - 0x4bfc)]

theorem enter_ser_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {P : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hctx : P ⊢ Encaps1LoadedCtx pl ∗ P := by sep_frame)
    (hge : 0x4bfc ≤ start := by decide) (hbnd : start - 0x4bfc + len ≤ 0x1050 := by decide)
    (hbs : bs = (p3RegionBytes.drop (start - 0x4bfc)).take len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hrel : encapsulate1SerializedAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) P post := by
  have htot : start + len ≤ encapsulate1SerializedAtom.bytes.length := by have := parent_ser_len; omega
  have hsub' : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) :=
    codeAtomLoaded_subslice_noRelocs (p3_slice_eq (by omega) hbnd hbs) hlen4 hstart4 (by decide) htot hrel
  exact Reaches.mono_pre (hctx.trans (Carbon.sepConj_mono_left P ((ctx_ser pl).trans hsub'))) hsub

theorem exit_ser_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff) R post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ R) post := by
  have hpc :
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]; exact Reaches.mono_pre (Carbon.sepConj_elim_right _ _) hcont

theorem k136_1f_target_eq (pl : LinkPlacement) :
    pl.atomAddr keccak2_136_1fAtom.id = pl.targetBase (.atom keccak2_136_1fAtom.id 0) :=
  (BitVec.add_zero _).symm

theorem step_p3_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (off : Nat) {tgt : TargetRef} {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30) (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hven : pl.veneerAt encapsulate1SerializedAtom.id off = none)
    (hok : AbiCallOk onExit (pl.targetBase tgt) (Encaps1LoadedCtx pl) spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) post)
    (hrel : relocSiteAt encapsulate1SerializedAtom.relocs off =
      some { offset := off, kind := .call26, target := tgt, addend := 0 } := by decide)
    (hndef : pl.isUndefWeakTarget tgt = false := by rfl)
    (hge : 0x4bfc ≤ off := by decide) (hbnd : off - 0x4bfc + 4 ≤ 0x1050 := by decide)
    (hw : word32OfBytesLE p3RegionBytes (off - 0x4bfc) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R := by
      sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) P post := by
  have hw0 : word32OfBytesLE encapsulate1SerializedAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
    rw [p3_word32_eq hbnd hge]; exact hw
  rw [← LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven] at hok
  refine Reaches.mono_pre hpre (step_atom_call26_frameX30 hx30 (ctx_ser pl)
    hrel rfl rfl hndef hw0 (by decide) hsp hcap hok fun rb' hcs => ?_)
  rw [show (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) + 4#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact hcont rb' hcs

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
