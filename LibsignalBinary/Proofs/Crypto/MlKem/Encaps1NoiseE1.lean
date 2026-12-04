/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `encapsulate1` Phase 3a: `e1[0..2]` PRF & NEON `cbd2` Loop (`Encaps1NoiseE1`)

Proves offsets `+0x4bfc .. +0x54ac` of `encapsulate1SerializedAtom` (`memset`, `SHAKE-256` PRF
for `coins || [3..5]`, and 3-iteration NEON `cbd2` sampling of `e1[0..2]`), exporting reusable
`cbd2` stage bundles, Phase 3 `bl` wrappers, and `step_ser_e1` for `Encaps1NoiseE2`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE1

open Arm64 (leBytes128 word32OfBytesLE word128OfBytesLE simdDeinterleaveReg)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp MachineRegs SimdRegs Entails Reaches AbiCallOk CalleeSavedPreserved StackBelow
  subPState regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX30 memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 zeroPoly sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 ext_lane32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdTbl16b simdZip1_8h simdZip2_8h simdTrn1_8h simdTrn2_8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_memset ctx_keccak cbd2CstSlots
  vecSlotsFrom polySlots128 uninitSlots16 ptsToUninit_eq_uninitSlots16)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30 keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl simdShl4s simdTbl2_16b lane32_simdShl4s)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  cbd2CstVecSlots cbd2CstSlots_eq_vecSlots decodeSimd_q128_0 decodeSimd_q128_step decodeSimd_q128_single
  lane32_orr lane32_tbl_deint_off60 lane32_tbl_deint_off50 lane32_tbl_deint_off40 lane32_tbl_deint_off30
  reassemble_lane32 coeffRow stageB1_swar_eq stageB2_rows_eq transposeRow stageC_transpose_eq
  transposeRow_coeffRow_eq sampleVecCbd2_3_getD sp_add_align16 sp_off_bnd sp_uninit_split coins_pair_sp
  coins_msg33_sp slicePair_sp quad_64_bytes oct_128_ptsTo rw_sep_at forget_ptsTo_at forget_zero8_sp
  forget_polySlots128 p3RegionBytes enter_ser_subAtom exit_ser_subAtom k136_1f_target_eq step_p3_call)

/-! ## 1. Reusable `cbd2` Stage Bundles, Slot Combinators, & Phase 3 `bl` Wrappers -/

theorem stageA_reassemble_eq (u0 u1 u2 u3 : BitVec 128) :
    let d0 := simdDeinterleaveReg true 0#2 4 0 u0 u1 u2 u3
    let d1 := simdDeinterleaveReg true 0#2 4 1 u0 u1 u2 u3
    let d2 := simdDeinterleaveReg true 0#2 4 2 u0 u1 u2 u3
    let d3 := simdDeinterleaveReg true 0#2 4 3 u0 u1 u2 u3
    let m60 := 0xffffff03ffffff02ffffff01ffffff00#128; let m50 := 0xffffff07ffffff06ffffff05ffffff04#128
    let m40 := 0xffffff0bffffff0affffff09ffffff08#128; let m30 := 0xffffff0fffffff0effffff0dffffff0c#128
    ((simdShl4s (simdTbl16b d1 m60) 8 ||| simdTbl16b d0 m60) |||
      (simdShl4s (simdTbl16b d2 m60) 16 ||| simdShl4s (simdTbl16b d3 m60) 24)) = u0 ∧
    ((simdShl4s (simdTbl16b d1 m50) 8 ||| simdTbl16b d0 m50) |||
      (simdShl4s (simdTbl16b d2 m50) 16 ||| simdShl4s (simdTbl16b d3 m50) 24)) = u1 ∧
    ((simdShl4s (simdTbl16b d1 m40) 8 ||| simdTbl16b d0 m40) |||
      (simdShl4s (simdTbl16b d2 m40) 16 ||| simdShl4s (simdTbl16b d3 m40) 24)) = u2 ∧
    ((simdShl4s (simdTbl16b d1 m30) 8 ||| simdTbl16b d0 m30) |||
      (simdShl4s (simdTbl16b d2 m30) 16 ||| simdShl4s (simdTbl16b d3 m30) 24)) = u3 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · apply ext_lane32; intro w; simp only [lane32_orr, lane32_simdShl4s]
    rw [lane32_tbl_deint_off60 1 u0 u1 u2 u3 w, lane32_tbl_deint_off60 0 u0 u1 u2 u3 w, lane32_tbl_deint_off60 2 u0 u1 u2 u3 w, lane32_tbl_deint_off60 3 u0 u1 u2 u3 w]
    exact reassemble_lane32 u0 w
  · apply ext_lane32; intro w; simp only [lane32_orr, lane32_simdShl4s]
    rw [lane32_tbl_deint_off50 1 u0 u1 u2 u3 w, lane32_tbl_deint_off50 0 u0 u1 u2 u3 w, lane32_tbl_deint_off50 2 u0 u1 u2 u3 w, lane32_tbl_deint_off50 3 u0 u1 u2 u3 w]
    exact reassemble_lane32 u1 w
  · apply ext_lane32; intro w; simp only [lane32_orr, lane32_simdShl4s]
    rw [lane32_tbl_deint_off40 1 u0 u1 u2 u3 w, lane32_tbl_deint_off40 0 u0 u1 u2 u3 w, lane32_tbl_deint_off40 2 u0 u1 u2 u3 w, lane32_tbl_deint_off40 3 u0 u1 u2 u3 w]
    exact reassemble_lane32 u2 w
  · apply ext_lane32; intro w; simp only [lane32_orr, lane32_simdShl4s]
    rw [lane32_tbl_deint_off30 1 u0 u1 u2 u3 w, lane32_tbl_deint_off30 0 u0 u1 u2 u3 w, lane32_tbl_deint_off30 2 u0 u1 u2 u3 w, lane32_tbl_deint_off30 3 u0 u1 u2 u3 w]
    exact reassemble_lane32 u3 w

@[expose] def cbd2CstAB (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x750#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128)

@[expose] def cbd2CstC (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x760#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗ ptsTo (sp + 0x830#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

theorem cbd2CstVecSlots_split (sp : BitVec 64) :
    cbd2CstVecSlots sp =
      (cbd2CstAB sp ∗ ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗ cbd2CstC sp) := by
  unfold cbd2CstVecSlots cbd2CstAB cbd2CstC; sep_perm

@[expose] def cbd2MidSimd (s : SimdRegs)
    (a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 128) : SimdRegs :=
  { s with
    v0 := 0xfffefffefffefffe11100100fffefffe#128, v1 := simdTrn2_8h a0 a1
    v2 := simdTbl2_16b a2 a3 0xfffefffefffefffe1d1c0d0cfffefffe#128, v3 := simdTrn1_8h a2 a3
    v5 := 0xfffefffefffefffefffefffe1b1a0b0a#128, v6 := 0xfffefffefffefffe1d1c0d0cfffefffe#128
    v7 := simdTbl2_16b a0 a1 0xfffefffefffefffefffefffe1b1a0b0a#128, v8 := simdZip2_8h a2 a3
    v11 := a2, v12 := a3, v13 := b4, v14 := b5, v16 := b0, v17 := b1, v20 := b2, v21 := b3
    v23 := simdZip1_8h b0 b1, v24 := simdTbl2_16b b4 b5 0xfffefffe11100100fffefffefffefffe#128
    v25 := b6, v26 := b7, v27 := 0x15140504fffefffefffefffefffefffe#128
    v28 := 0x1b1a0b0afffefffefffefffefffefffe#128, v29 := a0, v30 := a1
    v31 := 0xfffefffe1f1e0f0efffefffefffefffe#128 }

@[expose] def cbd2MidSlots (sp : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 128) : SepProp :=
  ptsTo (sp + 0x6d0#64) .full (leBytes128 a6 ++ leBytes128 a7) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 a4 ++ leBytes128 a5) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (simdZip1_8h a2 a3)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (simdTbl2_16b a2 a3 0xfffefffefffefffe11100100fffefffe#128)) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (simdZip1_8h a0 a1))

@[expose] def uninitPairs32 (base : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | p + 1 => ptsToUninit (base + BitVec.ofNat 64 startOff) 32 ∗ uninitPairs32 base (startOff + 32) p

theorem ptsToUninit_eq_uninitPairs32 (base : BitVec 64) (startOff p : Nat)
    (hbnd : startOff + 32 * p ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 startOff) (32 * p) = uninitPairs32 base startOff p := by
  induction p generalizing startOff with
  | zero => simp [uninitPairs32]
  | succ m ih =>
    rw [show 32 * (m + 1) = 32 + 32 * m by omega, ptsToUninit_add (by omega),
        BitVec.add_assoc, ← BitVec.ofNat_add, ih (startOff + 32) (by omega)]; rfl

@[expose] def pairSlotsFrom (base : BitVec 64) (vecs : Fin 32 → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | p + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full
      (leBytes128 (vecs ⟨(2 * k) % 32, Nat.mod_lt _ (by decide)⟩) ++
       leBytes128 (vecs ⟨(2 * k + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    pairSlotsFrom base vecs (startOff + 32) (k + 1) p

theorem pairSlotsFrom_eq_vecSlotsFrom (base : BitVec 64) (vecs : Fin 32 → BitVec 128)
    (startOff k p : Nat) (hkp : 2 * (k + p) ≤ 32 := by decide) :
    pairSlotsFrom base vecs startOff k p = vecSlotsFrom base .full vecs startOff (2 * k) (2 * p) := by
  induction p generalizing startOff k with
  | zero => simp [pairSlotsFrom, vecSlotsFrom]
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; dsimp only [pairSlotsFrom, vecSlotsFrom]
    rw [ptsTo_append (by simp), Carbon.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add,
        ih (startOff + 32) (k + 1) (by omega), show startOff + 16 + 16 = startOff + 32 by omega,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; sep_perm

theorem vecSlotsFrom_split_16_16 (base : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    (vecSlotsFrom base .full vecs 0 0 16 ∗ vecSlotsFrom base .full vecs 256 16 16) =
      polySlots128 base .full vecs := by
  unfold polySlots128; dsimp only [vecSlotsFrom, Nat.reduceAdd]; sep_perm

theorem decode_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have h := decodeSimd_q128_step a (leBytes128 b) 0
  rw [Nat.add_zero, decodeSimd_q128_single] at h; exact h

theorem forget_ptsTo16_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {v : BitVec 128} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr 16 ∗ R) post)
    (hp : P ⊢ ptsTo addr .full (leBytes128 v) ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine forget_ptsTo_at (addr := addr) (bs := leBytes128 v) ?_ hp
  simpa [Carbon.length_leBytes128] using hcont

theorem forget_ptsTo32_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {a b : BitVec 128} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr 32 ∗ R) post)
    (hp : P ⊢ ptsTo addr .full (leBytes128 a ++ leBytes128 b) ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine forget_ptsTo_at (addr := addr) (bs := leBytes128 a ++ leBytes128 b) ?_ hp
  simpa [List.length_append, Carbon.length_leBytes128] using hcont

theorem split_cbd2_scratch (sp : BitVec 64) :
    ptsToUninit (sp + 0x500#64) 0x250 =
      (ptsToUninit (sp + 0x500#64) 0xc0 ∗ uninitSlots16 sp 0x5c0 17 ∗
       ptsToUninit (sp + 0x6d0#64) 32 ∗ ptsToUninit (sp + 0x6f0#64) 32 ∗
       ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗
       ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16) := by
  rw [sp_uninit_split sp 0x500 0xc0 0x190, sp_uninit_split sp 0x5c0 272 0x80,
      ptsToUninit_eq_uninitSlots16 sp 0x5c0 17 (by decide), sp_uninit_split sp 0x6d0 32 0x60,
      sp_uninit_split sp 0x6f0 32 0x40, sp_uninit_split sp 0x710 16 0x30,
      sp_uninit_split sp 0x720 16 0x20, sp_uninit_split sp 0x730 16 16]

theorem cbd2_fold_out (outBase : BitVec 64) (vecs : Fin 32 → BitVec 128) (iter : Nat) (hiter : iter < 2) :
    (ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter))) .full (leBytes128 (vecs ⟨16 * iter + 0, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 1, by omega⟩)) ∗
     ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter)) + 0x20#64) .full (leBytes128 (vecs ⟨16 * iter + 2, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 3, by omega⟩)) ∗
     ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter)) + 0x40#64) .full (leBytes128 (vecs ⟨16 * iter + 4, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 5, by omega⟩)) ∗
     ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter)) + 0x60#64) .full (leBytes128 (vecs ⟨16 * iter + 6, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 7, by omega⟩)) ∗
     ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter)) + 0x80#64) .full (leBytes128 (vecs ⟨16 * iter + 8 + 0, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 8 + 1, by omega⟩)) ∗
     ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter)) + 0xa0#64) .full (leBytes128 (vecs ⟨16 * iter + 8 + 2, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 8 + 3, by omega⟩)) ∗
     ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter)) + 0xc0#64) .full (leBytes128 (vecs ⟨16 * iter + 8 + 4, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 8 + 5, by omega⟩)) ∗
     ptsTo (Add.add outBase (BitVec.ofNat 64 (256 * iter)) + 0xe0#64) .full (leBytes128 (vecs ⟨16 * iter + 8 + 6, by omega⟩) ++ leBytes128 (vecs ⟨16 * iter + 8 + 7, by omega⟩))) =
    vecSlotsFrom outBase .full vecs (256 * iter) (16 * iter) 16 := by
  have hadd : Add.add outBase (BitVec.ofNat 64 (256 * iter)) = outBase + BitVec.ofNat 64 (256 * iter) := rfl
  rw [hadd]
  rcases iter with _ | _ | iter <;> try omega
  · rw [← pairSlotsFrom_eq_vecSlotsFrom outBase vecs 0 0 8 (by decide)]
    dsimp only [pairSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add, BitVec.ofNat_eq_ofNat]
    simp only [BitVec.add_assoc, BitVec.zero_add]; sep_perm
  · dsimp only [Nat.reduceMul, Nat.reduceAdd]
    have hp := pairSlotsFrom_eq_vecSlotsFrom outBase vecs 256 8 8 (by decide)
    dsimp only [Nat.reduceMul] at hp; rw [← hp]
    dsimp only [pairSlotsFrom, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm

theorem hbs_split_64_64 (inPtr : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    ptsTo inPtr .full bs =
      (ptsTo inPtr .full (leBytes128 (word128OfBytesLE bs 0) ++ (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)))) ∗
       ptsTo (inPtr + 64#64) .full (leBytes128 (word128OfBytesLE bs 64) ++ (leBytes128 (word128OfBytesLE bs 80) ++
          (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))) := by
  conv => lhs; rw [← List.take_append_drop 64 bs]
  have ht : bs.take 64 = (bs.drop 0).take 64 := rfl
  have hd : bs.drop 64 = (bs.drop 64).take 64 := (List.take_of_length_le (by simp [hbs])).symm
  rw [ptsTo_append (by simp [hbs]), show (bs.take 64).length = 64 by simp [hbs],
      ht, ← quad_64_bytes (by omega), hd, ← quad_64_bytes (by omega)]

theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R1 : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hp : P ⊢ regsOwn r ∗ R1) (hc : let rb' := r; Reaches onExit pc (regsOwn rb' ∗ R1) post) :
    Reaches onExit pc P post := Reaches.mono_pre hp hc

theorem step_p3_memset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs) {sp dst : BitVec 64} {cap len off : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt encapsulate1SerializedAtom.id off = none)
    (hsp : sp.toNat % 16 = 0) (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ ptsToUninit dst len ∗ R := by
      sep_cancel; exact Entails.refl _)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ R) post)
    (hrel : relocSiteAt encapsulate1SerializedAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 } := by decide)
    (hge : 0x4bfc ≤ off := by decide) (hbnd : off - 0x4bfc + 4 ≤ 0x1050 := by decide)
    (hw : word32OfBytesLE p3RegionBytes (off - 0x4bfc) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hsp_eq : rb.sp = sp := by rfl) (hx0 : rb.x0 = dst := by rfl)
    (hx1 : rb.x1.truncate 8 = 0#8 := by rfl) (hx2 : rb.x2.toNat = len := by rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) P post := by
  refine step_p3_call off (rb := rb) (cap := cap) (R := R) memsetUninitSpec_frameX30
    (by rw [hsp_eq]; exact hsp) (Nat.zero_le cap) hven
    (AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok hpl.sym_memset)) (fun rb' hcs => ?_) hrel rfl hge hbnd hw ?_
  · dsimp only [memsetUninitSpec]; rw [hsp_eq, hx0, hx1, hx2]
    exact Reaches.mono_pre
      (P' := ⌜rb'.x0 = dst⌝ ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ R))
      (by sep_frame) (Reaches.pure_left fun _ => hcont rb' hcs)
  · refine hpre.trans ?_; rw [← hsp_eq, ← hx0, ← hx2]; dsimp only [memsetUninitSpec]
    have hp : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 := by rw [hx0, hx2]; exact hdst_bnd
    sep_frame

/-! ## 2. `e1` NEON `cbd2` Inner Loop (`+0x4e94 .. +0x53d8`) -/

private def e1Cbd2Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4e94 0x544
private def e1Cbd2SubAtom : CodeAtom := subAtom 301 e1Cbd2Bytes

private theorem step_e1_cbd2_ab {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {sp inPtr : BitVec 64} (u0 u1 u2 u3 : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrb_sp : rb.sp = sp) (hrb_x12 : rb.x12 = inPtr)
    (hcont : ∀ rbM : MachineRegs,
      rbM.sp = sp → rbM.x11 = rb.x11 → rbM.x12 = inPtr + 64#64 →
      rbM.x14 = sp + 0x6d0#64 → rbM.x20 = rb.x20 →
      rbM.x8 = rb.x8 → rbM.x9 = rb.x9 → rbM.x10 = rb.x10 →
      rbM.x19 = rb.x19 → rbM.x26 = rb.x26 → rbM.x29 = rb.x29 →
      Reaches onExit (plSub.atomAddr e1Cbd2SubAtom.id + 0x2a0#64)
        (CodeAtomLoaded e1Cbd2SubAtom plSub ∗
          regsOwn { rbM with simd := (cbd2MidSimd rbM.simd
            (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
            (coeffRow u2 u3 0) (coeffRow u2 u3 1) (coeffRow u2 u3 2) (coeffRow u2 u3 3)
            (coeffRow u2 u3 4) (coeffRow u2 u3 5) (coeffRow u2 u3 6) (coeffRow u2 u3 7)) } ∗
          ptsTo inPtr .full (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
          cbd2MidSlots sp
            (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
            (coeffRow u0 u1 4) (coeffRow u0 u1 5) (coeffRow u0 u1 6) (coeffRow u0 u1 7) ∗
          cbd2CstAB sp ∗
          ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1Cbd2SubAtom.id)
      (CodeAtomLoaded e1Cbd2SubAtom plSub ∗ regsOwn rb ∗
        ptsTo inPtr .full (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
        ptsToUninit (sp + 0x6d0#64) 32 ∗ ptsToUninit (sp + 0x6f0#64) 32 ∗
        ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
        cbd2CstAB sp ∗
        ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗ R) post := by
  rw [show rb = { rb with sp := sp, x12 := inPtr } by cases rb; simp_all]
  dsimp only [cbd2CstAB]
  ntt768_chunk_steps (latch := false) to 0xc4
  have hc2 : word128OfBytesLE (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) 32 = u2 := by
    change Carbon.decodeSimdSizedPure .Q128 _ (16 + (16 + 0)) = _
    rw [decodeSimd_q128_step, decodeSimd_q128_step, decodeSimd_q128_0]
  have hc3 : word128OfBytesLE (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) 48 = u3 := by
    change Carbon.decodeSimdSizedPure .Q128 _ (16 + (16 + 16)) = _
    rw [decodeSimd_q128_step, decodeSimd_q128_step]; exact decode_pair_16 u2 u3
  have ⟨hA0, hA1, hA2, hA3⟩ := stageA_reassemble_eq u0 u1 u2 u3
  simp only [hc2, hc3, hA0, hA1, hA2, hA3]
  ntt768_chunk_steps (latch := false) to 0x124
  have ⟨hB1a0, hB1a1, hB1a2⟩ := stageB1_swar_eq u0 u1
  have ⟨hB1b0, hB1b1, hB1b2⟩ := stageB1_swar_eq u2 u3
  simp only [hB1a0, hB1a1, hB1a2, hB1b0, hB1b1, hB1b2]
  ntt768_chunk_steps (latch := false) to 0x2a0
  have ⟨ra0, ra1, ra2, ra3, ra4, ra5, ra6, ra7⟩ := stageB2_rows_eq u0 u1
  have ⟨rb0, rb1, rb2, rb3, rb4, rb5, rb6, rb7⟩ := stageB2_rows_eq u2 u3
  simp only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, ra7, rb0, rb1, rb2, rb3, rb4, rb5, rb6, rb7]
  have hx14 : Add.add sp 1744#64 = sp + 0x6d0#64 := rfl
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rbOut
  refine Reaches.mono_pre ?_ (hcont rbOut rfl rfl rfl hx14 rfl rfl rfl rfl rfl rfl rfl)
  dsimp only [cbd2MidSimd, cbd2MidSlots, cbd2CstAB]; sep_frame

private theorem step_e1_cbd2_c {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {sp outBase off : BitVec 64} {bs : List (BitVec 8)} {iter : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hout : outBase.toNat % 16 = 0)
    (hbs : bs.length = 128) (hiter : iter < 2)
    (hoff : off = BitVec.ofNat 64 (256 * iter))
    (hrb_sp : rb.sp = sp) (hrb_x11 : rb.x11 = off)
    (hrb_x14 : rb.x14 = sp + 0x6d0#64) (hrb_x20 : rb.x20 = outBase)
    (hcont : ∀ rbC : MachineRegs,
      rbC.sp = sp → rbC.x11 = BitVec.ofNat 64 (256 * iter) + 0x100#64 →
      rbC.x12 = rb.x12 → rbC.x20 = outBase →
      rbC.x8 = rb.x8 → rbC.x9 = rb.x9 → rbC.x10 = rb.x10 →
      rbC.x19 = rb.x19 → rbC.x26 = rb.x26 → rbC.x29 = rb.x29 →
      rbC.pstate = subPState (BitVec.ofNat 64 (256 * iter) + 0x100#64) 0x200#64 →
      Reaches onExit (plSub.atomAddr e1Cbd2SubAtom.id + 0x540#64)
        (CodeAtomLoaded e1Cbd2SubAtom plSub ∗ regsOwn rbC ∗
          uninitSlots16 sp 0x5c0 17 ∗
          ptsToUninit (sp + 0x6d0#64) 32 ∗ ptsToUninit (sp + 0x6f0#64) 32 ∗
          ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗
          ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
          vecSlotsFrom outBase .full (PolyVec128 (neonCbd2Poly16 bs)) (256 * iter) (16 * iter) 16 ∗
          ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗
          cbd2CstC sp ∗ R) post) :
    let u0 := word128OfBytesLE bs (64 * iter)
    let u1 := word128OfBytesLE bs (64 * iter + 16)
    let u2 := word128OfBytesLE bs (64 * iter + 32)
    let u3 := word128OfBytesLE bs (64 * iter + 48)
    Reaches onExit (plSub.atomAddr e1Cbd2SubAtom.id + 0x2a0#64)
      (CodeAtomLoaded e1Cbd2SubAtom plSub ∗
        regsOwn { rb with simd := (cbd2MidSimd rb.simd
          (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
          (coeffRow u2 u3 0) (coeffRow u2 u3 1) (coeffRow u2 u3 2) (coeffRow u2 u3 3)
          (coeffRow u2 u3 4) (coeffRow u2 u3 5) (coeffRow u2 u3 6) (coeffRow u2 u3 7)) } ∗
        uninitSlots16 sp 0x5c0 17 ∗
        cbd2MidSlots sp
          (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
          (coeffRow u0 u1 4) (coeffRow u0 u1 5) (coeffRow u0 u1 6) (coeffRow u0 u1 7) ∗
        ptsToUninit (sp + 0x710#64) 16 ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (256 * iter)) 256 ∗
        ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗
        cbd2CstC sp ∗ R) post := by
  intro u0 u1 u2 u3; subst hoff
  rw [show rb = { rb with
          sp := sp, x11 := BitVec.ofNat 64 (256 * iter), x14 := sp + 0x6d0#64, x20 := outBase }
        by cases rb; simp_all]
  rw [show ptsToUninit (outBase + BitVec.ofNat 64 (256 * iter)) 256 =
        uninitPairs32 (Add.add outBase (BitVec.ofNat 64 (256 * iter))) 0 8 from by
        have h0 := (BitVec.add_zero (Add.add outBase (BitVec.ofNat 64 (256 * iter)))).symm
        change ptsToUninit (Add.add outBase (BitVec.ofNat 64 (256 * iter))) (32 * 8) = _
        conv => lhs; rw [h0]
        exact ptsToUninit_eq_uninitPairs32 _ 0 8]
  have hmod13 : (outBase + BitVec.ofNat 64 (256 * iter)).toNat % 16 = 0 :=
    sp_add_align16 hout (256 * iter) (by omega)
  dsimp only [cbd2MidSimd, cbd2MidSlots, cbd2CstC, uninitSlots16, uninitPairs32, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [BitVec.add_zero]
  ntt768_chunk_steps (latch := false) to 0x404
  ntt768_chunk_steps (latch := false) to 0x540
  have ⟨ca0, ca1, ca2, ca3, ca4, ca5, ca6, ca7⟩ :=
    stageC_transpose_eq (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
      (coeffRow u0 u1 4) (coeffRow u0 u1 5) (coeffRow u0 u1 6) (coeffRow u0 u1 7)
  have ⟨cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7⟩ :=
    stageC_transpose_eq (coeffRow u2 u3 0) (coeffRow u2 u3 1) (coeffRow u2 u3 2) (coeffRow u2 u3 3)
      (coeffRow u2 u3 4) (coeffRow u2 u3 5) (coeffRow u2 u3 6) (coeffRow u2 u3 7)
  simp only [ca0, ca1, ca2, ca3, ca4, ca5, ca6, ca7, cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]
  have ta (w : Fin 8) : transposeRow
      (coeffRow u0 u1 0) (coeffRow u0 u1 1) (coeffRow u0 u1 2) (coeffRow u0 u1 3)
      (coeffRow u0 u1 4) (coeffRow u0 u1 5) (coeffRow u0 u1 6) (coeffRow u0 u1 7) w =
      PolyVec128 (neonCbd2Poly16 bs) ⟨16 * iter + w.val, by omega⟩ := by
    simpa [u0, u1, Nat.mul_zero, Nat.add_zero] using transposeRow_coeffRow_eq hbs iter 0 hiter (by decide) w
  have tb (w : Fin 8) : transposeRow
      (coeffRow u2 u3 0) (coeffRow u2 u3 1) (coeffRow u2 u3 2) (coeffRow u2 u3 3)
      (coeffRow u2 u3 4) (coeffRow u2 u3 5) (coeffRow u2 u3 6) (coeffRow u2 u3 7) w =
      PolyVec128 (neonCbd2Poly16 bs) ⟨16 * iter + 8 + w.val, by omega⟩ := by
    simpa [u2, u3, Nat.mul_one, Nat.add_assoc] using transposeRow_coeffRow_eq hbs iter 1 hiter (by decide) w
  simp only [ta 0, ta 1, ta 2, ta 3, ta 4, ta 5, ta 6, ta 7, tb 0, tb 1, tb 2, tb 3, tb 4, tb 5, tb 6, tb 7]
  refine rw_sep_at (cbd2_fold_out outBase (PolyVec128 (neonCbd2Poly16 bs)) iter hiter) ?_
  refine forget_ptsTo16_at (sp + 0x5c0#64) ?_; refine forget_ptsTo16_at (sp + 0x5d0#64) ?_; refine forget_ptsTo16_at (sp + 0x5e0#64) ?_
  refine forget_ptsTo16_at (sp + 0x5f0#64) ?_; refine forget_ptsTo16_at (sp + 0x600#64) ?_; refine forget_ptsTo16_at (sp + 0x610#64) ?_
  refine forget_ptsTo16_at (sp + 0x620#64) ?_; refine forget_ptsTo16_at (sp + 0x630#64) ?_; refine forget_ptsTo16_at (sp + 0x640#64) ?_
  refine forget_ptsTo16_at (sp + 0x650#64) ?_; refine forget_ptsTo16_at (sp + 0x660#64) ?_; refine forget_ptsTo16_at (sp + 0x670#64) ?_
  refine forget_ptsTo16_at (sp + 0x680#64) ?_; refine forget_ptsTo16_at (sp + 0x690#64) ?_; refine forget_ptsTo16_at (sp + 0x6a0#64) ?_
  refine forget_ptsTo16_at (sp + 0x6b0#64) ?_; refine forget_ptsTo16_at (sp + 0x6c0#64) ?_; refine forget_ptsTo32_at (sp + 0x6d0#64) ?_
  refine forget_ptsTo32_at (sp + 0x6f0#64) ?_; refine forget_ptsTo16_at (sp + 0x710#64) ?_; refine forget_ptsTo16_at (sp + 0x720#64) ?_
  refine forget_ptsTo16_at (sp + 0x730#64) ?_; refine forget_ptsTo16_at (sp + 0x740#64) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rbOut
  refine Reaches.mono_pre ?_ (hcont rbOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  dsimp only [uninitSlots16, cbd2CstC, Nat.reduceAdd]; sep_frame

private theorem step_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hbs : bs.length = 128)
    (hrb_sp : rb.sp = sp) (hrb_x11 : rb.x11 = 0#64) (hrb_x12 : rb.x12 = inPtr) (hrb_x20 : rb.x20 = sp + 0x10d0#64)
    (hcont : ∀ rbL : MachineRegs, rbL.sp = sp → rbL.x8 = rb.x8 → rbL.x9 = rb.x9 → rbL.x10 = rb.x10 →
      rbL.x19 = rb.x19 → rbL.x20 = sp + 0x10d0#64 → rbL.x26 = rb.x26 → rbL.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x53d8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbL ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 (neonCbd2Poly16 bs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e94#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x10d0#64) 0x200 ∗ R) post := by
  have hout_align := sp_add_align16 hsp 0x10d0
  rw [hbs_split_64_64 inPtr hbs, split_cbd2_scratch sp, cbd2CstSlots_eq_vecSlots sp, cbd2CstVecSlots_split sp, sp_uninit_split sp 0x10d0 256 256]
  refine enter_ser_subAtom 301 0x4e94 0x544 e1Cbd2Bytes ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e1_cbd2_ab rb (word128OfBytesLE bs 0) (word128OfBytesLE bs 16) (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) hsp hrb_sp hrb_x12
      fun rbM0 hsp0 _hx11_0 hx12_0 hx14_0 hx20_0 hx8_0 hx9_0 hx10_0 hx19_0 hx26_0 hx29_0 => ?_)
  have hout0 : sp + 0x10d0#64 + BitVec.ofNat 64 (256 * 0) = sp + 0x10d0#64 := BitVec.add_zero _
  refine Reaches.mono_pre (by rw [hout0]; sep_cancel; exact Entails.refl _)
    (step_e1_cbd2_c rbM0 hsp hout_align hbs (iter := 0) (by decide) (_hx11_0.trans hrb_x11) hsp0 rfl hx14_0 (hx20_0.trans hrb_x20)
      fun rbC0 hspC0 hx11C0 hx12C0 hx20C0 hx8C0 hx9C0 hx10C0 hx19C0 hx26C0 hx29C0 hpst0 => ?_)
  rw [show rbC0 = { rbC0 with pstate := subPState 0x100#64 0x200#64 } by cases rbC0; simpa using hpst0]
  sym_branch _hbr0; rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e1_cbd2_ab { rbC0 with pstate := subPState 0x100#64 0x200#64 }
      (word128OfBytesLE bs 64) (word128OfBytesLE bs 80) (word128OfBytesLE bs 96) (word128OfBytesLE bs 112) hsp hspC0 (hx12C0.trans hx12_0)
      fun rbM1 hsp1 hx11_1 _hx12_1 hx14_1 hx20_1 hx8_1 hx9_1 hx10_1 hx19_1 hx26_1 hx29_1 => ?_)
  have hout1 : sp + 0x10d0#64 + BitVec.ofNat 64 (256 * 1) = sp + 0x11d0#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by rw [hout1]; sep_cancel; exact Entails.refl _)
    (step_e1_cbd2_c rbM1 hsp hout_align hbs (iter := 1) (by decide) hx11C0 hsp1 hx11_1 hx14_1 (hx20_1.trans hx20C0)
      fun rbC1 hspC1 _hx11C1 _hx12C1 hx20C1 hx8C1 hx9C1 hx10C1 hx19C1 hx26C1 hx29C1 hpst1 => ?_)
  have hpst1' : rbC1.pstate = subPState 0x200#64 0x200#64 := hpst1
  rw [show rbC1 = { rbC1 with pstate := subPState 0x200#64 0x200#64 } by cases rbC1; simpa using hpst1']
  sym_branch _hbr1; refine exit_ser_subAtom 301 0x4e94 0x544 0x53d8 e1Cbd2Bytes rfl ?_
  refine rw_sep_at (vecSlotsFrom_split_16_16 (sp + 0x10d0#64) (PolyVec128 (neonCbd2Poly16 bs))) ?_
  refine rw_sep_at (cbd2CstVecSlots_split sp).symm ?_; rw [← cbd2CstSlots_eq_vecSlots sp]
  refine rw_sep_at (split_cbd2_scratch sp).symm ?_; refine rw_sep_at (hbs_split_64_64 inPtr hbs).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rbOut
  exact Reaches.mono_pre (by sep_frame)
    (hcont rbOut hspC1 (hx8C1.trans (hx8_1.trans (hx8C0.trans hx8_0)))
      (hx9C1.trans (hx9_1.trans (hx9C0.trans hx9_0))) (hx10C1.trans (hx10_1.trans (hx10C0.trans hx10_0)))
      (hx19C1.trans (hx19_1.trans (hx19C0.trans hx19_0))) hx20C1
      (hx26C1.trans (hx26_1.trans (hx26C0.trans hx26_0)))
      (hx29C1.trans (hx29_1.trans (hx29C0.trans hx29_0))))

/-! ## 3. `e1` Outer Loop (`+0x4e04 .. +0x54ac`) & Top-Level `step_ser_e1` (`+0x4bfc .. +0x54ac`) -/

private def e1ZeroOutBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4e04 0x90
private def e1CopyOutBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x53d8 0xd0
private def e1BneBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x54a8 4

private theorem shiftPl_pc (pl : LinkPlacement) (start : Nat) (a : CodeAtom) (off : BitVec 64) :
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr a.id + off =
      pl.atomAddr encapsulate1SerializedAtom.id + (BitVec.ofNat 64 start + off) :=
  BitVec.add_assoc _ _ _

private theorem step_e1_bne_taken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {k : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : k = 1 ∨ k = 2) (hpst : rb.pstate = subPState (BitVec.ofNat 64 k) 3#64)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e04#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54a8#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  cases rb; rename_i pstate fpsr simd; cases simd; dsimp only at hpst
  rcases hk with rfl | rfl <;> (
    subst hpst; refine enter_ser_subAtom 308 0x54a8 4 e1BneBytes ?_; sym_branch _hbr
    rw [BitVec.sub_eq_add_neg, shiftPl_pc]; exact hcont.mono_pre (by sep_frame))

private theorem step_e1_bne_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp} (hpst : rb.pstate = subPState 3#64 3#64)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64) (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54a8#64) (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  cases rb; rename_i pstate fpsr simd; cases simd; dsimp only at hpst; subst hpst
  refine enter_ser_subAtom 308 0x54a8 4 e1BneBytes ?_; sym_branch _hbr
  exact exit_ser_subAtom 308 0x54a8 4 0x54ac e1BneBytes rfl (hcont.mono_pre (by sep_frame))

private theorem step_e1_outer_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} (m : Nat) {prfBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hm : m < 3) (hprf : prfBs.length = 128)
    (hrb_sp : rb.sp = sp) (hrb_x8 : rb.x8 = BitVec.ofNat 64 m)
    (hrb_x9 : rb.x9 = sp + BitVec.ofNat 64 (0x8b0 + 128 * m))
    (hrb_x19 : rb.x19 = sp + 0x36c0#64) (hrb_x20 : rb.x20 = sp + 0x10d0#64)
    (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcont : ∀ rbN : MachineRegs,
      rbN.sp = sp → rbN.x8 = BitVec.ofNat 64 (m + 1) →
      rbN.x9 = sp + BitVec.ofNat 64 (0x8b0 + 128 * (m + 1)) →
      rbN.x19 = sp + 0x36c0#64 → rbN.x20 = sp + 0x10d0#64 → rbN.x26 = rb.x26 → rbN.x29 = sp + 0x4240#64 →
      rbN.pstate = subPState (BitVec.ofNat 64 (m + 1)) 3#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54a8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbN ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsTo (sp + BitVec.ofNat 64 (0x8b0 + 128 * m)) .full prfBs ∗
          ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          polySlots128 (sp + BitVec.ofNat 64 (0x36c0 + 512 * m)) .full
            (PolyVec128 (neonCbd2Poly16 prfBs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e04#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsTo (sp + BitVec.ofNat 64 (0x8b0 + 128 * m)) .full prfBs ∗
        ptsToUninit (sp + 0x10d0#64) 0x200 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (0x36c0 + 512 * m)) 0x200 ∗ R) post := by
  rw [show rb = { rb with
          sp := sp, x8 := BitVec.ofNat 64 m, x9 := sp + BitVec.ofNat 64 (0x8b0 + 128 * m),
          x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x29 := sp + 0x4240#64 }
        by cases rb; simp_all]
  rw [ptsToUninit_eq_uninitSlots16 sp 0x10d0 32 (by decide)]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  refine enter_ser_subAtom 302 0x4e04 0x90 e1ZeroOutBytes ?_
  ntt768_chunk_steps to 0x90
  refine exit_ser_subAtom 302 0x4e04 0x90 0x4e94 e1ZeroOutBytes rfl ?_
  refine forget_zero8_sp sp 0x10d0 ?_; refine forget_zero8_sp sp 0x1150 ?_
  refine forget_zero8_sp sp 0x11d0 ?_; refine forget_zero8_sp sp 0x1250 ?_
  refine rw_sep_at (sp_uninit_split sp 0x11d0 128 128).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x1150 128 256).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 384).symm ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e1_cbd2_loop _ hsp hprf rfl rfl rfl rfl
      fun rbL hspL hx8L hx9L hx10L hx19L hx20L hx26L hx29L => ?_)
  have hdst_align : (sp + BitVec.ofNat 64 (0x36c0 + 512 * m)).toNat % 16 = 0 :=
    sp_add_align16 hsp (0x36c0 + 512 * m) (by omega)
  have hx10_eq : Add.add (BitVec.ofNat 64 m) 1#64 = BitVec.ofNat 64 (m + 1) := by
    rcases m with _ | _ | _ | m <;> first | omega | rfl
  have hx9_next : Add.add (sp + BitVec.ofNat 64 (0x8b0 + 128 * m)) 0x80#64 =
      sp + BitVec.ofNat 64 (0x8b0 + 128 * (m + 1)) := by
    change (sp + BitVec.ofNat 64 (0x8b0 + 128 * m)) + 0x80#64 = _
    rw [BitVec.add_assoc]; rcases m with _ | _ | _ | m <;> first | omega | rfl
  have hx11_dst : (sp + 0x36c0#64) + ((BitVec.ofNat 64 m) <<< 9) =
      sp + BitVec.ofNat 64 (0x36c0 + 512 * m) := by
    rw [BitVec.add_assoc]; rcases m with _ | _ | _ | m <;> first | omega | rfl
  rw [show rbL = { rbL with
          sp := sp, x8 := BitVec.ofNat 64 m, x9 := sp + BitVec.ofNat 64 (0x8b0 + 128 * m),
          x10 := BitVec.ofNat 64 (m + 1), x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64,
          x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbL; simp_all]
  rw [ptsToUninit_eq_uninitPairs32 sp (0x36c0 + 512 * m) 16 (by omega)]
  generalize PolyVec128 (neonCbd2Poly16 prfBs) = pvecs at hcont ⊢
  dsimp only [polySlots128, vecSlotsFrom, uninitPairs32, Nat.reduceAdd, Nat.add_zero]
  refine enter_ser_subAtom 303 0x53d8 0xd0 e1CopyOutBytes ?_
  ntt768_chunk_steps to 0x4
  simp only [hx11_dst]
  ntt768_chunk_steps to 0xd0
  refine exit_ser_subAtom 303 0x53d8 0xd0 0x54a8 e1CopyOutBytes rfl ?_
  simp only [hx9_next]
  have hfold_src : vecSlotsFrom (sp + 0x10d0#64) .full pvecs 0 0 32 = polySlots128 (sp + 0x10d0#64) .full pvecs := rfl
  dsimp only [vecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_src
  refine rw_sep_at hfold_src ?_; refine forget_polySlots128 (sp + 0x10d0#64) pvecs ?_
  have hfold_dst : pairSlotsFrom sp pvecs (0x36c0 + 512 * m) 0 16 =
      polySlots128 (sp + BitVec.ofNat 64 (0x36c0 + 512 * m)) .full pvecs := by
    rw [pairSlotsFrom_eq_vecSlotsFrom sp pvecs (0x36c0 + 512 * m) 0 16 (by omega)]
    unfold polySlots128; dsimp only [vecSlotsFrom]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
  dsimp only [pairSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hfold_dst
  refine rw_sep_at hfold_dst ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rbOut
  exact Reaches.mono_pre (by sep_frame) (hcont rbOut rfl rfl rfl rfl rfl rfl rfl rfl)

private def e1MemsetSetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4bfc 0x18
private def e1PrfSetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4c18 0xf0
private def e1K5SetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4d0c 0x2c
private def e1PrfCopyBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4d3c 0xc8

private theorem split_e1_0x8b0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x8b0#64) 0xa20 =
      (ptsToUninit (sp + 0x8b0#64) 8 ∗ ptsToUninit (sp + 0x8b8#64) 8 ∗ ptsToUninit (sp + 0x8c0#64) 8 ∗ ptsToUninit (sp + 0x8c8#64) 8 ∗
       uninitSlots16 sp 0x8d0 22 ∗ ptsToUninit (sp + 0xa30#64) 0x6a0 ∗ ptsToUninit (sp + 0x10d0#64) 8 ∗ ptsToUninit (sp + 0x10d8#64) 8 ∗
       ptsToUninit (sp + 0x10e0#64) 8 ∗ ptsToUninit (sp + 0x10e8#64) 8 ∗ ptsToUninit (sp + 0x10f0#64) 96 ∗ ptsToUninit (sp + 0x1150#64) 0x180) := by
  rw [sp_uninit_split sp 0x8b0 8 0xa18, sp_uninit_split sp 0x8b8 8 0xa10, sp_uninit_split sp 0x8c0 8 0xa08, sp_uninit_split sp 0x8c8 8 0xa00,
      sp_uninit_split sp 0x8d0 352 0x8a0, ptsToUninit_eq_uninitSlots16 sp 0x8d0 22 (by decide), sp_uninit_split sp 0xa30 0x6a0 0x200,
      sp_uninit_split sp 0x10d0 8 0x1f8, sp_uninit_split sp 0x10d8 8 0x1f0, sp_uninit_split sp 0x10e0 8 0x1e8, sp_uninit_split sp 0x10e8 8 0x1e0,
      sp_uninit_split sp 0x10f0 96 0x180]

private theorem split_e1_0x3cc0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x3cc0#64) 0x540 =
      (ptsToUninit (sp + 0x3cc0#64) 16 ∗ ptsToUninit (sp + 0x3cd0#64) 16 ∗ ptsToUninit (sp + 0x3ce0#64) 1 ∗ ptsToUninit (sp + 0x3ce1#64) 16 ∗
       ptsToUninit (sp + 0x3cf1#64) 16 ∗ ptsToUninit (sp + 0x3d01#64) 1 ∗ ptsToUninit (sp + 0x3d02#64) 16 ∗ ptsToUninit (sp + 0x3d12#64) 16 ∗
       ptsToUninit (sp + 0x3d22#64) 1 ∗ ptsToUninit (sp + 0x3d23#64) 0x3d ∗ uninitSlots16 sp 0x3d60 8 ∗ ptsToUninit (sp + 0x3de0#64) 0x190 ∗
       uninitSlots16 sp 0x3f70 8 ∗ ptsToUninit (sp + 0x3ff0#64) 0xc0 ∗ uninitSlots16 sp 0x40b0 8 ∗ ptsToUninit (sp + 0x4130#64) 0xd0) := by
  rw [sp_uninit_split sp 0x3cc0 16 0x530, sp_uninit_split sp 0x3cd0 16 0x520, sp_uninit_split sp 0x3ce0 1 0x51f, sp_uninit_split sp 0x3ce1 16 0x50f,
      sp_uninit_split sp 0x3cf1 16 0x4ff, sp_uninit_split sp 0x3d01 1 0x4fe, sp_uninit_split sp 0x3d02 16 0x4ee, sp_uninit_split sp 0x3d12 16 0x4de,
      sp_uninit_split sp 0x3d22 1 0x4dd, sp_uninit_split sp 0x3d23 0x3d 0x4a0, sp_uninit_split sp 0x3d60 128 0x420,
      ptsToUninit_eq_uninitSlots16 sp 0x3d60 8 (by decide), sp_uninit_split sp 0x3de0 0x190 0x290, sp_uninit_split sp 0x3f70 128 0x210,
      ptsToUninit_eq_uninitSlots16 sp 0x3f70 8 (by decide), sp_uninit_split sp 0x3ff0 0xc0 0x150, sp_uninit_split sp 0x40b0 128 0xd0,
      ptsToUninit_eq_uninitSlots16 sp 0x40b0 8 (by decide)]

attribute [local irreducible] PolyVec128 Encaps1LoadedCtx polySlots128 cbd2CstSlots

private theorem step_ser_e1_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ (rb3 : MachineRegs) (prf0 prf1 prf2 : List (BitVec 8)),
      prf0 = shake256List 128 (coins ++ [3#8]) → prf1 = shake256List 128 (coins ++ [4#8]) →
      prf2 = shake256List 128 (coins ++ [5#8]) →
      rb3.sp = sp → rb3.x8 = 0#64 → rb3.x9 = sp + 0x8b0#64 →
      rb3.x19 = sp + 0x36c0#64 → rb3.x20 = sp + 0x10d0#64 → rb3.x26 = rb.x26 → rb3.x29 = sp + 0x4240#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e04#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp remCap ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗ ptsTo (sp + 0x9b0#64) .full prf2 ∗
          ptsToUninit (sp + 0xa30#64) 0x6a0 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          ptsToUninit (sp + 0x36c0#64) 512 ∗ ptsToUninit (sp + 0x38c0#64) 512 ∗ ptsToUninit (sp + 0x3ac0#64) 512 ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗ ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hprf0_len : (shake256List 128 (coins ++ [3#8])).length = 128 := shake256List_length 128 _
  have hprf1_len : (shake256List 128 (coins ++ [4#8])).length = 128 := shake256List_length 128 _
  have hprf2_len : (shake256List 128 (coins ++ [5#8])).length = 128 := shake256List_length 128 _
  have hm3 : (coins ++ [3#8]).length = 33 := by simp [hcoins]
  have hm4 : (coins ++ [4#8]).length = 33 := by simp [hcoins]
  have hm5 : (coins ++ [5#8]).length = 33 := by simp [hcoins]
  have hb_36c0_1536 := sp_off_bnd hsp_bnd 0x36c0 1536; have hb_3cc0_33 := sp_off_bnd hsp_bnd 0x3cc0 33
  have hb_3ce1_33 := sp_off_bnd hsp_bnd 0x3ce1 33; have hb_3d02_33 := sp_off_bnd hsp_bnd 0x3d02 33
  rw [show rb = { rb with sp := sp, x29 := sp + 0x4240#64 } by cases rb; simp_all,
      sp_uninit_split sp 0x36c0 1536 0x540, split_e1_0x8b0 sp, split_e1_0x3cc0 sp, coins_pair_sp sp 0x3090 .full hcoins]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  refine enter_ser_subAtom 306 0x4bfc 0x18 e1MemsetSetupBytes ?_; ntt768_chunk_steps to 0x18
  refine exit_ser_subAtom 306 0x4bfc 0x18 0x4c14 e1MemsetSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb0
  refine step_p3_memset hpl rb0 (sp := sp) (dst := sp + 0x36c0#64) (cap := remCap) (len := 1536)
    (off := 0x4c14) hpl.ven_4c14 hsp_align hb_36c0_1536 (hcont := fun rbM hcsM => ?_)
  have hsp_M : rbM.sp = sp := hcsM.sp_eq; have hx19_M : rbM.x19 = sp + 0x36c0#64 := hcsM.x19_eq
  have hx26_M : rbM.x26 = rb.x26 := hcsM.x26_eq; have hx29_M : rbM.x29 = sp + 0x4240#64 := hcsM.x29_eq
  rw [show rbM = { rbM with sp := sp, x19 := sp + 0x36c0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbM; simp_all]
  refine forget_ptsTo_at (addr := sp + 0x36c0#64) (bs := List.replicate 1536 0#8) ?_
  rw [List.length_replicate, sp_uninit_split sp 0x36c0 512 1024, sp_uninit_split sp 0x38c0 512 512]
  refine enter_ser_subAtom 304 0x4c18 0xf0 e1PrfSetupBytes ?_; ntt768_chunk_steps to 0xf0
  refine exit_ser_subAtom 304 0x4c18 0xf0 0x4d08 e1PrfSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (coins_pair_sp sp 0x3090 .full hcoins).symm ?_
  refine forget_zero8_sp sp 0x3f70 ?_; refine forget_zero8_sp sp 0x40b0 ?_; refine forget_zero8_sp sp 0x3d60 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3cc0 3#8 hcoins) ?_; refine rw_sep_at (coins_msg33_sp sp 0x3ce1 4#8 hcoins) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3d02 5#8 hcoins) ?_; refine rw_sep_at (slicePair_sp sp 0x10d0 (sp + 0x3cc0#64) (sp + 0x3ce1#64) hm3 hm4) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb1
  refine step_p3_call 0x4d08 (rb := rb1) (cap := remCap)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (sp + 0x3cc0#64) (sp + 0x3ce1#64) (coins ++ [3#8]) (coins ++ [4#8]))
    hsp_align hcap hpl.ven_4d08
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_ok onExit 128 .full .full .full (sp + 0x3cc0#64) (sp + 0x3ce1#64) (coins ++ [3#8]) (coins ++ [4#8])))
    (fun rbK1 hcsK1 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb1.x2 = BitVec.ofNat 64 128 ∧ rb1.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [3#8]).length = (coins ++ [4#8]).length ∧ (coins ++ [3#8]).length < 2 ^ 32 ∧
          (sp + 0x3cc0#64).toNat + (coins ++ [3#8]).length ≤ 2 ^ 64 ∧
          (sp + 0x3ce1#64).toNat + (coins ++ [4#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm3, hm4], by rw [hm3]; decide,
         by rw [hm3]; exact hb_3cc0_33, by rw [hm4]; exact hb_3ce1_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSpec]
  have hsp_K1 : rbK1.sp = sp := hcsK1.sp_eq; have hx19_K1 : rbK1.x19 = sp + 0x36c0#64 := hcsK1.x19_eq
  have hx20_K1 : rbK1.x20 = sp + 0x10d0#64 := hcsK1.x20_eq; have hx21_K1 : rbK1.x21 = 33#64 := hcsK1.x21_eq
  have hx22_K1 : rbK1.x22 = sp + 0x3d02#64 := hcsK1.x22_eq; have hx26_K1 : rbK1.x26 = rb.x26 := hcsK1.x26_eq
  have hx29_K1 : rbK1.x29 = sp + 0x4240#64 := hcsK1.x29_eq
  rw [show rbK1 = { rbK1 with
          sp := sp, x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x21 := 33#64,
          x22 := sp + 0x3d02#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK1; simp_all]
  refine enter_ser_subAtom 307 0x4d0c 0x2c e1K5SetupBytes ?_; ntt768_chunk_steps to 0x2c
  refine exit_ser_subAtom 307 0x4d0c 0x2c 0x4d38 e1K5SetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (slicePair_sp sp 0x8b0 (sp + 0x3d02#64) (sp + 0x3d02#64) hm5 hm5) ?_
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := keccakSlicePairBytes (sp + 0x3cc0#64) (coins ++ [3#8]).length (sp + 0x3ce1#64) (coins ++ [4#8]).length) ?_
  rw [keccakSlicePairBytes_length]; refine rw_sep_at (sp_uninit_split sp 0x10d0 32 96).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb2
  refine step_p3_call 0x4d38 (rb := rb2) (cap := remCap)
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (sp + 0x3d02#64) (coins ++ [5#8]))
    hsp_align hcap hpl.ven_4d38
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_single_ok onExit 128 .full .full (sp + 0x3d02#64) (coins ++ [5#8])))
    (fun rbK2 hcsK2 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSingleSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb2.x2 = BitVec.ofNat 64 128 ∧ rb2.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [5#8]).length < 2 ^ 32 ∧ (sp + 0x3d02#64).toNat + (coins ++ [5#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm5]; decide, by rw [hm5]; exact hb_3d02_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSingleSpec]
  have hsp_K2 : rbK2.sp = sp := hcsK2.sp_eq; have hx19_K2 : rbK2.x19 = sp + 0x36c0#64 := hcsK2.x19_eq
  have hx20_K2 : rbK2.x20 = sp + 0x10d0#64 := hcsK2.x20_eq; have hx26_K2 : rbK2.x26 = rb.x26 := hcsK2.x26_eq
  have hx29_K2 : rbK2.x29 = sp + 0x4240#64 := hcsK2.x29_eq
  rw [show rbK2 = { rbK2 with sp := sp, x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK2; simp_all]
  generalize hp0 : shake256List 128 (coins ++ [3#8]) = prf0 at hprf0_len ⊢
  generalize hp1 : shake256List 128 (coins ++ [4#8]) = prf1 at hprf1_len ⊢
  generalize hp2 : shake256List 128 (coins ++ [5#8]) = prf2 at hprf2_len ⊢
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := keccakSlicePairBytes (sp + 0x3d02#64) (coins ++ [5#8]).length (sp + 0x3d02#64) (coins ++ [5#8]).length) ?_
  rw [hprf2_len, keccakSlicePairBytes_length]
  have hx1_1 : rb1.x1 = sp + 0x3f70#64 := rfl; have hx3_1 : rb1.x3 = sp + 0x40b0#64 := rfl
  have hx1_2 : rb2.x1 = sp + 0x3d60#64 := rfl; have hsp_2 : rb2.sp = sp := rfl
  rw [hx1_1, hx3_1, hx1_2, hsp_2]
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 0x180).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x8b0 16 16) ?_
  rw [oct_128_ptsTo sp 0x3f70 .full hprf0_len, oct_128_ptsTo sp 0x40b0 .full hprf1_len, oct_128_ptsTo sp 0x3d60 .full hprf2_len]
  refine enter_ser_subAtom 305 0x4d3c 0xc8 e1PrfCopyBytes ?_; ntt768_chunk_steps to 0xc8
  refine exit_ser_subAtom 305 0x4d3c 0xc8 0x4e04 e1PrfCopyBytes rfl ?_; simp only [hadd_norm]
  refine rw_sep_at (oct_128_ptsTo sp 0x8b0 .full hprf0_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x930 .full hprf1_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x9b0 .full hprf2_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x3f70 .full hprf0_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x40b0 .full hprf1_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x3d60 .full hprf2_len).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x3cc0#64) (bs := coins ++ [3#8]) ?_; refine forget_ptsTo_at (addr := sp + 0x3ce1#64) (bs := coins ++ [4#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3d02#64) (bs := coins ++ [5#8]) ?_; refine forget_ptsTo_at (addr := sp + 0x3d60#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x3f70#64) (bs := prf0) ?_; refine forget_ptsTo_at (addr := sp + 0x40b0#64) (bs := prf1) ?_
  rw [hm3, hm4, hm5, hprf0_len, hprf1_len, hprf2_len]
  refine rw_sep_at (sp_uninit_split sp 0x40b0 128 0xd0).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3ff0 0xc0 0x150).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3f70 128 0x210).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3de0 0x190 0x290).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d60 128 0x420).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3d23 0x3d 0x4a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d02 33 0x4dd).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3ce1 33 0x4fe).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3cc0 33 0x51f).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb3
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  exact Reaches.mono_pre (by sep_frame) (hcont rb3 prf0 prf1 prf2 hp0.symm hp1.symm hp2.symm rfl rfl rfl rfl rfl rfl rfl)

/-- Phase 3a (`+0x4bfc .. +0x54ac` of `encapsulate1SerializedAtom`): zeroes `e1`, runs `SHAKE-256`
PRF on `coins || [3..5]`, and samples `e1_0, e1_1, e1_2` via 3 outer iterations of NEON `cbd2`,
preserving `ptsTo (sp + 0x3090#64) .full coins` and `cbd2CstSlots sp` for `Encaps1NoiseE2`. -/
theorem step_ser_e1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ (rb1 : MachineRegs) (e1_0 e1_1 e1_2 : Poly16),
      rb1.sp = sp → rb1.x26 = rb.x26 → rb1.x29 = sp + 0x4240#64 →
      let e1 := sampleVecCbd2 3 coins 3
      PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 →
      PolyRepresents e1_0 (e1.getD 0 zeroPoly) ∧ PolyRepresents e1_1 (e1.getD 1 zeroPoly) ∧ PolyRepresents e1_2 (e1.getD 2 zeroPoly) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗ polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗ ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗ ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  refine step_ser_e1_prf rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rb3 prf0 prf1 prf2 hp0 hp1 hp2 hsp3 hx8_3 hx9_3 hx19_3 hx20_3 hx26_3 hx29_3 => ?_
  have hprf0_len : prf0.length = 128 := hp0 ▸ shake256List_length 128 _
  have hprf1_len : prf1.length = 128 := hp1 ▸ shake256List_length 128 _
  have hprf2_len : prf2.length = 128 := hp2 ▸ shake256List_length 128 _
  have hSpec0 := neonCbd2Poly16_spec hprf0_len; have hSpec1 := neonCbd2Poly16_spec hprf1_len
  have hSpec2 := neonCbd2Poly16_spec hprf2_len; have ⟨he1_0, he1_1, he1_2⟩ := sampleVecCbd2_3_getD hcoins
  rw [← hp0] at he1_0; rw [← hp1] at he1_1; rw [← hp2] at he1_2
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e1_outer_iter rb3 0 hsp_align (by decide) hprf0_len hsp3 hx8_3 hx9_3 hx19_3 hx20_3 hx29_3
      fun rbN0 hsp0 hx8_0 hx9_0 hx19_0 hx20_0 hx26_0 hx29_0 hpst0 => ?_)
  refine step_e1_bne_taken rbN0 (Or.inl rfl) hpst0 ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e1_outer_iter rbN0 1 hsp_align (by decide) hprf1_len hsp0 hx8_0 hx9_0 hx19_0 hx20_0 hx29_0
      fun rbN1 hsp1 hx8_1 hx9_1 hx19_1 hx20_1 hx26_1 hx29_1 hpst1 => ?_)
  refine step_e1_bne_taken rbN1 (Or.inr rfl) hpst1 ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e1_outer_iter rbN1 2 hsp_align (by decide) hprf2_len hsp1 hx8_1 hx9_1 hx19_1 hx20_1 hx29_1
      fun rbN2 hsp2 _hx8_2 _hx9_2 _hx19_2 _hx20_2 hx26_2 hx29_2 hpst2 => ?_)
  refine step_e1_bne_exit rbN2 hpst2 ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := prf0) ?_; refine forget_ptsTo_at (addr := sp + 0x930#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := sp + 0x9b0#64) (bs := prf2) ?_; rw [hprf0_len, hprf1_len, hprf2_len]
  refine rw_sep_at (sp_uninit_split sp 0xa30 0x6a0 0x200).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x9b0 128 0x8a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x930 128 0x920).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x8b0 128 0x9a0).symm ?_
  generalize neonCbd2Poly16 prf0 = p0 at hSpec0 ⊢; generalize neonCbd2Poly16 prf1 = p1 at hSpec1 ⊢; generalize neonCbd2Poly16 prf2 = p2 at hSpec2 ⊢
  dsimp only [Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine (hcont rbN2 p0 p1 p2 hsp2 (hx26_2.trans (hx26_1.trans (hx26_0.trans hx26_3))) hx29_2
    ⟨hSpec0.1, hSpec1.1, hSpec2.1⟩
    ⟨(congrArg (PolyRepresents p0) he1_0).mpr hSpec0.2,
     (congrArg (PolyRepresents p1) he1_1).mpr hSpec1.2,
     (congrArg (PolyRepresents p2) he1_2).mpr hSpec2.2⟩).mono_pre ?_
  generalize polySlots128 (sp + 0x36c0#64) .full (PolyVec128 p0) = s0
  generalize polySlots128 (sp + 0x38c0#64) .full (PolyVec128 p1) = s1
  generalize polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 p2) = s2
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE1
