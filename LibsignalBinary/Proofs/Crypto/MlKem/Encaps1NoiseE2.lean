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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE1
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `encapsulate1` Phase 3b & Combined Phase 3 (`Encaps1NoiseE2`)

Proves offsets `+0x54ac .. +0x5c4c` of `encapsulate1SerializedAtom` (`e2` `SHAKE-256` PRF on
`coins ++ [6#8]`, 2-iteration NEON `cbd2` sampling of `e2`, reverse spill into `e2SpillSlots`, and
`memset` zeroing of `u` at `sp + 0x8b0`), and exports the combined Phase 3 theorem
`step_ser_phase3_e1e2` (`+0x4bfc .. +0x5c4c`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp MachineRegs Entails Reaches AbiCallOk StackBelow subPState regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 zeroPoly samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_keccak cbd2CstSlots
  vecSlotsFrom polySlots128 uninitSlots16 ptsToUninit_eq_uninitSlots16 e2RevSlotsFrom e2SpillSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  cbd2CstSlots_eq_vecSlots decodeSimd_q128_0 decodeSimd_q128_step coeffRow stageB1_swar_eq
  stageB2_rows_eq stageC_transpose_eq transposeRow transposeRow_coeffRow_eq sp_add_align16
  sp_off_bnd sp_uninit_split coins_pair_sp coins_msg33_sp slicePair_sp oct_128_ptsTo rw_sep_at
  forget_ptsTo_at forget_zero8_sp forget_polySlots128 forget_cbd2CstSlots enter_ser_subAtom
  exit_ser_subAtom k136_1f_target_eq step_p3_call)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE1 (
  stageA_reassemble_eq cbd2CstAB cbd2CstC cbd2CstVecSlots_split cbd2MidSimd cbd2MidSlots
  uninitPairs32 ptsToUninit_eq_uninitPairs32 vecSlotsFrom_split_16_16 decode_pair_16
  forget_ptsTo16_at forget_ptsTo32_at split_cbd2_scratch cbd2_fold_out hbs_split_64_64 bind_regs
  step_p3_memset step_ser_e1)

/-! ## 1. `e2` NEON `cbd2` Loop (`+0x55f4 .. +0x5b38`) -/

private def e2Cbd2Bytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x55f4 0x544

private def e2Cbd2SubAtom : CodeAtom := subAtom 311 e2Cbd2Bytes

private theorem step_e2_cbd2_ab {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {sp inPtr : BitVec 64} (u0 u1 u2 u3 : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrb_sp : rb.sp = sp) (hrb_x9 : rb.x9 = inPtr)
    (hcont : ∀ rbM : MachineRegs,
      rbM.sp = sp → rbM.x8 = rb.x8 → rbM.x9 = inPtr + 64#64 →
      rbM.x11 = sp + 0x6d0#64 → rbM.x19 = rb.x19 → rbM.x26 = rb.x26 → rbM.x29 = rb.x29 →
      Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x2a0#64)
        (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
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
    Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id)
      (CodeAtomLoaded e2Cbd2SubAtom plSub ∗ regsOwn rb ∗
        ptsTo inPtr .full (leBytes128 u0 ++ (leBytes128 u1 ++ (leBytes128 u2 ++ leBytes128 u3))) ∗
        ptsToUninit (sp + 0x6d0#64) 32 ∗ ptsToUninit (sp + 0x6f0#64) 32 ∗
        ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
        cbd2CstAB sp ∗
        ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗ R) post := by
  rw [show rb = { rb with sp := sp, x9 := inPtr } by cases rb; simp_all]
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
  have hx11 : Add.add sp 1744#64 = sp + 0x6d0#64 := rfl
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rbOut
  refine Reaches.mono_pre ?_ (hcont rbOut rfl rfl rfl hx11 rfl rfl rfl)
  dsimp only [cbd2MidSimd, cbd2MidSlots, cbd2CstAB]; sep_frame

private theorem step_e2_cbd2_c {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {sp outBase off : BitVec 64} {bs : List (BitVec 8)} {iter : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hout : outBase.toNat % 16 = 0)
    (hbs : bs.length = 128) (hiter : iter < 2)
    (hoff : off = BitVec.ofNat 64 (256 * iter))
    (hrb_sp : rb.sp = sp) (hrb_x8 : rb.x8 = off)
    (hrb_x11 : rb.x11 = sp + 0x6d0#64) (hrb_x19 : rb.x19 = outBase)
    (hcont : ∀ rbC : MachineRegs,
      rbC.sp = sp → rbC.x8 = BitVec.ofNat 64 (256 * iter) + 0x100#64 →
      rbC.x9 = rb.x9 → rbC.x19 = outBase → rbC.x26 = rb.x26 → rbC.x29 = rb.x29 →
      rbC.pstate = subPState (BitVec.ofNat 64 (256 * iter) + 0x100#64) 0x200#64 →
      Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x540#64)
        (CodeAtomLoaded e2Cbd2SubAtom plSub ∗ regsOwn rbC ∗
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
    Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x2a0#64)
      (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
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
          sp := sp, x8 := BitVec.ofNat 64 (256 * iter), x11 := sp + 0x6d0#64, x19 := outBase }
        by cases rb; simp_all]
  rw [show ptsToUninit (outBase + BitVec.ofNat 64 (256 * iter)) 256 =
        uninitPairs32 (Add.add outBase (BitVec.ofNat 64 (256 * iter))) 0 8 from by
        have h0 := (BitVec.add_zero (Add.add outBase (BitVec.ofNat 64 (256 * iter)))).symm
        change ptsToUninit (Add.add outBase (BitVec.ofNat 64 (256 * iter))) (32 * 8) = _
        conv => lhs; rw [h0]
        exact ptsToUninit_eq_uninitPairs32 _ 0 8]
  have hmod10 : (outBase + BitVec.ofNat 64 (256 * iter)).toNat % 16 = 0 :=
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
  refine forget_ptsTo16_at (sp + 0x5c0#64) ?_; refine forget_ptsTo16_at (sp + 0x5d0#64) ?_
  refine forget_ptsTo16_at (sp + 0x5e0#64) ?_; refine forget_ptsTo16_at (sp + 0x5f0#64) ?_
  refine forget_ptsTo16_at (sp + 0x600#64) ?_; refine forget_ptsTo16_at (sp + 0x610#64) ?_
  refine forget_ptsTo16_at (sp + 0x620#64) ?_; refine forget_ptsTo16_at (sp + 0x630#64) ?_
  refine forget_ptsTo16_at (sp + 0x640#64) ?_; refine forget_ptsTo16_at (sp + 0x650#64) ?_
  refine forget_ptsTo16_at (sp + 0x660#64) ?_; refine forget_ptsTo16_at (sp + 0x670#64) ?_
  refine forget_ptsTo16_at (sp + 0x680#64) ?_; refine forget_ptsTo16_at (sp + 0x690#64) ?_
  refine forget_ptsTo16_at (sp + 0x6a0#64) ?_; refine forget_ptsTo16_at (sp + 0x6b0#64) ?_
  refine forget_ptsTo16_at (sp + 0x6c0#64) ?_; refine forget_ptsTo32_at (sp + 0x6d0#64) ?_
  refine forget_ptsTo32_at (sp + 0x6f0#64) ?_; refine forget_ptsTo16_at (sp + 0x710#64) ?_
  refine forget_ptsTo16_at (sp + 0x720#64) ?_; refine forget_ptsTo16_at (sp + 0x730#64) ?_
  refine forget_ptsTo16_at (sp + 0x740#64) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rbOut
  refine Reaches.mono_pre ?_ (hcont rbOut rfl rfl rfl rfl rfl rfl rfl)
  dsimp only [uninitSlots16, cbd2CstC, Nat.reduceAdd]; sep_frame

private theorem step_e2_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hbs : bs.length = 128)
    (hrb_sp : rb.sp = sp) (hrb_x8 : rb.x8 = 0#64)
    (hrb_x9 : rb.x9 = inPtr) (hrb_x19 : rb.x19 = sp + 0x10d0#64)
    (hcont : ∀ rbL : MachineRegs,
      rbL.sp = sp → rbL.x26 = rb.x26 → rbL.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5b38#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbL ∗ ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 (neonCbd2Poly16 bs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f4#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x10d0#64) 0x200 ∗ R) post := by
  have hout_align := sp_add_align16 hsp 0x10d0
  rw [hbs_split_64_64 inPtr hbs, split_cbd2_scratch sp, cbd2CstSlots_eq_vecSlots sp,
      cbd2CstVecSlots_split sp, sp_uninit_split sp 0x10d0 256 256]
  refine enter_ser_subAtom 311 0x55f4 0x544 e2Cbd2Bytes ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e2_cbd2_ab rb (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) hsp hrb_sp hrb_x9
      fun rbM0 hsp0 hx8_0 hx9_0 hx11_0 hx19_0 hx26_0 hx29_0 => ?_)
  have hout0 : sp + 0x10d0#64 + BitVec.ofNat 64 (256 * 0) = sp + 0x10d0#64 := BitVec.add_zero _
  refine Reaches.mono_pre (by rw [hout0]; sep_cancel; exact Entails.refl _)
    (step_e2_cbd2_c rbM0 hsp hout_align hbs (iter := 0) (by decide) (hx8_0.trans hrb_x8)
      hsp0 rfl hx11_0 (hx19_0.trans hrb_x19)
      fun rbC0 hspC0 hx8C0 hx9C0 hx19C0 hx26C0 hx29C0 hpst0 => ?_)
  rw [show rbC0 = { rbC0 with pstate := subPState 0x100#64 0x200#64 } by cases rbC0; simpa using hpst0]
  sym_branch _hbr0
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e2_cbd2_ab { rbC0 with pstate := subPState 0x100#64 0x200#64 }
      (word128OfBytesLE bs 64) (word128OfBytesLE bs 80)
      (word128OfBytesLE bs 96) (word128OfBytesLE bs 112) hsp hspC0 (hx9C0.trans hx9_0)
      fun rbM1 hsp1 hx8_1 _hx9_1 hx11_1 hx19_1 hx26_1 hx29_1 => ?_)
  have hout1 : sp + 0x10d0#64 + BitVec.ofNat 64 (256 * 1) = sp + 0x11d0#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by rw [hout1]; sep_cancel; exact Entails.refl _)
    (step_e2_cbd2_c rbM1 hsp hout_align hbs (iter := 1) (by decide) hx8C0
      hsp1 hx8_1 hx11_1 (hx19_1.trans hx19C0)
      fun rbC1 hspC1 _hx8C1 _hx9C1 _hx19C1 hx26C1 hx29C1 hpst1 => ?_)
  have hpst1' : rbC1.pstate = subPState 0x200#64 0x200#64 := hpst1
  rw [show rbC1 = { rbC1 with pstate := subPState 0x200#64 0x200#64 } by cases rbC1; simpa using hpst1']
  sym_branch _hbr1
  refine exit_ser_subAtom 311 0x55f4 0x544 0x5b38 e2Cbd2Bytes rfl ?_
  refine rw_sep_at (vecSlotsFrom_split_16_16 (sp + 0x10d0#64) (PolyVec128 (neonCbd2Poly16 bs))) ?_
  refine rw_sep_at (cbd2CstVecSlots_split sp).symm ?_; rw [← cbd2CstSlots_eq_vecSlots sp]
  refine rw_sep_at (split_cbd2_scratch sp).symm ?_; refine rw_sep_at (hbs_split_64_64 inPtr hbs).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rbOut
  exact Reaches.mono_pre (by sep_frame)
    (hcont rbOut hspC1 (hx26C1.trans (hx26_1.trans (hx26C0.trans hx26_0)))
      (hx29C1.trans (hx29_1.trans (hx29C0.trans hx29_0))))

/-! ## 2. `e2` PRF + Spill + `u` Zeroing (`+0x54ac .. +0x5c4c`) & Combined Phase 3 -/

private def e2PrfSetupBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x54ac 0x74

private def e2PrfCopyZeroBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x5524 0xd0

private def e2SpillBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x5b38 0x110

private theorem split_e2_spill_dst (sp : BitVec 64) :
    ptsToUninit (sp + 0x500#64) 0x250 =
      (uninitSlots16 sp 0x500 29 ∗
       ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗
       ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
       ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 0x30) := by
  rw [sp_uninit_split sp 0x500 464 0x80, ptsToUninit_eq_uninitSlots16 sp 0x500 29 (by decide),
      sp_uninit_split sp 0x6d0 16 0x70, sp_uninit_split sp 0x6e0 16 0x60,
      sp_uninit_split sp 0x6f0 16 0x50, sp_uninit_split sp 0x700 16 0x40,
      sp_uninit_split sp 0x710 16 0x30]

private theorem fold_e2SpillSlots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    (ptsTo (sp + 0x500#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗ ptsTo (sp + 0x510#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
     ptsTo (sp + 0x520#64) .full (leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (sp + 0x530#64) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗
     ptsTo (sp + 0x540#64) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗ ptsTo (sp + 0x550#64) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗
     ptsTo (sp + 0x560#64) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (sp + 0x570#64) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗
     ptsTo (sp + 0x580#64) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗ ptsTo (sp + 0x590#64) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗
     ptsTo (sp + 0x5a0#64) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (sp + 0x5b0#64) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗
     ptsTo (sp + 0x5c0#64) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗ ptsTo (sp + 0x5d0#64) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗
     ptsTo (sp + 0x5e0#64) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (sp + 0x5f0#64) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗
     ptsTo (sp + 0x600#64) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗
     ptsTo (sp + 0x620#64) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗
     ptsTo (sp + 0x640#64) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗
     ptsTo (sp + 0x660#64) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗
     ptsTo (sp + 0x680#64) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗
     ptsTo (sp + 0x6a0#64) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗
     ptsTo (sp + 0x6c0#64) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗
     ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗
     ptsToUninit (sp + 0x700#64) 16 ∗ ptsTo (sp + 0x710#64) .full (leBytes128 (vecs ⟨0, by decide⟩))) =
    e2SpillSlots sp vecs := by
  simp only [e2SpillSlots, e2RevSlotsFrom, Nat.reduceAdd, Nat.reduceMod,
    Carbon.sepConj_emp, Carbon.sepConj_assoc]

attribute [local irreducible] PolyVec128 Encaps1LoadedCtx cbd2CstSlots shake256List samplePolyCbd2

private theorem step_ser_e2_prf_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rbL : MachineRegs) (e2 : Poly16),
      rbL.sp = sp → rbL.x26 = rb.x26 → rbL.x29 = sp + 0x4240#64 →
      PolyBounded16 2 e2 →
      PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5b38#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbL ∗ StackBelow sp remCap ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsToUninit (sp + 0x8b0#64) 0x820 ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) ∗
          ptsToUninit (sp + 0x3090#64) 48 ∗ ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hprf_len : (shake256List 128 (coins ++ [6#8])).length = 128 := shake256List_length 128 _
  have hm6 : (coins ++ [6#8]).length = 33 := by simp [hcoins]
  have hb_3090_33 := sp_off_bnd hsp_bnd 0x3090 33
  rw [show rb = { rb with sp := sp, x29 := sp + 0x4240#64 } by cases rb; simp_all]
  rw [sp_uninit_split sp 0x8b0 128 0x9a0, ptsToUninit_eq_uninitSlots16 sp 0x8b0 8 (by decide),
      sp_uninit_split sp 0x930 0x7a0 0x200, sp_uninit_split sp 0x10d0 128 384,
      coins_pair_sp sp 0x3090 .full hcoins, sp_uninit_split sp 0x30b0 1 15,
      sp_uninit_split sp 0x3cc0 128 0x4c0, ptsToUninit_eq_uninitSlots16 sp 0x3cc0 8 (by decide),
      sp_uninit_split sp 0x3d40 32 0x4a0, sp_uninit_split sp 0x3d60 8 0x498,
      sp_uninit_split sp 0x3d68 8 0x490, sp_uninit_split sp 0x3d70 8 0x488,
      sp_uninit_split sp 0x3d78 8 0x480]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  refine enter_ser_subAtom 312 0x54ac 0x74 e2PrfSetupBytes ?_
  ntt768_chunk_steps to 0x74
  refine exit_ser_subAtom 312 0x54ac 0x74 0x5520 e2PrfSetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine forget_zero8_sp sp 0x8b0 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3090 6#8 hcoins) ?_
  refine rw_sep_at (slicePair_sp sp 0x3d60 (sp + 0x3090#64) (sp + 0x3090#64) hm6 hm6) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb0
  refine step_p3_call 0x5520 (rb := rb0) (cap := remCap)
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (sp + 0x3090#64) (coins ++ [6#8]))
    hsp_align hcap hpl.ven_5520
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_single_ok onExit 128 .full .full (sp + 0x3090#64) (coins ++ [6#8])))
    (fun rbK hcsK => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSingleSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb0.x2 = BitVec.ofNat 64 128 ∧ rb0.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [6#8]).length < 2 ^ 32 ∧ (sp + 0x3090#64).toNat + (coins ++ [6#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm6]; decide, by rw [hm6]; exact hb_3090_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSingleSpec]
  have hsp_K : rbK.sp = sp := hcsK.sp_eq; have hx19_K : rbK.x19 = sp + 0x10d0#64 := hcsK.x19_eq
  have hx26_K : rbK.x26 = rb.x26 := hcsK.x26_eq; have hx29_K : rbK.x29 = sp + 0x4240#64 := hcsK.x29_eq
  rw [show rbK = { rbK with sp := sp, x19 := sp + 0x10d0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK; simp_all]
  have hSpecE2 := neonCbd2Poly16_spec hprf_len
  generalize hprf_def : shake256List 128 (coins ++ [6#8]) = prfE2 at hprf_len hSpecE2 ⊢
  refine forget_ptsTo_at (addr := sp + 0x3090#64) (bs := coins ++ [6#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3d60#64)
    (bs := keccakSlicePairBytes (sp + 0x3090#64) (coins ++ [6#8]).length (sp + 0x3090#64) (coins ++ [6#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := prfE2) ?_
  rw [hm6, keccakSlicePairBytes_length, hprf_len]
  have hx1_0 : rb0.x1 = sp + 0x8b0#64 := rfl; have hsp_0 : rb0.sp = sp := rfl
  rw [hx1_0, hsp_0]
  refine rw_sep_at (sp_uninit_split sp 0x3090 33 15).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d60 32 0x480).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d40 32 0x4a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 384).symm ?_
  rw [ptsToUninit_eq_uninitSlots16 sp 0x10d0 32 (by decide), oct_128_ptsTo sp 0x8b0 .full hprf_len]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  refine enter_ser_subAtom 313 0x5524 0xd0 e2PrfCopyZeroBytes ?_
  ntt768_chunk_steps to 0xd0
  refine exit_ser_subAtom 313 0x5524 0xd0 0x55f4 e2PrfCopyZeroBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (oct_128_ptsTo sp 0x3cc0 .full hprf_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8b0 .full hprf_len).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := prfE2) ?_; rw [hprf_len]
  refine rw_sep_at (sp_uninit_split sp 0x8b0 128 0x7a0).symm ?_
  refine forget_zero8_sp sp 0x10d0 ?_; refine forget_zero8_sp sp 0x1150 ?_
  refine forget_zero8_sp sp 0x11d0 ?_; refine forget_zero8_sp sp 0x1250 ?_
  refine rw_sep_at (sp_uninit_split sp 0x11d0 128 128).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x1150 128 256).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 384).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb1
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_e2_cbd2_loop rb1 hsp_align hprf_len rfl rfl rfl rfl fun rbL hspL hx26L hx29L => ?_)
  refine forget_ptsTo_at (addr := sp + 0x3cc0#64) (bs := prfE2) ?_; rw [hprf_len]
  refine rw_sep_at (sp_uninit_split sp 0x3cc0 128 0x4c0).symm ?_
  generalize neonCbd2Poly16 prfE2 = e2 at hSpecE2 ⊢
  have hrepE2 : PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) := by
    rw [hprf_def]; exact hSpecE2.2
  refine (hcont rbL e2 hspL hx26L hx29L hSpecE2.1 hrepE2).mono_pre ?_
  generalize polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) = sOut
  sep_frame

private theorem step_ser_e2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rb' : MachineRegs) (e2 : Poly16),
      rb'.sp = sp → rb'.x19 = sp + 0x8b0#64 → rb'.x26 = rb.x26 → rb'.x29 = sp + 0x4240#64 →
      PolyBounded16 2 e2 →
      PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp remCap ∗
          e2SpillSlots sp (PolyVec128 e2) ∗ ptsToUninit (sp + 0x720#64) 0x190 ∗
          ptsTo (sp + 0x8b0#64) .full (List.replicate 1536 0#8) ∗
          ptsToUninit (sp + 0xeb0#64) 0x420 ∗ ptsToUninit (sp + 0x3090#64) 48 ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post := by
  refine step_ser_e2_prf_cbd2 rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rbL e2 hspL hx26L hx29L hbndE2 hrepE2 => ?_
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hb_8b0_1536 := sp_off_bnd hsp_bnd 0x8b0 1536
  rw [show rbL = { rbL with sp := sp, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbL; simp_all]
  rw [split_e2_spill_dst sp]
  dsimp only [polySlots128, vecSlotsFrom, uninitSlots16, Nat.reduceAdd, Nat.add_zero]
  refine enter_ser_subAtom 314 0x5b38 0x110 e2SpillBytes ?_
  ntt768_chunk_steps to 0x110
  refine exit_ser_subAtom 314 0x5b38 0x110 0x5c48 e2SpillBytes rfl ?_
  simp only [hadd_norm]
  have hfold_src : vecSlotsFrom (sp + 0x10d0#64) .full (PolyVec128 e2) 0 0 32 =
      polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) := rfl
  dsimp only [vecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_src
  refine rw_sep_at hfold_src ?_; refine forget_polySlots128 (sp + 0x10d0#64) (PolyVec128 e2) ?_
  refine forget_cbd2CstSlots sp ?_
  refine rw_sep_at (sp_uninit_split sp 0x720 0x30 0x160).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 0x820 0x200).symm ?_
  rw [sp_uninit_split sp 0x8b0 1536 0x420]
  refine rw_sep_at (fold_e2SpillSlots sp (PolyVec128 e2)) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb2
  refine step_p3_memset hpl rb2 (sp := sp) (dst := sp + 0x8b0#64) (cap := remCap) (len := 1536)
    (off := 0x5c48) hpl.ven_5c48 hsp_align hb_8b0_1536 (hcont := fun rbM hcsM => ?_)
  have hspM : rbM.sp = sp := hcsM.sp_eq; have hx19M : rbM.x19 = sp + 0x8b0#64 := hcsM.x19_eq
  have hx26M : rbM.x26 = rb.x26 := hcsM.x26_eq; have hx29M : rbM.x29 = sp + 0x4240#64 := hcsM.x29_eq
  refine (hcont rbM e2 hspM hx19M hx26M hx29M hbndE2 hrepE2).mono_pre ?_
  generalize e2SpillSlots sp (PolyVec128 e2) = se2
  sep_frame

attribute [local irreducible] polySlots128 e2SpillSlots

/-- Combined Phase 3 (`+0x4bfc .. +0x5c4c` of `encapsulate1SerializedAtom`): samples `e1[0..2]`
and `e2` via `SHAKE-256` PRF and NEON `cbd2`, spills `e2` into `e2SpillSlots sp (PolyVec128 e2)`,
and zeroes `u` (`1,536` B at `sp + 0x8b0`). -/
theorem step_ser_phase3_e1e2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rb' : MachineRegs) (e1_0 e1_1 e1_2 e2 : Poly16),
      rb'.sp = sp → rb'.x19 = sp + 0x8b0#64 → rb'.x26 = rb.x26 → rb'.x29 = sp + 0x4240#64 →
      let e1 := sampleVecCbd2 3 coins 3
      let e2Spec := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
      (PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 ∧ PolyBounded16 2 e2) →
      (PolyRepresents e1_0 (e1.getD 0 zeroPoly) ∧
        PolyRepresents e1_1 (e1.getD 1 zeroPoly) ∧
        PolyRepresents e1_2 (e1.getD 2 zeroPoly) ∧
        PolyRepresents e2 e2Spec) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp remCap ∗
          e2SpillSlots sp (PolyVec128 e2) ∗
          ptsToUninit (sp + 0x720#64) 0x190 ∗
          ptsTo (sp + 0x8b0#64) .full (List.replicate 1536 0#8) ∗
          ptsToUninit (sp + 0xeb0#64) 0x420 ∗
          ptsToUninit (sp + 0x3090#64) 48 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗
          polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  refine step_ser_e1 rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rb1 e1_0 e1_1 e1_2 hsp1 hx26_1 hx29_1 hbnd1 hrep1 => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_e2 rb1 hpl hk hsp_align hsp_bnd hcap hsp1 hx29_1 hcoins
      fun rb' e2 hsp' hx19' hx26' hx29' hbnd2 hrep2 => ?_)
  refine (hcont rb' e1_0 e1_1 e1_2 e2 hsp' hx19' (hx26'.trans hx26_1) hx29'
    ⟨hbnd1.1, hbnd1.2.1, hbnd1.2.2, hbnd2⟩ ⟨hrep1.1, hrep1.2.1, hrep1.2.2, hrep2⟩).mono_pre ?_
  generalize polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) = s0
  generalize polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) = s1
  generalize polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) = s2
  generalize e2SpillSlots sp (PolyVec128 e2) = se2
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2
