/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Unrolled NEON Forward `NTT` Stages 1–5 (`Decaps768DecodeNtt15`)

Proves the unrolled 5-stage whole-vector Montgomery forward `NTT` block (`step_ntt15`,
`[0x06dc .. 0x14a4]`, `882` instructions = `3528` B) across four relocation-free sub-atoms via
`AutoFastNttStepper.fast_binom_steps` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt15

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp emp ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off3d0Atom
   rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonNttStage16 simdMontMul8h nttLayer8hVecPair)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len vec32SlotsFrom vec16PairsFrom vec16PairsFrom_eq_slots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (neonNttStage16_size nttStage8h_vec_pair)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecStage8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

@[expose] def Ntt15HighSpills (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x840#64) .full (leBytes128 (dup8x16 0xbeca#16)) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dup8x16 0x6e1f#16)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dup8x16 0x011f#16)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dup8x16 0xcf8e#16)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dup8x16 0x058e#16)) ∗ ptsTo (sp + 0x890#64) .full (leBytes128 (dup8x16 0x34d5#16)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dup8x16 0x05d5#16)) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dup8x16 0x0313#16)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (dup8x16 0xfa13#16)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (dup8x16 0x3999#16)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 0xfe99#16)) ∗ ptsTo (sp + 0x900#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (dup8x16 0x7b0a#16)) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dup8x16 0xfd0a#16)) ∗
  ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

@[expose] def Ntt15ConstStack (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗ Ntt15HighSpills sp

theorem cst16_off3d0_eq_leBytes128 :
    libcrux_ml_kem_cst16_off3d0Atom.bytes = leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) := by decide

attribute [local irreducible] vecStage8h PolyVec128 neonNttStage16 simdAdd8h simdSub8h simdMontMul8h

private theorem vecStage8h_eq_polyVec128 {len dVec kInit : Nat} {p : Poly16}
    (hp : p.size = 256)
    (hStage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (hkMax : kInit + 16 / dVec ≤ 128) :
    vecStage8h dVec kInit (PolyVec128 p) = PolyVec128 (neonNttStage16 len kInit p).1 := by
  funext ⟨idx, hidx⟩
  have hblk : idx / (2 * dVec) < 16 / dVec := by rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hlo : (idx % (2 * dVec)) % dVec < dVec := by rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hk : kInit + idx / (2 * dVec) < 128 := by rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hvLo : idx / (2 * dVec) * 2 * dVec + (idx % (2 * dVec)) % dVec < 32 := by rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hvHi : idx / (2 * dVec) * 2 * dVec + (idx % (2 * dVec)) % dVec + dVec < 32 := by rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hpair := nttStage8h_vec_pair (kInit := kInit) hp rfl hStage (idx / (2 * dVec)) ((idx % (2 * dVec)) % dVec) hblk hlo hk hvLo hvHi
  unfold vecStage8h nttLayer8hVecPair; dsimp only
  by_cases hlt : idx % (2 * dVec) < dVec
  · have hlt32 : idx + dVec < 32 := by rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    simp only [hlt, hlt32, ↓reduceIte, ↓reduceDIte]
    have h1 : (⟨idx / (2 * dVec) * 2 * dVec + (idx % (2 * dVec)) % dVec, hvLo⟩ : Fin 32) = ⟨idx, hidx⟩ := by
      apply Fin.ext; dsimp only; rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have h2 : (⟨idx / (2 * dVec) * 2 * dVec + (idx % (2 * dVec)) % dVec + dVec, hvHi⟩ : Fin 32) = ⟨idx + dVec, hlt32⟩ := by
      apply Fin.ext; dsimp only; rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hp1 := hpair.1; rw [h1, h2] at hp1; exact hp1
  · simp only [hlt, ↓reduceIte]
    have h1 : (⟨idx / (2 * dVec) * 2 * dVec + (idx % (2 * dVec)) % dVec, hvLo⟩ : Fin 32) = ⟨idx - dVec, by omega⟩ := by
      apply Fin.ext; dsimp only; rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have h2 : (⟨idx / (2 * dVec) * 2 * dVec + (idx % (2 * dVec)) % dVec + dVec, hvHi⟩ : Fin 32) = ⟨idx, hidx⟩ := by
      apply Fin.ext; dsimp only; rcases hStage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hp3 := hpair.2.2; rw [h1, h2] at hp3; exact hp3

private def bnSlotsFrom0 (base : BitVec 64) (v : Fin 32 → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => emp
  | k, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (16 * k)) .full (leBytes128 (bnAt v k)) ∗
      bnSlotsFrom0 base v (k + 1) n

set_option maxRecDepth 262144 in
private theorem vec16Pairs_eq_bnSlots0 (base : BitVec 64) (v : Fin 32 → BitVec 128) :
    vec16PairsFrom base .full v 0 16 = bnSlotsFrom0 base v 0 32 := by
  rw [vec16PairsFrom_eq_slots16 base .full v 0 16 (by decide)]
  have haux : ∀ k n, vec32SlotsFrom base .full v k n = bnSlotsFrom0 base v k n := by
    intro k n
    induction n generalizing k with
    | zero => rfl
    | succ m ih => dsimp only [vec32SlotsFrom, bnSlotsFrom0, bnAt]; rw [ih (k + 1)]
  exact haux 0 32

attribute [local irreducible] bnAt

set_option maxRecDepth 8192 in
private def d15s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x06dc 0x370
set_option maxRecDepth 8192 in
private def d15s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0a4c 0x370
set_option maxRecDepth 8192 in
private def d15s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0dbc 0x370
set_option maxRecDepth 8192 in
private def d15s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x112c 0x378

private theorem cal_d15s0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8330 d15s0) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x06dc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8330) (start := 0x06dc) (len := 0x370) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_d15s1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8331 d15s1) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x0a4c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8331) (start := 0x0a4c) (len := 0x370) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_d15s2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8332 d15s2) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x0dbc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8332) (start := 0x0dbc) (len := 0x370) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_d15s3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8333 d15s3) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x112c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8333) (start := 0x112c) (len := 0x378) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
/-- Parent-atom contract `[0x06dc .. 0x14a4]` for Stages 1–5 of `ct1` forward NEON `NTT`. -/
theorem step_ntt15 {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs} {sp x21 x23 : BitVec 64} {p0 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp} (hp0 : p0.size = 256)
    (hsp_align : sp.toNat % 16 = 0) (_hx21_align : x21.toNat % 16 = 0)
    (_hsp_bnd : sp.toNat + 0x950 ≤ 2 ^ 64) (_hx21_bnd : x21.toNat + 0x200 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx21 : rb.x21 = x21) (hx23 : rb.x23 = x23)
    (hNext : ∀ (s5 : Poly16) (rb1 : MachineRegs),
      s5.size = 256 →
      s5 = (neonNttStage16 8 16 (neonNttStage16 16 8 (neonNttStage16 32 4 (neonNttStage16 64 2 (neonNttStage16 128 1 p0).1).1).1).1).1 →
      rb1.sp = sp → rb1.x8 = 0#64 → rb1.x9 = x23 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = x21 → rb1.x22 = rb.x22 → rb1.x23 = x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 →
      rb1.x26 = rb.x26 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 →
      rb1.simd.v8 = dup8x16 0x0d01#16 → rb1.simd.v9 = rb.simd.v9 →
      rb1.simd.v10 = rb.simd.v10 → rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb1 ∗
          Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (PolyVec128 s5) 0 16 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗
        Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (PolyVec128 p0) 0 16 ∗ R) post := by
  set s1 := (neonNttStage16 128 1 p0).1
  set s2 := (neonNttStage16 64 2 s1).1
  set s3 := (neonNttStage16 32 4 s2).1
  set s4 := (neonNttStage16 16 8 s3).1
  set s5 := (neonNttStage16 8 16 s4).1
  have hp1 := neonNttStage16_size (len := 128) 1 hp0 (by decide) (by decide)
  have hp2 := neonNttStage16_size (len := 64) 2 hp1 (by decide) (by decide)
  have hp3 := neonNttStage16_size (len := 32) 4 hp2 (by decide) (by decide)
  have hp4 := neonNttStage16_size (len := 16) 8 hp3 (by decide) (by decide)
  have hp5 := neonNttStage16_size (len := 8) 16 hp4 (by decide) (by decide)
  have hfin_out : vecStage8h 1 16 (vecStage8h 2 8 (vecStage8h 4 4 (vecStage8h 8 2 (vecStage8h 16 1 (PolyVec128 p0))))) = PolyVec128 s5 := by
    rw [vecStage8h_eq_polyVec128 hp0 (Or.inl ⟨rfl, rfl⟩) (by decide),
        vecStage8h_eq_polyVec128 hp1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide),
        vecStage8h_eq_polyVec128 hp2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide),
        vecStage8h_eq_polyVec128 hp3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by decide),
        vecStage8h_eq_polyVec128 hp4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by decide)]
  unfold Ntt15ConstStack Ntt15HighSpills
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ ptsToUninit (sp + BitVec.ofNat 64 (16 * 147)) (16 * 1) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 sp 147 1 (by decide) fun f93 => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ ptsToUninit (sp + BitVec.ofNat 64 (16 * 148)) (16 * 1) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 sp 148 1 (by decide) fun f94 => ?_
  rw [vec16Pairs_eq_bnSlots0 x21 (PolyVec128 p0)]
  dsimp only [Encaps1SampleBase.rawSlots16, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_emp]
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗
    ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
    ptsTo (sp + 0x840#64) .full (leBytes128 (dup8x16 0xbeca#16)) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dup8x16 0x6e1f#16)) ∗
    ptsTo (sp + 0x860#64) .full (leBytes128 (dup8x16 0x011f#16)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dup8x16 0xcf8e#16)) ∗
    ptsTo (sp + 0x880#64) .full (leBytes128 (dup8x16 0x058e#16)) ∗ ptsTo (sp + 0x890#64) .full (leBytes128 (dup8x16 0x34d5#16)) ∗
    ptsTo (sp + 0x8a0#64) .full (leBytes128 (dup8x16 0x05d5#16)) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dup8x16 0x0313#16)) ∗
    ptsTo (sp + 0x8c0#64) .full (leBytes128 (dup8x16 0xfa13#16)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (dup8x16 0x3999#16)) ∗
    ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 0xfe99#16)) ∗ ptsTo (sp + 0x900#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
    ptsTo (sp + 0x910#64) .full (leBytes128 (dup8x16 0x7b0a#16)) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dup8x16 0xfd0a#16)) ∗
    ptsTo (sp + 0x930#64) .full (leBytes128 (f93 147)) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 (f94 148)) ∗
    bnSlotsFrom0 x21 (PolyVec128 p0) 0 32 ∗ R) ?_
  dsimp only [bnSlotsFrom0, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  have h3d0 : word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 = 0x03020302030203020100010001000100#128 := by decide
  rw [h3d0]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, rx21, x22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx21 hx23 ⊢
  cases hsp.symm; cases hx21.symm; cases hx23.symm
  apply with_sub_front (cal_d15s0 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8330 d15s0 0x06dc#64]
  fast_binom_steps to 0x370
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8330 d15s0 0x06dc#64 0x370#64 0x0a4c#64 rfl]
  apply with_sub_front (cal_d15s1 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8331 d15s1 0x0a4c#64]
  fast_binom_steps to 0x370
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8331 d15s1 0x0a4c#64 0x370#64 0x0dbc#64 rfl]
  apply with_sub_front (cal_d15s2 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8332 d15s2 0x0dbc#64]
  fast_binom_steps to 0x370
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8332 d15s2 0x0dbc#64 0x370#64 0x112c#64 rfl]
  apply with_sub_front (cal_d15s3 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8333 d15s3 0x112c#64]
  fast_binom_steps to 0x378
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8333 d15s3 0x112c#64 0x378#64 0x14a4#64 rfl]
  apply bind_regs2; intro rb1 hrb1
  sponge_free_range sp 0x930 0x940
  sponge_free_range sp 0x940 0x950
  have hc := hNext s5 rb1 hp5 rfl (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
    (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
    (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]; exact h3d0.symm) (by rw [hrb1])
    (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
  rw [vec16Pairs_eq_bnSlots0 x21 (PolyVec128 s5), ← hfin_out] at hc
  dsimp only [Ntt15ConstStack, Ntt15HighSpills, bnSlotsFrom0, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hc
  rw [h3d0] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt15
