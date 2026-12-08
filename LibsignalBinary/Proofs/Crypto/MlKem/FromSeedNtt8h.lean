/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# `sHat` Binomial NTT Layer 7 & Stages `8h` Stepper (`FromSeedNtt8h`)

4-slice `AutoFastNttStepper.fast_binom_steps` stepper for `sHat` (`+0x3dd0 .. +0x4a60`)
binomial NTT Layer 7 + Stages `8h` (`vCnt = 8, 4, 2, 1`) in `generate_keypair_compressed`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8h

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs SimdRegs Reaches emp ptsTo regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom vecSlotsFrom vecSlotsFrom_eq_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (generateKeypairAtom_len poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecBinomAfter8 vecBinomLayer7 vecStage8h)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (cbdCstNtt)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (SLoopInv)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (sub_pc_adv_gen sub_pc_enter_gen)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

private def bnSlotsFrom (base : BitVec 64) (u : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (bnAt u k)) ∗
    bnSlotsFrom base u (startOff + 16) (k + 1) n

set_option maxRecDepth 262144 in
private theorem ptsTo_poly32_eq_bnSlots (base : BitVec 64) (off : Nat) (u : Fin 32 → BitVec 128)
    (h : off + 512 ≤ 2 ^ 64 := by decide) :
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) = bnSlotsFrom base u off 0 32 := by
  have hv := vecSlotsFrom_eq_ptsTo base .full u off 0 32 h
  change vecSlotsFrom base .full u off 0 32 =
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) at hv
  exact hv.symm

private theorem ptsTo_poly32_out_eq_bnSlots (outPtr : BitVec 64) (u : Fin 32 → BitVec 128) :
    ptsTo outPtr .full (poly32Bytes u) = bnSlotsFrom outPtr u 0 0 32 := by
  have h := ptsTo_poly32_eq_bnSlots outPtr 0 u
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

private theorem pack_slots23_600 {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ s23' : Fin 32 → BitVec 128, Reaches onExit pc (vecSlotsFrom sp .full s23' 0x600 0 23 ∗ R) post) :
    Reaches onExit pc
      (ptsTo (sp + 0x600#64) .full (leBytes128 a0) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 a1) ∗
       ptsTo (sp + 0x620#64) .full (leBytes128 a2) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 a3) ∗
       ptsTo (sp + 0x640#64) .full (leBytes128 a4) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 a5) ∗
       ptsTo (sp + 0x660#64) .full (leBytes128 a6) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 a7) ∗
       ptsTo (sp + 0x680#64) .full (leBytes128 a8) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 a9) ∗
       ptsTo (sp + 0x6a0#64) .full (leBytes128 a10) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 a11) ∗
       ptsTo (sp + 0x6c0#64) .full (leBytes128 a12) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 a13) ∗
       ptsTo (sp + 0x6e0#64) .full (leBytes128 a14) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 a15) ∗
       ptsTo (sp + 0x700#64) .full (leBytes128 a16) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 a17) ∗
       ptsTo (sp + 0x720#64) .full (leBytes128 a18) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 a19) ∗
       ptsTo (sp + 0x740#64) .full (leBytes128 a20) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 a21) ∗
       ptsTo (sp + 0x760#64) .full (leBytes128 a22) ∗ R) post := by
  let s : Fin 32 → BitVec 128 := fun k => match k.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | 15 => a15
    | 16 => a16 | 17 => a17 | 18 => a18 | 19 => a19 | 20 => a20 | 21 => a21 | 22 => a22
    | _ => 0#128
  refine Reaches.mono_pre ?_ (h s)
  dsimp only [vecSlotsFrom, s]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  invntt_frame

set_option maxRecDepth 8192 in
private def s0Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3dd0 0x26c
set_option maxRecDepth 8192 in
private def s1Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x403c 0x2f8
set_option maxRecDepth 8192 in
private def sMidBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4334 0x1c
set_option maxRecDepth 8192 in
private def s2Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4350 0x380
set_option maxRecDepth 8192 in
private def s3Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x46d0 0x390

private theorem cal_s0 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded (subAtom 8101 s0Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3dd0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8101) (start := 0x3dd0) (len := 0x26c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide +kernel)
private theorem cal_s1 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded (subAtom 8102 s1Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x403c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8102) (start := 0x403c) (len := 0x2f8) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide +kernel)
private theorem cal_sMid (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded (subAtom 8105 sMidBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x4334#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8105) (start := 0x4334) (len := 0x1c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide +kernel)
private theorem cal_s2 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded (subAtom 8103 s2Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x4350#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8103) (start := 0x4350) (len := 0x380) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide +kernel)
private theorem cal_s3 (pl : LinkPlacement) : CodeAtomLoaded generateKeypairAtom pl ⊢ CodeAtomLoaded (subAtom 8104 s3Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x46d0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8104) (start := 0x46d0) (len := 0x390) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide +kernel)

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
/-- Combined `sHat` Layer 7 + Stages `8h` (`+0x3dd0 .. +0x4a60`). -/
theorem step_ntt8hS {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {v s23 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hinv : SLoopInv sp zetaAddr rb)
    (hout : (sp + 0x2110#64) + (rb.x1 <<< 9) = outPtr)
    (hcont : ∀ (s23' : Fin 32 → BitVec 128) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4a60#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x1 := outPtr, x3 := 0#64, x9 := rb.x8, fpsr := fpEnd, simd := simdEnd } ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
         cbdCstNtt sp ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes v) ∗
         vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3dd0#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
       cbdCstNtt sp ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rw [show sp + 0x4410#64 = sp + BitVec.ofNat 64 0x4410 from rfl,
      ptsTo_poly32_eq_bnSlots sp 0x4410 v, ptsTo_poly32_out_eq_bnSlots outPtr out0]
  dsimp only [cbdCstNtt, vecSlotsFrom, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx29 hx0 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hx28 hx30 hout ⊢
  cases hsp.symm
  subst hx29 hx0 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hx28 hx30
  apply with_sub_front (cal_s0 pl); conv => arg 2; rw [sub_pc_enter_gen generateKeypairAtom pl 8101 s0Bytes 0x3dd0#64]
  fast_binom_steps to 0x26c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen generateKeypairAtom pl 8101 s0Bytes 0x3dd0#64 0x26c#64 0x403c#64 rfl]
  apply with_sub_front (cal_s1 pl); conv => arg 2; rw [sub_pc_enter_gen generateKeypairAtom pl 8102 s1Bytes 0x403c#64]
  fast_binom_steps to 0x2f8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen generateKeypairAtom pl 8102 s1Bytes 0x403c#64 0x2f8#64 0x4334#64 rfl]
  apply with_sub_front (cal_sMid pl); conv => arg 2; rw [sub_pc_enter_gen generateKeypairAtom pl 8105 sMidBytes 0x4334#64]
  ntt768_chunk_steps (latch := false) to 0x1c
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.rfl : _ ⊢ CodeAtomLoaded (subAtom 8105 sMidBytes) _ ∗ regsOwn _ ∗ CodeAtomLoaded generateKeypairAtom pl ∗ _) ?_
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen generateKeypairAtom pl 8105 sMidBytes 0x4334#64 0x1c#64 0x4350#64 rfl]
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth]
  rw [hout]
  apply with_sub_front (cal_s2 pl); conv => arg 2; rw [sub_pc_enter_gen generateKeypairAtom pl 8103 s2Bytes 0x4350#64]
  fast_binom_steps to 0x380
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen generateKeypairAtom pl 8103 s2Bytes 0x4350#64 0x380#64 0x46d0#64 rfl]
  apply with_sub_front (cal_s3 pl); conv => arg 2; rw [sub_pc_enter_gen generateKeypairAtom pl 8104 s3Bytes 0x46d0#64]
  fast_binom_steps to 0x390
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen generateKeypairAtom pl 8104 s3Bytes 0x46d0#64 0x390#64 0x4a60#64 rfl]
  apply bind_regs2; intro rb' hrb'
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.rfl : _ ⊢
    ptsTo (sp + 0x600#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x620#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x640#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x660#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x680#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6a0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6c0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6e0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x700#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x720#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x740#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x760#64) .full (leBytes128 _) ∗ _) ?_
  refine pack_slots23_600 fun s23' => ?_
  have hc := hcont s23' rb'.fpsr rb'.simd (by rw [hrb']) (by rw [hrb'])
  subst hrb'
  dsimp only at hc
  rw [show sp + 0x4410#64 = sp + BitVec.ofNat 64 0x4410 from rfl,
      ptsTo_poly32_eq_bnSlots sp 0x4410 v, ptsTo_poly32_out_eq_bnSlots outPtr (vecBinomAfter8 v)] at hc
  dsimp only [cbdCstNtt, vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (AtomSep.Entails.trans (by invntt_frame : _ ⊢ CodeAtomLoaded (subAtom 8105 sMidBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x4334#64)) ∗ CodeAtomLoaded generateKeypairAtom pl ∗ _) (AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _))) hc

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8h
