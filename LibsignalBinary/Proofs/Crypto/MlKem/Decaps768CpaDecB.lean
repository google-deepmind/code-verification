/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecA -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecDot
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# ML-KEM-768 `decapsulate_compressed_key` CPA-Dec Part B (`Decaps768CpaDecB`)

Proves `step_ser1` (`+0x388c -> +0x3978`: `compress_1 + serialize_1` into `32` bytes),
`step_cpaDec_mPrime` (`+0x1940 -> +0x3978`: 3-way NTT dot product + `InvNTT(w)` + `v - w` +
`compress_1 + serialize_1` producing `m' = indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs)`
at `sp + 0x5160`), and `step_tHat_loop2` (`+0x3f4c -> +0x3fac`: `t_hat[2]` mod-`3329`
`deserialize_12` loop) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecB

open Arm64 (leBytes16 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails MachineRegs Reaches StackBelow emp regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
  libcrux_ml_kem_cst16_off410Atom libcrux_ml_kem_cst16_off410AtomId
  libcrux_ml_kem_cst16_off420Atom libcrux_ml_kem_cst16_off420AtomId)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 polyNtt byteDecodeMod bytesToPoly16 decodeAndDecompress
  indCpaDecrypt neonPolyNttMul16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents polyAdd16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (vecDotNtt_canonical)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress1PreShift8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (neonSerialize1MsbHalf)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len Decaps768Placement Decaps768LoadedCtx
  Decaps768RodataCtx Decaps768RodataMisc16Ctx reaches_with_subCtx reaches_forget_ptsTo
  poly16ToBytes poly16ToBytes_length poly16ToBytes_bytesToPoly16
  vec16PairsFrom ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  decapsNeon_len subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice
  shiftPlSub_atomAddr_ne with_decaps_subAtom with_decaps_subAtomRel)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase (
  bind_regs_after_ctx vec16PairsFrom_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  vecDot3_polyAdd16_spec cpaDecDiff16 ser1ChunkAt ser1ChunkAt_length cpaDec_compress1_eq_polySub)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecDot (cpaDecDotExitRegs step_cpaDec_dot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW (invNttWExitRegs step_invNtt_w)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (rodata16_align_bound step_decaps_memcpy)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecA (
  chunkPrefixBytes chunkPrefixBytes_zero chunkPrefixBytes_eq_flatten_range
  ptsTo_chunkPrefixBytes_snoc iter16_down indCpaDecrypt_3_10_4_eq indCpaDecrypt_3_10_4_length
  sp_off_bound exit_subAtom_clean word32OfBytesLE_of_slice4 step_cpaSub)

/-! ## 1. `compress_1 + serialize_1` Loop (`+0x388c -> +0x3978`) -/

section Ser1
attribute [local irreducible] Decaps768LoadedCtx PolyVec128

private def ser1Mc1Bytes : List (BitVec 8) := kyber_slice_bytes% decapsulateNeonAtom 0x388c 0x24
private def ser1Mc2Bytes : List (BitVec 8) := kyber_slice_bytes% decapsulateNeonAtom 0x38b4 0x14
private def ser1SetupBytes : List (BitVec 8) := kyber_slice_bytes% decapsulateNeonAtom 0x38cc 0x34
private def ser1SetupRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x38cc 0x34
private def ser1LoopBytes : List (BitVec 8) := kyber_slice_bytes% decapsulateNeonAtom 0x3900 0x78

private theorem hw_call_38b0 :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0x38b0 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [word32OfBytesLE_of_slice4 (s4 := kyber_slice_bytes% decapsulateNeonAtom 0x38b0 4) rfl]; decide

private theorem hw_call_38c8 :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0x38c8 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [word32OfBytesLE_of_slice4 (s4 := kyber_slice_bytes% decapsulateNeonAtom 0x38c8 4) rfl]; decide

private theorem ser1Mc1_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 422 ser1Mc1Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x388c)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x24) rfl (by decide) (by decide) (by decide) (by rw [decapsNeon_len]; omega) (by decide)

private theorem ser1Mc2_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 423 ser1Mc2Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x38b4)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x14) rfl (by decide) (by decide) (by decide) (by rw [decapsNeon_len]; omega) (by decide)

private theorem ser1Setup_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtomRel 424 ser1SetupBytes ser1SetupRelocs) (shiftPlSub pl (subRelId 424) decapsulateNeonAtom.id 0x38cc) :=
  codeAtomLoaded_subslice (len := 0x34) rfl rfl (by decide) (by decide) (by decide) (by rw [decapsNeon_len]; omega)

private theorem ser1Loop_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 425 ser1LoopBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x3900)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x78) rfl (by decide) (by decide) (by decide) (by rw [decapsNeon_len]; omega) (by decide)

private theorem roData_off410_420 (pl : LinkPlacement) :
    let plSub := shiftPlSub pl (subRelId 424) decapsulateNeonAtom.id 0x38cc
    Decaps768LoadedCtx pl ⊢
      ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off410AtomId) .discarded (leBytes128 0xfff8fff7fff6fff5fff4fff3fff2fff1#128) ∗
      ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off420AtomId) .discarded (leBytes128 0x00800040002000100008000400020001#128) := by
  intro plSub
  have hex410 := Carbon.ObjLink.roDataAtomLoaded_extract_slice (atom := libcrux_ml_kem_cst16_off410Atom) (pl := pl) (off := 0) (len := 16) (by decide) rfl rfl
  have hex420 := Carbon.ObjLink.roDataAtomLoaded_extract_slice (atom := libcrux_ml_kem_cst16_off420Atom) (pl := pl) (off := 0) (len := 16) (by decide) rfl rfl
  rw [BitVec.add_zero, show libcrux_ml_kem_cst16_off410Atom.id = libcrux_ml_kem_cst16_off410AtomId from rfl,
      ← shiftPlSub_atomAddr_ne pl (subRelId 424) decapsulateNeonAtom.id libcrux_ml_kem_cst16_off410AtomId 0x38cc (by decide)] at hex410
  rw [BitVec.add_zero, show libcrux_ml_kem_cst16_off420Atom.id = libcrux_ml_kem_cst16_off420AtomId from rfl,
      ← shiftPlSub_atomAddr_ne pl (subRelId 424) decapsulateNeonAtom.id libcrux_ml_kem_cst16_off420AtomId 0x38cc (by decide)] at hex420
  have hpull : Decaps768LoadedCtx pl ⊢ RODataAtomLoaded libcrux_ml_kem_cst16_off410Atom pl ∗ RODataAtomLoaded libcrux_ml_kem_cst16_off420Atom pl := by
    unfold Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx; sep_cancel
  exact Entails.trans hpull (Carbon.sepConj_mono hex410 hex420)

private theorem cmp16_bne_lt15 {c : Nat} (hc : c < 15) : (BitVec.ofNat 64 c + 1#64 != 16#64) = true :=
  (by decide : ∀ j : Fin 15, (BitVec.ofNat 64 j.val + 1#64 != 16#64) = true) ⟨c, hc⟩

private theorem cmp16_bne_eq15 : (BitVec.ofNat 64 15 + 1#64 != 16#64) = false := by decide

private theorem addr_mul2_eq_shl1 (outPtr : BitVec 64) {c : Nat} (hc : c < 16) :
    outPtr + BitVec.ofNat 64 (2 * c) = outPtr + (BitVec.ofNat 64 c <<< 1) :=
  congrArg (outPtr + ·) ((by decide : ∀ j : Fin 16, BitVec.ofNat 64 (2 * j.val) = (BitVec.ofNat 64 j.val <<< 1)) ⟨c, hc⟩)

private theorem uninitSlots2_split (base : BitVec 64) {c : Nat} (hc : c < 16) :
    uninitSlots base (2 * c) 2 (16 - c) = ptsToUninit (base + BitVec.ofNat 64 (2 * c)) 2 ∗ uninitSlots base (2 * (c + 1)) 2 (16 - (c + 1)) := by
  rw [show 16 - c = (16 - (c + 1)) + 1 by omega]; dsimp only [uninitSlots]; rw [Nat.mul_succ]

private theorem trunc32_zext64_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

private theorem trunc32_zext128_16 (x : BitVec 16) : (x.zeroExtend 128).truncate 32 = x.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hi]

private theorem bfi_zext32_strh_eq (h0 h1 : BitVec 16) :
    leBytes16 ((((((h0.zeroExtend 32).zeroExtend 64 &&& ~~~(BitVec.ofNat 64 16777215 <<< 8)) |||
      (((h1.zeroExtend 32).zeroExtend 64 &&& BitVec.ofNat 64 16777215) <<< 8)).truncate 32).zeroExtend 64).truncate 16) =
      [h0.truncate 8, h1.truncate 8] := by
  dsimp only [leBytes16]; simp only [List.cons.injEq, and_true]
  constructor <;> {
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  }

private abbrev SerCalleeEq (rb0 rb : MachineRegs) : Prop :=
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29

private theorem serCalleeEq_trans {a b c : MachineRegs}
    (h1 : SerCalleeEq a b) (h2 : SerCalleeEq b c) : SerCalleeEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2⟩

private theorem step_ser1_iter {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (diff16 : Poly16)
    {c : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16)
    (hx8 : rb0.x8 = BitVec.ofNat 64 c)
    (hx9 : rb0.x9 = sp + BitVec.ofNat 64 (0x2ed0 + 32 * c + 16))
    (hx19 : rb0.x19 = sp + 0x5160#64)
    (hv0 : rb0.simd.v0 = dup8x16 1664#16) (hv1 : rb0.simd.v1 = dup8x16 0xfcc0#16)
    (hv2 : rb0.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128)
    (hv3 : rb0.simd.v3 = 0x00800040002000100008000400020001#128)
    (hTaken : c < 15 → ∀ rb' : MachineRegs,
      rb'.sp = rb0.sp → rb'.x8 = BitVec.ofNat 64 (c + 1) →
      rb'.x9 = sp + BitVec.ofNat 64 (0x2ed0 + 32 * (c + 1) + 16) →
      rb'.x19 = sp + 0x5160#64 →
      rb'.simd.v0 = dup8x16 1664#16 → rb'.simd.v1 = dup8x16 0xfcc0#16 →
      rb'.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 →
      rb'.simd.v3 = 0x00800040002000100008000400020001#128 →
      SerCalleeEq rb0 rb' →
      Reaches onExit (plSub.atomAddr (subAtom 425 ser1LoopBytes).id + 0#64)
        (CodeAtomLoaded (subAtom 425 ser1LoopBytes) plSub ∗ regsOwn rb' ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 diff16) 0 16 ∗
          ptsTo (sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) (c + 1)) ∗
          uninitSlots (sp + 0x5160#64) (2 * (c + 1)) 2 (16 - (c + 1)) ∗ R) post)
    (hDone : c = 15 → ∀ rb' : MachineRegs,
      rb'.sp = rb0.sp → rb'.x19 = sp + 0x5160#64 → SerCalleeEq rb0 rb' →
      Reaches onExit (plSub.atomAddr (subAtom 425 ser1LoopBytes).id + 0x78#64)
        (CodeAtomLoaded (subAtom 425 ser1LoopBytes) plSub ∗ regsOwn rb' ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 diff16) 0 16 ∗
          ptsTo (sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr (subAtom 425 ser1LoopBytes).id + 0#64)
      (CodeAtomLoaded (subAtom 425 ser1LoopBytes) plSub ∗ regsOwn rb0 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 diff16) 0 16 ∗
        ptsTo (sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) c) ∗
        uninitSlots (sp + 0x5160#64) (2 * c) 2 (16 - c) ∗ R) post := by
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hd_split := vec16PairsFrom_split_at (sp + 0x2ed0#64) .full (PolyVec128 diff16) hc
  have hin_addr : (sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c) =
      sp + BitVec.ofNat 64 (0x2ed0 + 32 * c + 16 + 18446744073709551600) := by
    have hall : ∀ j : Fin 16,
        (0x2ed0#64 : BitVec 64) + BitVec.ofNat 64 (32 * j.val) =
          BitVec.ofNat 64 (0x2ed0 + 32 * j.val + 16 + 18446744073709551600) := by decide
    rw [BitVec.add_assoc, hall ⟨c, hc⟩]
  have hout_addr := addr_mul2_eq_shl1 (sp + 0x5160#64) hc
  rw [hd_split, uninitSlots2_split (sp + 0x5160#64) hc]
  conv in ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full _ => rw [hin_addr]
  conv in ptsToUninit ((sp + 0x5160#64) + BitVec.ofNat 64 (2 * c)) 2 => rw [hout_addr]
  have hrb0 : rb0 = { rb0 with
      x8 := BitVec.ofNat 64 c, x9 := sp + BitVec.ofNat 64 (0x2ed0 + 32 * c + 16),
      x19 := sp + 0x5160#64,
      simd := { rb0.simd with
        v0 := dup8x16 1664#16, v1 := dup8x16 0xfcc0#16,
        v2 := 0xfff8fff7fff6fff5fff4fff3fff2fff1#128,
        v3 := 0x00800040002000100008000400020001#128 } } := by
    cases rb0 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
    cases simd; dsimp only at hx8 hx9 hx19 hv0 hv1 hv2 hv3
    subst hx8 hx9 hx19 hv0 hv1 hv2 hv3; rfl
  rw [hrb0]
  decaps_fast_steps to 0x74
  have hc_mod : c % 16 = c := Nat.mod_eq_of_lt hc
  have hser_fold :
      [ (neonSerialize1MsbHalf (neonCompress1PreShift8h (PolyVec128 diff16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩))).truncate 8,
        (neonSerialize1MsbHalf (neonCompress1PreShift8h (PolyVec128 diff16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩))).truncate 8 ] =
      ser1ChunkAt diff16 c := by
    unfold ser1ChunkAt; simp only [hc_mod, hm0, hm1]
  conv in ptsTo ((sp + 0x5160#64) + (BitVec.ofNat 64 c <<< 1)) .full _ =>
    rw [← hout_addr]
    simp only [
      show (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false from rfl,
      show (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.SBFM) = false from rfl,
      show Nat.shiftLeft 1 24 - 1 = 16777215 from rfl,
      Bool.false_eq_true, ↓reduceIte, trunc32_zext64_32, trunc32_zext128_16, bfi_zext32_strh_eq]
    change ptsTo ((sp + 0x5160#64) + BitVec.ofNat 64 (2 * c)) .full
      [ (neonSerialize1MsbHalf (neonCompress1PreShift8h (PolyVec128 diff16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩))).truncate 8,
        (neonSerialize1MsbHalf (neonCompress1PreShift8h (PolyVec128 diff16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩))).truncate 8 ]
    rw [hser_fold]
  conv in ptsTo (sp + BitVec.ofNat 64 (0x2ed0 + 32 * c + 16 + 18446744073709551600)) .full _ =>
    rw [← hin_addr]
  have hmerge_out := ptsTo_chunkPrefixBytes_snoc (sp + 0x5160#64) (ser1ChunkAt diff16)
    (ser1ChunkAt_length diff16) c (by omega)
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have heq : c = 15 := by omega
      subst heq; exact Bool.false_ne_true (cmp16_bne_eq15.symm.trans hbr)
    apply bind_regs_after_ctx; intro rb1 hrb1
    have hx8_next : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by rw [← BitVec.ofNat_add]
    have hx9_next : (sp + BitVec.ofNat 64 (0x2ed0 + 32 * c + 16)) + 0x20#64 =
        sp + BitVec.ofNat 64 (0x2ed0 + 32 * (c + 1) + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 0x2ed0 + 32 * c + 16 + 32 = 0x2ed0 + 32 * (c + 1) + 16 by omega]
    refine Reaches.mono_pre ?_
      (hTaken hc15 rb1 (by subst hrb1; rfl) (by subst hrb1; exact hx8_next)
        (by subst hrb1; exact hx9_next) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    rw [hd_split]
    refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
      (ptsTo (sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) c) ∗
        ptsTo ((sp + 0x5160#64) + BitVec.ofNat 64 (2 * c)) .full (ser1ChunkAt diff16 c)) ∗ _) ?_
    rw [hmerge_out]; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp16_bne_lt15 (by omega)))
    apply bind_regs_after_ctx; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hDone hc15 rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    rw [hd_split]; subst hc15
    rw [show uninitSlots (sp + 0x5160#64) (2 * (15 + 1)) 2 (16 - (15 + 1)) = emp from rfl]
    refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
      (ptsTo (sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) 15) ∗
        ptsTo ((sp + 0x5160#64) + BitVec.ofNat 64 (2 * 15)) .full (ser1ChunkAt diff16 15)) ∗ _) ?_
    rw [hmerge_out]; sep_perm

theorem step_ser1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64} {cap : Nat}
    (diff16 invW16 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hbnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hNext : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x19 = sp + 0x5160#64 → rb1.x20 = sp + 0x2ed0#64 →
      rb1.x21 = rb0.x21 ∧ rb1.x22 = rb0.x22 ∧ rb1.x23 = rb0.x23 ∧ rb1.x24 = rb0.x24 ∧
        rb1.x25 = rb0.x25 ∧ rb1.x26 = rb0.x26 ∧ rb1.x27 = rb0.x27 ∧ rb1.x28 = rb0.x28 ∧
        rb1.x29 = rb0.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3978#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp cap ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗
          ptsTo (sp + 0x5160#64) .full (((List.range 16).map (ser1ChunkAt diff16)).flatten) ∗
          ptsToUninit (sp + 0x5180#64) 480 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x388c#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow sp cap ∗
        ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes diff16) ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes invW16) ∗ R) post := by
  subst hrbSp
  refine with_decaps_subAtom (len := 0x24) (endOff := 0x38b0) ser1Mc1_sub rfl fun plSub1 exit1 => ?_
  decaps_fast_steps to 0x24
  apply bind_regs_after_ctx; intro rb1 hrb1
  refine exit_subAtom_clean exit1 (by sep_cancel; exact Entails.refl _) ?_
  have hx0_1 : rb1.x0 = rb0.sp + 0x5160#64 := by subst hrb1; change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  have hx1_1 : rb1.x1 = rb0.sp + 0x2ed0#64 := by subst hrb1; change (rb0.sp + 0x2000#64) + 0xed0#64 = _; rw [BitVec.add_assoc]; rfl
  have hx2_1 : rb1.x2.toNat = 512 := by subst hrb1; rfl
  have hsp_1 : rb1.sp = rb0.sp := by subst hrb1; rfl
  have hx19_1 : rb1.x19 = rb0.sp + 0x5160#64 := by subst hrb1; change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  have hx20_1 : rb1.x20 = rb0.sp + 0x2ed0#64 := by subst hrb1; change (rb0.sp + 0x2000#64) + 0xed0#64 = _; rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre
    (by rw [hsp_1, hx0_1, hx1_1]; sep_perm :
      _ ⊢ Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
        ptsTo rb1.x0 .full (poly16ToBytes invW16) ∗ ptsTo rb1.x1 .full (poly16ToBytes diff16) ∗ R) ?_
  refine step_decaps_memcpy hpl .full (poly16ToBytes invW16) (poly16ToBytes diff16)
    (off := 0x38b0) (nextOff := 0x38b4) (hrel := rfl) (hw := hw_call_38b0) (hsp := by rw [hsp_1]; exact hsp)
    (hdst_len := by rw [hx2_1]; exact poly16ToBytes_length invW16)
    (hsrc_len := by rw [hx2_1]; exact poly16ToBytes_length diff16)
    (hdst_bnd := by rw [hx0_1, hx2_1]; exact sp_off_bound hbnd 0x5160 512 (by decide))
    (hsrc_bnd := by rw [hx1_1, hx2_1]; exact sp_off_bound hbnd 0x2ed0 512 (by decide))
    (hcont := fun rb2 hcs2 _ => ?_)
  rw [hsp_1, hx0_1, hx1_1]
  have hsp_2 : rb2.sp = rb0.sp := hcs2.sp_eq.trans hsp_1
  refine with_decaps_subAtom (len := 0x14) (endOff := 0x38c8) ser1Mc2_sub rfl fun plSub2 exit2 => ?_
  rw [show rb2 = { rb2 with sp := rb0.sp } by cases rb2; dsimp only at hsp_2; subst hsp_2; rfl]
  decaps_fast_steps to 0x14
  apply bind_regs_after_ctx; intro rb3 hrb3
  refine exit_subAtom_clean exit2 (by sep_cancel; exact Entails.refl _) ?_
  have hx0_3 : rb3.x0 = rb0.sp + 0x2ed0#64 := by subst hrb3; change (rb0.sp + 0x2000#64) + 0xed0#64 = _; rw [BitVec.add_assoc]; rfl
  have hx1_3 : rb3.x1 = rb0.sp + 0x5160#64 := by subst hrb3; change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  have hx2_3 : rb3.x2.toNat = 512 := by subst hrb3; rfl
  have hsp_3 : rb3.sp = rb0.sp := by subst hrb3; rfl
  refine Reaches.mono_pre
    (by rw [hsp_3, hx0_3, hx1_3]; sep_perm :
      _ ⊢ Decaps768LoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow rb3.sp cap ∗
        ptsTo rb3.x0 .full (poly16ToBytes diff16) ∗ ptsTo rb3.x1 .full (poly16ToBytes diff16) ∗ R) ?_
  refine step_decaps_memcpy hpl .full (poly16ToBytes diff16) (poly16ToBytes diff16)
    (off := 0x38c8) (nextOff := 0x38cc) (hrel := rfl) (hw := hw_call_38c8) (hsp := by rw [hsp_3]; exact hsp)
    (hdst_len := by rw [hx2_3]; exact poly16ToBytes_length diff16)
    (hsrc_len := by rw [hx2_3]; exact poly16ToBytes_length diff16)
    (hdst_bnd := by rw [hx0_3, hx2_3]; exact sp_off_bound hbnd 0x2ed0 512 (by decide))
    (hsrc_bnd := by rw [hx1_3, hx2_3]; exact sp_off_bound hbnd 0x5160 512 (by decide))
    (hcont := fun rb4 hcs4 _ => ?_)
  rw [hsp_3, hx0_3, hx1_3]
  have hsp_4 : rb4.sp = rb0.sp := hcs4.sp_eq.trans hsp_3
  have hx19_4 : rb4.x19 = rb0.sp + 0x5160#64 :=
    hcs4.x19_eq.trans ((by subst hrb3; rfl : rb3.x19 = rb2.x19).trans (hcs2.x19_eq.trans hx19_1))
  have hx20_4 : rb4.x20 = rb0.sp + 0x2ed0#64 :=
    hcs4.x20_eq.trans ((by subst hrb3; rfl : rb3.x20 = rb2.x20).trans (hcs2.x20_eq.trans hx20_1))
  have hcs4_rest :
      rb4.x21 = rb0.x21 ∧ rb4.x22 = rb0.x22 ∧ rb4.x23 = rb0.x23 ∧ rb4.x24 = rb0.x24 ∧
      rb4.x25 = rb0.x25 ∧ rb4.x26 = rb0.x26 ∧ rb4.x27 = rb0.x27 ∧ rb4.x28 = rb0.x28 ∧ rb4.x29 = rb0.x29 := by
    subst hrb3 hrb1
    exact ⟨hcs4.x21_eq.trans hcs2.x21_eq, hcs4.x22_eq.trans hcs2.x22_eq, hcs4.x23_eq.trans hcs2.x23_eq,
      hcs4.x24_eq.trans hcs2.x24_eq, hcs4.x25_eq.trans hcs2.x25_eq, hcs4.x26_eq.trans hcs2.x26_eq,
      hcs4.x27_eq.trans hcs2.x27_eq, hcs4.x28_eq.trans hcs2.x28_eq, hcs4.x29_eq.trans hcs2.x29_eq⟩
  refine reaches_forget_ptsTo (addr := rb0.sp + 0x5160#64) (bs := poly16ToBytes diff16) (by sep_cancel; exact Entails.refl _) ?_
  rw [poly16ToBytes_length, show (512 : Nat) = 32 + 480 from rfl, Carbon.ptsToUninit_add (by decide),
      show (rb0.sp + 0x5160#64) + BitVec.ofNat 64 32 = rb0.sp + 0x5180#64 by rw [BitVec.add_assoc]; rfl,
      show (32 : Nat) = 16 + 16 from rfl, Carbon.ptsToUninit_add (by decide),
      show (rb0.sp + 0x5160#64) + BitVec.ofNat 64 16 = rb0.sp + 0x5170#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ Decaps768LoadedCtx pl ∗
      (regsOwn rb4 ∗ ptsToUninit (rb0.sp + 0x5160#64) 16 ∗ ptsToUninit (rb0.sp + 0x5170#64) 16 ∗
        ptsToUninit (rb0.sp + 0x5180#64) 480 ∗ StackBelow rb0.sp cap ∗ ptsTo (rb0.sp + 0x2ed0#64) .full (poly16ToBytes diff16) ∗ R)) ?_
  refine with_decaps_subAtomRel (len := 0x34) (endOff := 0x3900) ser1Setup_sub (roData_off410_420 pl) rfl fun exitRel => ?_
  have haddr410 := shiftPlSub_atomAddr_ne pl (subRelId 424) decapsulateNeonAtom.id libcrux_ml_kem_cst16_off410AtomId 0x38cc (by decide)
  have haddr420 := shiftPlSub_atomAddr_ne pl (subRelId 424) decapsulateNeonAtom.id libcrux_ml_kem_cst16_off420AtomId 0x38cc (by decide)
  have ⟨hal410, hbnd410⟩ := haddr410.symm ▸ rodata16_align_bound hpl libcrux_ml_kem_cst16_off410AtomId
  have ⟨hal420, hbnd420⟩ := haddr420.symm ▸ rodata16_align_bound hpl libcrux_ml_kem_cst16_off420AtomId
  rw [show rb4 = { rb4 with sp := rb0.sp, x19 := rb0.sp + 0x5160#64, x20 := rb0.sp + 0x2ed0#64 } by
    cases rb4; dsimp only at hsp_4 hx19_4 hx20_4; subst hsp_4 hx19_4 hx20_4; rfl]
  decaps_fast_steps to 0x34
  apply bind_regs_after_ctx; intro rb5 hrb5
  refine exit_subAtom_clean exitRel (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := rb0.sp + 0x5160#64) (bs := leBytes128 0#128)
    (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := rb0.sp + 0x5170#64) (bs := leBytes128 0#128)
    (by sep_cancel; exact Entails.refl _) ?_
  have hu32 :
      (ptsToUninit (rb0.sp + 0x5160#64) 16 ∗ ptsToUninit (rb0.sp + 0x5170#64) 16) =
      (ptsTo (rb0.sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) 0) ∗
        uninitSlots (rb0.sp + 0x5160#64) 0 2 16) := by
    have ha16 : (rb0.sp + 0x5160#64) + BitVec.ofNat 64 16 = rb0.sp + 0x5170#64 := by
      rw [BitVec.add_assoc]; rfl
    have hu0 : ptsToUninit (rb0.sp + 0x5160#64) (2 * 16) = uninitSlots (rb0.sp + 0x5160#64) 0 2 16 := by
      simpa only [BitVec.add_zero] using ptsToUninit_eq_uninitSlots (rb0.sp + 0x5160#64) 0 2 16 (by decide)
    rw [← ha16, ← Carbon.ptsToUninit_add (by decide), show (16 + 16 : Nat) = 2 * 16 from rfl,
        hu0, chunkPrefixBytes_zero, Carbon.ptsTo_nil, Carbon.emp_sepConj]
  refine Reaches.mono_pre
    (by sep_cancel : _ ⊢ Decaps768LoadedCtx pl ∗
      (regsOwn rb5 ∗ (ptsToUninit (rb0.sp + 0x5160#64) 16 ∗ ptsToUninit (rb0.sp + 0x5170#64) 16) ∗
        ptsTo (rb0.sp + 0x2ed0#64) .full (poly16ToBytes diff16) ∗
        ptsToUninit (rb0.sp + 0x5180#64) 480 ∗ StackBelow rb0.sp cap ∗ R)) ?_
  rw [hu32]
  refine with_decaps_subAtom (len := 0x78) (endOff := 0x3978) ser1Loop_sub rfl fun plSubL exitL => ?_
  let Rloop := Decaps768SubReloc.keepLoadedCtx pl ∗ ptsToUninit (rb0.sp + 0x5180#64) 480 ∗
    StackBelow rb0.sp cap ∗ R
  have hloop : ∀ rb : MachineRegs,
      rb.sp = rb5.sp → rb.x8 = BitVec.ofNat 64 0 →
      rb.x9 = rb0.sp + BitVec.ofNat 64 (0x2ed0 + 32 * 0 + 16) →
      rb.x19 = rb0.sp + 0x5160#64 →
      rb.simd.v0 = dup8x16 1664#16 → rb.simd.v1 = dup8x16 0xfcc0#16 →
      rb.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 →
      rb.simd.v3 = 0x00800040002000100008000400020001#128 →
      SerCalleeEq rb5 rb →
      Reaches onExit (plSubL.atomAddr (subAtom 425 ser1LoopBytes).id + 0#64)
        (CodeAtomLoaded (subAtom 425 ser1LoopBytes) plSubL ∗ regsOwn rb ∗
          vec16PairsFrom (rb0.sp + 0x2ed0#64) .full (PolyVec128 diff16) 0 16 ∗
          ptsTo (rb0.sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) 0) ∗
          uninitSlots (rb0.sp + 0x5160#64) (2 * 0) 2 (16 - 0) ∗ Rloop) post := by
    refine iter16_down (P := fun c => if c < 16 then
        ∀ rb : MachineRegs, rb.sp = rb5.sp → rb.x8 = BitVec.ofNat 64 c →
          rb.x9 = rb0.sp + BitVec.ofNat 64 (0x2ed0 + 32 * c + 16) →
          rb.x19 = rb0.sp + 0x5160#64 →
          rb.simd.v0 = dup8x16 1664#16 → rb.simd.v1 = dup8x16 0xfcc0#16 →
          rb.simd.v2 = 0xfff8fff7fff6fff5fff4fff3fff2fff1#128 →
          rb.simd.v3 = 0x00800040002000100008000400020001#128 → SerCalleeEq rb5 rb →
          Reaches onExit (plSubL.atomAddr (subAtom 425 ser1LoopBytes).id + 0#64)
            (CodeAtomLoaded (subAtom 425 ser1LoopBytes) plSubL ∗ regsOwn rb ∗
              vec16PairsFrom (rb0.sp + 0x2ed0#64) .full (PolyVec128 diff16) 0 16 ∗
              ptsTo (rb0.sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) c) ∗
              uninitSlots (rb0.sp + 0x5160#64) (2 * c) 2 (16 - c) ∗ Rloop) post
      else
        ∀ rb6 : MachineRegs, rb6.sp = rb5.sp → rb6.x19 = rb0.sp + 0x5160#64 → SerCalleeEq rb5 rb6 →
          Reaches onExit (plSubL.atomAddr (subAtom 425 ser1LoopBytes).id + 0x78#64)
            (CodeAtomLoaded (subAtom 425 ser1LoopBytes) plSubL ∗ regsOwn rb6 ∗
              vec16PairsFrom (rb0.sp + 0x2ed0#64) .full (PolyVec128 diff16) 0 16 ∗
              ptsTo (rb0.sp + 0x5160#64) .full (chunkPrefixBytes (ser1ChunkAt diff16) 16) ∗
              Rloop) post) ?_ ?_
    · intro c hc hT hD; simp only [hc, ↓reduceIte]
      intro rb hsp1 hx8 hx9 hx19 hv0 hv1 hv2 hv3 hpres1
      exact step_ser1_iter rb diff16 hc hx8 hx9 hx19 hv0 hv1 hv2 hv3
        (fun hc15 rb' hsp2 hx8' hx9' hx19' hv0' hv1' hv2' hv3' hpres2 => by
          have hT' := hT hc15; simp only [show c + 1 < 16 by omega, ↓reduceIte] at hT'
          exact hT' rb' (hsp2.trans hsp1) hx8' hx9' hx19' hv0' hv1' hv2' hv3'
            (serCalleeEq_trans hpres1 hpres2))
        (fun hc15 rb' hsp2 hx19' hpres2 => by
          have hD' := hD hc15; simp only [Nat.lt_irrefl, ↓reduceIte] at hD'
          exact hD' rb' (hsp2.trans hsp1) hx19' (serCalleeEq_trans hpres1 hpres2))
    · simp only [Nat.lt_irrefl, ↓reduceIte]; intro rb6 hsp6 hx19_6 hpres6
      refine exit_subAtom_clean exitL (by dsimp only [Rloop]; sep_cancel; exact Entails.refl _) ?_
      rw [← ptsTo_vec32ToBytes_eq_pairs32, ← poly16ToBytes, chunkPrefixBytes_eq_flatten_range]
      refine reaches_forget_ptsTo (addr := rb0.sp + 0x2ed0#64) (bs := poly16ToBytes diff16)
        (by sep_cancel; exact Entails.refl _) ?_
      rw [poly16ToBytes_length]
      refine Reaches.mono_pre (by sep_perm)
        (hNext rb6 (hsp6.trans (by rw [hrb5])) hx19_6 (hpres6.1.trans (by rw [hrb5]))
          ⟨hpres6.2.1.trans ((by rw [hrb5] : rb5.x21 = rb4.x21).trans hcs4_rest.1),
           hpres6.2.2.1.trans ((by rw [hrb5] : rb5.x22 = rb4.x22).trans hcs4_rest.2.1),
           hpres6.2.2.2.1.trans ((by rw [hrb5] : rb5.x23 = rb4.x23).trans hcs4_rest.2.2.1),
           hpres6.2.2.2.2.1.trans ((by rw [hrb5] : rb5.x24 = rb4.x24).trans hcs4_rest.2.2.2.1),
           hpres6.2.2.2.2.2.1.trans ((by rw [hrb5] : rb5.x25 = rb4.x25).trans hcs4_rest.2.2.2.2.1),
           hpres6.2.2.2.2.2.2.1.trans ((by rw [hrb5] : rb5.x26 = rb4.x26).trans hcs4_rest.2.2.2.2.2.1),
           hpres6.2.2.2.2.2.2.2.1.trans ((by rw [hrb5] : rb5.x27 = rb4.x27).trans hcs4_rest.2.2.2.2.2.2.1),
           hpres6.2.2.2.2.2.2.2.2.1.trans ((by rw [hrb5] : rb5.x28 = rb4.x28).trans hcs4_rest.2.2.2.2.2.2.2.1),
           hpres6.2.2.2.2.2.2.2.2.2.trans ((by rw [hrb5] : rb5.x29 = rb4.x29).trans hcs4_rest.2.2.2.2.2.2.2.2)⟩)
  have hx9_5 : rb5.x9 = rb0.sp + BitVec.ofNat 64 (0x2ed0 + 32 * 0 + 16) := by
    rw [hrb5]; change (rb0.sp + 0x2ed0#64) + 0x10#64 = rb0.sp + 0x2ee0#64; rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre ?_
    (hloop rb5 rfl (by rw [hrb5]) hx9_5 (by rw [hrb5])
      (by rw [hrb5]) (by rw [hrb5]) (by rw [hrb5]) (by rw [hrb5])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  dsimp only [Rloop]
  rw [poly16ToBytes, ptsTo_vec32ToBytes_eq_pairs32]
  simp only [Nat.mul_zero, Nat.sub_zero]; sep_perm

end Ser1

/-! ## 2. Standalone `+0x1940 -> +0x3978` Entry Point (`step_cpaDec_mPrime`) -/

section MPrime
private theorem polyBounded16_mono {B1 B2 : Int} {p : Poly16} (hle : B1 ≤ B2)
    (hp : PolyBounded16 B1 p) : PolyBounded16 B2 p :=
  ⟨hp.1, fun i hi => ⟨Int.le_trans (Int.neg_le_neg hle) (hp.2 i hi).1, Int.le_trans (hp.2 i hi).2 hle⟩⟩

private theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc Q post) (hPQ : P ⊢ Q) : Reaches onExit pc P post :=
  Reaches.mono_pre hPQ hreach

private theorem invNttW_cpaDecDot_callee (rb0 rbDotS rbInvS : MachineRegs) (pl : LinkPlacement)
    (sp x23Val : BitVec 64) (accVecs : Fin 32 → BitVec 128) :
    let rbInv := invNttWExitRegs (cpaDecDotExitRegs rb0 rbDotS pl sp accVecs) rbInvS sp x23Val
    rbInv.sp = sp ∧ rbInv.x0 = sp + 0x2ed0#64 ∧ rbInv.x1 = sp + 0x5160#64 ∧
      rbInv.x2 = 0x200#64 ∧ rbInv.x19 = sp + 0x2ed0#64 ∧
      rbInv.x21 = rb0.x21 ∧ rbInv.x22 = rb0.x22 ∧ rbInv.x23 = x23Val ∧ rbInv.x24 = rb0.x24 ∧
      rbInv.x25 = rb0.x25 ∧ rbInv.x26 = rb0.x26 ∧ rbInv.x27 = rb0.x27 ∧ rbInv.x28 = rb0.x28 ∧
      rbInv.x29 = rb0.x29 := by
  cases rb0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

attribute [local irreducible] Decaps768LoadedCtx PolyVec128 poly16ToBytes
  neonPolyNttMul16 polyAdd16 neonInvNttMontgomery16 cpaDecDiff16 ser1ChunkAt indCpaDecrypt

/-- Computes `m' := indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs)` (`32` B at `sp + 0x5160`)
from `sHat[0..2]`, `uHat[0..2]`, and `vPoly16` (`+0x1940 -> +0x3978`), spilling `cst16_off400` and
`cst16_off3f0` to `sp + 0x90` and `sp + 0xa0` and loading `x23 := x23Val` from `[sp + 0x810]`. -/
theorem step_cpaDec_mPrime {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp x23Val : BitVec 64} {cap : Nat}
    {dq810 dqS0 dqS1 dqS2 dqU0 dqU1 dqU2 dqV : Dfrac}
    {dkBs ct1Bs ct2Bs : List (BitVec 8)}
    (sHat0 sHat1 sHat2 uHat0 uHat1 uHat2 vPoly16 : Poly16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128)
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hbnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hs0_b : PolyBounded16 4095 sHat0)
    (hs0_r : PolyRepresents sHat0 (byteDecodeMod 12 ((dkBs.drop (384 * 0)).take 384)))
    (hs1_b : PolyBounded16 4095 sHat1)
    (hs1_r : PolyRepresents sHat1 (byteDecodeMod 12 ((dkBs.drop (384 * 1)).take 384)))
    (hs2_b : PolyBounded16 4095 sHat2)
    (hs2_r : PolyRepresents sHat2 (byteDecodeMod 12 ((dkBs.drop (384 * 2)).take 384)))
    (hu0_b : PolyBounded16 1664 uHat0)
    (hu0_r : PolyRepresents uHat0 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 0)).take 320))))
    (hu1_b : PolyBounded16 1664 uHat1)
    (hu1_r : PolyRepresents uHat1 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 1)).take 320))))
    (hu2_b : PolyBounded16 1664 uHat2)
    (hu2_r : PolyRepresents uHat2 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 2)).take 320))))
    (hv_b : PolyBounded16 3328 vPoly16)
    (hv_r : PolyRepresents vPoly16 (decodeAndDecompress 4 ct2Bs))
    (hNext : ∀ rb1 : MachineRegs,
      let m' := indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs)
      m'.length = 32 → rb1.sp = sp → rb1.x19 = sp + 0x5160#64 → rb1.x20 = sp + 0x2ed0#64 →
      rb1.x21 = rb0.x21 ∧ rb1.x22 = rb0.x22 ∧ rb1.x23 = x23Val ∧ rb1.x24 = rb0.x24 ∧
        rb1.x25 = rb0.x25 ∧ rb1.x26 = rb0.x26 ∧ rb1.x27 = rb0.x27 ∧ rb1.x28 = rb0.x28 ∧
        rb1.x29 = rb0.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3978#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp cap ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
          ptsToUninit (sp + 0x880#64) 208 ∗
          ptsTo (sp + 0x16b0#64) dqU0 (poly16ToBytes uHat0) ∗
          ptsTo (sp + 0x18b0#64) dqU1 (poly16ToBytes uHat1) ∗
          ptsTo (sp + 0x1ab0#64) dqU2 (poly16ToBytes uHat2) ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗
          ptsTo (sp + 0x4b60#64) dqV (poly16ToBytes vPoly16) ∗
          ptsTo (sp + 0x5160#64) .full m' ∗
          ptsToUninit (sp + 0x5180#64) 480 ∗
          ptsTo (sp + 0x5800#64) dqS0 (poly16ToBytes sHat0) ∗
          ptsTo (sp + 0x5a00#64) dqS1 (poly16ToBytes sHat1) ∗
          ptsTo (sp + 0x5c00#64) dqS2 (poly16ToBytes sHat2) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow sp cap ∗
        ptsToUninit (sp + 0x90#64) 16 ∗ ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
        ptsToUninit (sp + 0x880#64) 208 ∗
        ptsTo (sp + 0x16b0#64) dqU0 (poly16ToBytes uHat0) ∗
        ptsTo (sp + 0x18b0#64) dqU1 (poly16ToBytes uHat1) ∗
        ptsTo (sp + 0x1ab0#64) dqU2 (poly16ToBytes uHat2) ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗
        ptsTo (sp + 0x4b60#64) dqV (poly16ToBytes vPoly16) ∗
        ptsToUninit (sp + 0x5160#64) 512 ∗
        ptsTo (sp + 0x5800#64) dqS0 (poly16ToBytes sHat0) ∗
        ptsTo (sp + 0x5a00#64) dqS1 (poly16ToBytes sHat1) ∗
        ptsTo (sp + 0x5c00#64) dqS2 (poly16ToBytes sHat2) ∗ R) post := by
  refine reaches_frame
    (step_cpaDec_dot hpl rb0 (sp := sp)
      (dqS0 := dqS0) (dqS1 := dqS1) (dqS2 := dqS2)
      (dqU0 := dqU0) (dqU1 := dqU1) (dqU2 := dqU2)
      sHat0 sHat1 sHat2 uHat0 uHat1 uHat2 hrbSp hsp fun rbDotS => ?_)
    (by sep_cancel; exact Entails.refl _)
  dsimp only
  set dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 sHat0 uHat0) (neonPolyNttMul16 sHat1 uHat1))
    (neonPolyNttMul16 sHat2 uHat2)
  have ⟨hdot_b, hdot_r⟩ := vecDot3_polyAdd16_spec hs0_b hs1_b hs2_b
    (polyBounded16_mono (by decide) hu0_b) (polyBounded16_mono (by decide) hu1_b)
    (polyBounded16_mono (by decide) hu2_b) hs0_r hs1_r hs2_r hu0_r hu1_r hu2_r
  set rbDot := cpaDecDotExitRegs rb0 rbDotS pl sp (PolyVec128 dot16)
  have hrbDot_sp : rbDot.sp = sp := rfl
  refine reaches_frame (step_invNtt_w hpl rbDot (sp := sp) (x23Val := x23Val) (dq810 := dq810)
    dot16 hrbDot_sp hsp hdot_b.1 fun rbInvS => ?_) (by sep_cancel; exact Entails.refl _)
  set rbInv := invNttWExitRegs rbDot rbInvS sp x23Val
  have ⟨hrbInv_sp, hrbInv_x0, hrbInv_x1, hrbInv_x2, hrbInv_x19, hrbInv_pres⟩ :=
    invNttW_cpaDecDot_callee rb0 rbDotS rbInvS pl sp x23Val (PolyVec128 dot16)
  set invW16 := neonInvNttMontgomery16 dot16
  refine reaches_frame (step_cpaSub hpl rbInv (sp := sp) (cap := cap) (dqV := dqV) vPoly16 invW16
    hrbInv_sp hsp hbnd hrbInv_x0 hrbInv_x1 hrbInv_x2 hrbInv_x19
    fun rbSub hspSub hpresSub => ?_) (by sep_cancel; exact Entails.refl _)
  set diff16 := cpaDecDiff16 vPoly16 invW16
  refine reaches_frame (step_ser1 hpl rbSub (sp := sp) (cap := cap) diff16 invW16 hspSub hsp hbnd
    fun rbSer hspSer hx19Ser hx20Ser hpresSer => ?_) (by sep_cancel; exact Entails.refl _)
  have hcan := vecDotNtt_canonical 3
    #[byteDecodeMod 12 ((dkBs.drop (384 * 0)).take 384), byteDecodeMod 12 ((dkBs.drop (384 * 1)).take 384), byteDecodeMod 12 ((dkBs.drop (384 * 2)).take 384)]
    #[polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 0)).take 320)), polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 1)).take 320)), polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 2)).take 320))]
  have hm_eq : ((List.range 16).map (ser1ChunkAt diff16)).flatten = indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs) :=
    (cpaDec_compress1_eq_polySub hv_b hv_r hdot_b hdot_r hcan).trans (indCpaDecrypt_3_10_4_eq (dkBs := dkBs) hct1 hct2)
  rw [hm_eq]
  refine reaches_frame
    (hNext rbSer (indCpaDecrypt_3_10_4_length _ _) hspSer hx19Ser hx20Ser
      ⟨hpresSer.1.trans (hpresSub.2.1.trans hrbInv_pres.1),
       hpresSer.2.1.trans (hpresSub.2.2.1.trans hrbInv_pres.2.1),
       hpresSer.2.2.1.trans (hpresSub.2.2.2.1.trans hrbInv_pres.2.2.1),
       hpresSer.2.2.2.1.trans (hpresSub.2.2.2.2.1.trans hrbInv_pres.2.2.2.1),
       hpresSer.2.2.2.2.1.trans (hpresSub.2.2.2.2.2.1.trans hrbInv_pres.2.2.2.2.1),
       hpresSer.2.2.2.2.2.1.trans (hpresSub.2.2.2.2.2.2.1.trans hrbInv_pres.2.2.2.2.2.1),
       hpresSer.2.2.2.2.2.2.1.trans (hpresSub.2.2.2.2.2.2.2.1.trans hrbInv_pres.2.2.2.2.2.2.1),
       hpresSer.2.2.2.2.2.2.2.1.trans (hpresSub.2.2.2.2.2.2.2.2.1.trans hrbInv_pres.2.2.2.2.2.2.2.1),
       hpresSer.2.2.2.2.2.2.2.2.trans (hpresSub.2.2.2.2.2.2.2.2.2.trans hrbInv_pres.2.2.2.2.2.2.2.2)⟩)
    (by sep_cancel)

end MPrime

/-! ## 3. `t_hat[2]` Mod-`3329` `deserialize_12` Loop (`+0x3f4c -> +0x3fac`) -/

section THatLoop2
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  polyPairPrefixBytes polyPairPrefixBytes_length deser12RawPairAt deser12ModPairAt deser12ModPoly_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw (
  ptsTo_focus_slice24_4 slice24_sublengths uninitSlots_step32
  ptsTo_polyPairPrefixBytes_snoc32 ptsToUninit512_init_pairs
  cmp512_bne_lt15 cmp512_bne_eq15 carbon_tbl1_eq carbon_ushl8h_eq mask_0x0fff_128_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc (
  carbon_cmhs8h_eq mask_0xf2ff_128_eq carbon_add8h_eq
)

attribute [local irreducible] Decaps768LoadedCtx

private def tHatLoop2Atom : CodeAtom := Ntt1024Base.subAtom 432 (kyber_slice_bytes% decapsulateNeonAtom 0x3f4c 0x60)
private theorem tHatLoop2_len : tHatLoop2Atom.bytes.length = 0x60 := rfl
private theorem tHatLoop2_norel : tHatLoop2Atom.relocs = [] := rfl
private theorem tHatLoop2_al : Nat.max tHatLoop2Atom.align 4 % 4 = 0 := rfl

private theorem sh_const_eq :
    (0xfffc0000fffc0000fffc0000fffc0000#128 : BitVec 128) = Ntt1024Base.dup4x32 0xfffc0000#32 := by decide

private abbrev Loop2Regs (rb0 rb : MachineRegs) (c : Nat) (srcPtr dstPtr : BitVec 64) : Prop :=
  ∃ t0 t1 nz v2 v3 v4 v5, rb = { rb0 with
    x8 := BitVec.ofNat 64 (32 * c), x20 := dstPtr, x19 := srcPtr + BitVec.ofNat 64 (24 * c),
    x9 := t0, x10 := t1, pstate := nz, simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }

private theorem tHatLoop2_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup8x16 3329#16)
    (hv1 : rb0.simd.v1 = Ntt1024Base.dup4x32 0xfffc0000#32)
    (hv6 : rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : Loop2Regs rb0 rb c srcPtr dstPtr)
    (htaken : c < 15 → ∀ rb' : MachineRegs, Loop2Regs rb0 rb' (c + 1) srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop2Atom.id + 0#64)
        (CodeAtomLoaded tHatLoop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (c + 1)) ∗
          Ntt1024Base.uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs, Loop2Regs rb0 rb' 16 srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop2Atom.id + 0x60#64)
        (CodeAtomLoaded tHatLoop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr tHatLoop2Atom.id + 0#64)
      (CodeAtomLoaded tHatLoop2Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
        Ntt1024Base.uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v2, v3, v4, v5, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in Ntt1024Base.uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg tHatLoop2Atom tHatLoop2_len tHatLoop2_norel tHatLoop2_al to 0x5c
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
  dsimp only [deser12ModPairAt, deser12RawPairAt,
    Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    apply bind_regs_after_ctx; intro rbNext hrbNext
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    refine Reaches.mono_pre (by sep_perm)
      (htaken hc15 rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
        rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
        subst hrbNext; dsimp only
        rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32,
            show 32 * c + 32 = 32 * (c + 1) by omega,
            show 24 * c + 24 = 24 * (c + 1) by omega]⟩)
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    apply bind_regs_after_ctx; intro rbNext hrbNext
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show Ntt1024Base.uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = emp from rfl]
    refine Reaches.mono_pre (by sep_perm)
      (hdone rfl rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
        rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
        subst hrbNext; dsimp only; rw [hv0, hv1, hv6]; rfl⟩)

theorem step_tHat_loop2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx19 : rb.x19 = srcPtr) (hx20 : rb.x20 = dstPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16)
    (hv1 : rb.simd.v1 = 0xfffc0000fffc0000fffc0000fffc0000#128)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (tHat : Poly16) (rb' : MachineRegs),
      PolyBounded16 3328 tHat → PolyRepresents tHat (byteDecodeMod 12 bs) →
      rb'.sp = rb.sp → rb'.x20 = dstPtr →
      rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
        rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
        rb'.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3fac#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (poly16ToBytes tHat) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3f4c#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsToUninit dstPtr 512 ∗ R) post := by
  let plSub := Ntt1024Base.shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x3f4c#64)
  have hSub : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded tHatLoop2Atom plSub :=
    Entails.trans (decapsCtx_neonCode pl)
      (Ntt1024Base.codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x3f4c) (len := 0x60)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSub ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x3f4c#64 = plSub.atomAddr tHatLoop2Atom.id + 0#64 by
    change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x3f4c#64) + 0#64; rw [BitVec.add_zero]]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs)]
  have hloop : ∀ rbi : MachineRegs, Loop2Regs rb rbi 0 srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop2Atom.id + 0#64)
        (CodeAtomLoaded tHatLoop2Atom plSub ∗ regsOwn rbi ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 0) ∗
          Ntt1024Base.uninitSlots dstPtr (32 * 0) 32 (16 - 0) ∗ (Decaps768LoadedCtx pl ∗ R)) post := by
    refine iter16_down (P := fun c => if c < 16 then
        ∀ rbi : MachineRegs, Loop2Regs rb rbi c srcPtr dstPtr →
          Reaches onExit (plSub.atomAddr tHatLoop2Atom.id + 0#64)
            (CodeAtomLoaded tHatLoop2Atom plSub ∗ regsOwn rbi ∗ ptsTo srcPtr dq bs ∗
              ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
              Ntt1024Base.uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ (Decaps768LoadedCtx pl ∗ R)) post
      else
        ∀ rb' : MachineRegs, Loop2Regs rb rb' 16 srcPtr dstPtr →
          Reaches onExit (plSub.atomAddr tHatLoop2Atom.id + 0x60#64)
            (CodeAtomLoaded tHatLoop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
              ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗
              (Decaps768LoadedCtx pl ∗ R)) post) ?_ ?_
    · intro c hc hT hD; simp only [hc, ↓reduceIte]; intro rbi hrbi
      exact tHatLoop2_step c hc hbs hv0 (hv1.trans sh_const_eq) hv6 hrbi
        (fun hc15 => by have h := hT hc15; simp only [show c + 1 < 16 by omega, ↓reduceIte] at h; exact h)
        (fun hc15 => by have h := hD hc15; simp only [Nat.lt_irrefl, ↓reduceIte] at h; exact h)
    · simp only [Nat.lt_irrefl, ↓reduceIte]; intro rb' ⟨_, _, _, _, _, _, _, hrb'⟩
      rw [show plSub.atomAddr tHatLoop2Atom.id + 0x60#64 =
          pl.atomAddr decapsulateNeonAtom.id + 0x3fac#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x3f4c#64) + 0x60#64 = _
        rw [BitVec.add_assoc]; rfl]
      obtain ⟨_, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      let outBs := polyPairPrefixBytes (deser12ModPairAt bs) 16
      refine Reaches.mono_pre ?_
        (hcont (bytesToPoly16 outBs) rb' hbnd hrep (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      rw [poly16ToBytes_bytesToPoly16 (polyPairPrefixBytes_length _ 16)]
      exact Entails.trans (Carbon.sepConj_elim_right _ _) (by sep_perm)
  refine Reaches.mono_pre (by simp only [Nat.mul_zero, Nat.sub_zero]; sep_perm)
    (hloop rb ⟨rb.x9, rb.x10, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by
      dsimp only; rw [Nat.mul_zero, BitVec.add_zero, ← hx8, ← hx20, ← hx19]⟩)

end THatLoop2

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecB
