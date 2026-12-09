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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# NEON Forward `NTT` Stages 6 & 7 (`Decaps768DecodeNtt67`)

Proves `[0x14a4 .. 0x1568]` (`Stage 6` `len = 4` `[0x14a4 .. 0x1504]` + `Stage 7` `len = 2`
`[0x1504 .. 0x1568]`) inside the `ct1` forward NEON `NTT` loop of
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt67

open Arm64 (PState leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp emp ptsTo ptsTo_append regsOwn subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
   rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
  (dup8x16 lane64 pack2x64 ext_lane16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
  (neonNttStage16 nttLayer4VecPair nttLayer2VecPair)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdZip1_2d simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom vec16PairsFrom sliceSlots sliceSlots_eq_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
  (neonNttStage16_size hwMontMulRuntime_eq hwStage6_tbl_eq hwStage7_tbl_eq
   nttStage4_vec_pair nttStage2_vec_pair)

/-! ## 1. Sub-Atom Slices & `.rodata` Zeta Table Slice Extraction -/

@[expose] def stage6Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x14a4 0x0060

@[expose] def stage6SubAtom : CodeAtom := subAtom 513 stage6Bytes

@[expose] def stage7SetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1504 0x000c

@[expose] def stage7SetupSubAtom : CodeAtom := subAtom 514 stage7SetupBytes

@[expose] def stage7Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1510 0x0058

@[expose] def stage7SubAtom : CodeAtom := subAtom 515 stage7Bytes

private theorem zetas_slices_extract (zBase : BitVec 64) :
    ptsTo zBase .discarded zetasAtom.bytes ⊢
      sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) 0 4 16 ∗
      sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) 0 8 16 := by
  have hlen : zetasAtom.bytes.length = 256 := by decide
  have hsplit1 : zetasAtom.bytes = zetasAtom.bytes.take 64 ++ zetasAtom.bytes.drop 64 :=
    (List.take_append_drop 64 zetasAtom.bytes).symm
  have hsplit2 : zetasAtom.bytes.drop 64 =
      (zetasAtom.bytes.drop 64).take 64 ++ zetasAtom.bytes.drop 128 := by
    have hdrop : (zetasAtom.bytes.drop 64).drop 64 = zetasAtom.bytes.drop 128 := by
      rw [List.drop_drop]
    rw [← hdrop]
    exact (List.take_append_drop 64 (zetasAtom.bytes.drop 64)).symm
  have ht1_len : (zetasAtom.bytes.take 64).length = 64 := by simp [hlen]
  have ht2_len : ((zetasAtom.bytes.drop 64).take 64).length = 64 := by simp [hlen]
  have hd128_len : (zetasAtom.bytes.drop 128).length = 128 := by simp [hlen]
  have hs6 : sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) 0 4 16 =
      ptsTo (zBase + 64#64) .discarded ((zetasAtom.bytes.drop 64).take 64) := by
    rw [sliceSlots_eq_ptsTo (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) 0 4 16
      (by simp [hlen]) (by simp [hlen])]
    simp [AtomSep.Pure.readSlice]
  have hs7 : sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) 0 8 16 =
      ptsTo (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) := by
    rw [sliceSlots_eq_ptsTo (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) 0 8 16
      (by simp [hlen]) (by simp [hlen])]
    have hr : AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) 0 128 = zetasAtom.bytes.drop 128 := by
      simp [AtomSep.Pure.readSlice, hd128_len]
    simp [hr]
  have haddr128 : (zBase + 64#64) + 64#64 = zBase + 128#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hs6, hs7]
  conv => lhs; rw [hsplit1, ptsTo_append (by rw [ht1_len, List.length_drop, hlen]; omega), ht1_len,
    hsplit2, ptsTo_append (by rw [ht2_len, hd128_len]; omega), ht2_len, haddr128]
  exact Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm)

/-! ## 2. Pure Hardware Butterfly Equivalences for Stage 6 & Stage 7 -/

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i
  simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h, BitVec.add_comm]

private theorem hwStage6Pair_eq {s5 s6 : Poly16} (hs5 : s5.size = 256)
    (hs6 : s6 = (neonNttStage16 4 32 s5).1) (b : Nat) (hb : b < 16)
    (v6 v8 : BitVec 128)
    (hv6 : v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    (hv8 : v8 = dup8x16 0x0d01#16) :
    let vLo := PolyVec128 s5 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := PolyVec128 s5 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zSlice := AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4
    let zVec := simdTbl16b ((word32OfBytesLE zSlice 0).zeroExtend 128) v6
    let a := simdZip1_2d vLo vHi
    let bZip := simdZip2_2d vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bZip zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bZip (dup8x16 0xf301#16)) zVec) v8) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    simdZip1_2d a' b' = PolyVec128 s6 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdZip2_2d a' b' = PolyVec128 s6 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv6 hv8
  have hfin0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by
    ext; dsimp only; omega
  have hfin1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by
    ext; dsimp only; omega
  have hzSlice : AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4 =
      AtomSep.Pure.readSlice zetasAtom.bytes (64 + 4 * b) 4 := by
    simp [AtomSep.Pure.readSlice, List.drop_drop, Nat.add_comm]
  dsimp only
  rw [hfin0, hfin1, hzSlice, hwStage6_tbl_eq b hb, hwMontMulRuntime_eq _ _ _ _ rfl rfl, simdAdd8h_comm]
  exact nttStage4_vec_pair hs5 hs6 b hb

private theorem hwStage7Pair_eq {s6 s7 : Poly16} (hs6 : s6.size = 256)
    (hs7 : s7 = (neonNttStage16 2 64 s6).1) (b : Nat) (hb : b < 16)
    (v0 v6 v8 : BitVec 128)
    (hv0 : v0 = dup8x16 0xf301#16)
    (hv6 : v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
    (hv8 : v8 = dup8x16 0x0d01#16) :
    let vLo := PolyVec128 s6 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := PolyVec128 s6 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zSlice := AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8
    let zVec := simdTbl16b ((word64OfBytesLE zSlice 0).zeroExtend 128) v6
    let a := simdTrn1_4s vLo vHi
    let bTrn := simdTrn2_4s vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bTrn zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bTrn v0) zVec) v8) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    simdTrn1_4s a' b' = PolyVec128 s7 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdTrn2_4s a' b' = PolyVec128 s7 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv0 hv6 hv8
  have hfin0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by
    ext; dsimp only; omega
  have hfin1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by
    ext; dsimp only; omega
  have hzSlice : AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8 =
      AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * b) 8 := by
    simp [AtomSep.Pure.readSlice, List.drop_drop, Nat.add_comm]
  dsimp only
  rw [hfin0, hfin1, hzSlice, hwStage7_tbl_eq b hb, hwMontMulRuntime_eq _ _ _ _ rfl rfl,
      simdAdd8h_comm]
  exact nttStage2_vec_pair hs6 hs7 b hb

/-! ## 3. Stage 6 (`[0x14a4 .. 0x1504]`) & Stage 7 (`[0x1504 .. 0x1568]`) Loop Proofs -/

private theorem readReg64_fromZRBits_19 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.fromZRBits 19#5) = rb.x19 := rfl

private theorem readReg64_gpr_8 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.gpr 8#5) = rb.x8 := rfl

private theorem bne_0x40_true_of_lt {b : Nat} (hb : b + 1 < 16) :
    ((BitVec.ofNat 64 (4 * b) + 4#64) != 0x40#64) = true := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b15 <;>
    first | omega | decide

private theorem bne_0x80_true_of_lt {b : Nat} (hb : b + 1 < 16) :
    ((BitVec.ofNat 64 (8 * b) + 8#64) != 0x80#64) = true := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b15 <;>
    first | omega | decide

private theorem step_stage6_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs}
    {sp x21 zBase : BitVec 64} {s5 s6 : Poly16} {b : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs5 : s5.size = 256)
    (hs6 : s6 = (neonNttStage16 4 32 s5).1)
    (hb : b < 16)
    (hsp_align : sp.toNat % 16 = 0)
    (hx21_align : x21.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64)
    (hx21_bnd : x21.toNat + 512 ≤ 2 ^ 64)
    (hsp : rb.sp = sp)
    (hx8 : rb.x8 = BitVec.ofNat 64 (4 * b))
    (hx9 : rb.x9 = (x21 + BitVec.ofNat 64 (32 * b)) + 16#64)
    (hx19 : rb.x19 = 0xf301#64)
    (hx22 : rb.x22 = zBase)
    (hv6 : rb.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    (hv8 : rb.simd.v8 = dup8x16 0x0d01#16)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp →
      rb1.x8 = BitVec.ofNat 64 (4 * (b + 1)) →
      rb1.x9 = (x21 + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 →
      rb1.x19 = 0xf301#64 →
      rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = zBase → rb1.x23 = rb.x23 →
      rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 → rb1.x27 = rb.x27 →
      rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.pstate = subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64 →
      rb1.simd.v0 = dup8x16 0xf301#16 →
      rb1.simd.v6 = rb.simd.v6 → rb1.simd.v8 = rb.simd.v8 → rb1.simd.v9 = rb.simd.v9 →
      rb1.simd.v10 = rb.simd.v10 → rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      Reaches onExit (pl.atomAddr stage6SubAtom.id + 0x005c#64)
        (CodeAtomLoaded stage6SubAtom pl ∗ regsOwn rb1 ∗
          ptsTo ((zBase + 64#64) + BitVec.ofNat 64 (4 * b)) .discarded
            (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4) ∗
          ptsTo (x21 + BitVec.ofNat 64 (32 * b)) .full
            (leBytes128 (PolyVec128 s6 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (PolyVec128 s6 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr stage6SubAtom.id)
      (CodeAtomLoaded stage6SubAtom pl ∗ regsOwn rb ∗
        ptsTo ((zBase + 64#64) + BitVec.ofNat 64 (4 * b)) .discarded
          (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4) ∗
        ptsTo (x21 + BitVec.ofNat 64 (32 * b)) .full
          (leBytes128 (PolyVec128 s5 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 s5 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        R) post := by
  have hzAddr : (zBase + 64#64) + BitVec.ofNat 64 (4 * b) =
      (zBase + BitVec.ofNat 64 (4 * b)) + 64#64 := by
    simp only [BitVec.add_assoc, BitVec.add_comm 64#64 (BitVec.ofNat 64 (4 * b))]
  have hx8_next : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_step : ((x21 + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (x21 + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen : (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4).length = 4 := by
    have : zetasAtom.bytes.length = 256 := by decide
    simp [AtomSep.Pure.readSlice, this]; omega
  rw [hzAddr]
  have hpa_align : (x21 + BitVec.ofNat 64 (32 * b)).toNat % 16 = 0 := by
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hpa_bnd : (x21 + BitVec.ofNat 64 (32 * b)).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hza_bnd : ((zBase + BitVec.ofNat 64 (4 * b)) + 64#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
      rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
      simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : x21 + BitVec.ofNat 64 (32 * b) = pairAddr at hx9 hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hx8 hza_bnd ⊢
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, rx8, rx9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, rx19, x20, rx21, rx22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst0, fpsr0,
    ⟨v0, v1, v2, v3, v4, v5, rv6, v7, rv8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx8 hx9 hx19 hx22 hv6 hv8 hNext
  subst hsp hx8 hx9 hx19 hx22
  rw [show ∀ a d : BitVec 64, (a + d) + 64#64 = Add.add a d + 64#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x005c
  rw [show ∀ a d : BitVec 64, Add.add a d + 64#64 = (a + d) + 64#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [readReg64_fromZRBits_19, readReg64_gpr_8]
  have ⟨hLo, hHi⟩ := hwStage6Pair_eq hs5 hs6 b hb rv6 rv8 hv6 hv8
  refine (show ∀ {ctx rest : SepProp} {r : MachineRegs},
      (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) →
      Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_
  intro rbCur
  refine Reaches.mono_pre ?_
    (hNext rbCur rfl hx8_next hx9_step rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  simp only [show BitVec.truncate 16 62209#64 = 62209#16 from rfl]
  rw [← hzAddr, hLo, hHi]; sep_perm

private theorem step_stage6_sub_from {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp x21 zBase : BitVec 64} {s5 s6 : Poly16}
    (hs5 : s5.size = 256) (hs6 : s6 = (neonNttStage16 4 32 s5).1)
    (hsp_align : sp.toNat % 16 = 0) (hx21_align : x21.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hx21_bnd : x21.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 → rb.sp = sp → rb.x8 = BitVec.ofNat 64 (4 * b) →
      rb.x9 = (x21 + BitVec.ofNat 64 (32 * b)) + 16#64 → rb.x19 = 0xf301#64 → rb.x22 = zBase →
      rb.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 →
      rb.simd.v8 = dup8x16 0x0d01#16 →
      (∀ (rb1 : MachineRegs),
        rb1.sp = sp → rb1.x19 = 0xf301#64 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
        rb1.x22 = zBase → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 →
        rb1.x26 = rb.x26 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
        rb1.simd.v0 = dup8x16 0xf301#16 → rb1.simd.v8 = rb.simd.v8 → rb1.simd.v9 = rb.simd.v9 →
        rb1.simd.v10 = rb.simd.v10 → rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
        Reaches onExit (pl.atomAddr stage6SubAtom.id + 0x0060#64)
          (CodeAtomLoaded stage6SubAtom pl ∗ regsOwn rb1 ∗
            sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * b) 4 rem ∗
            vec16PairsFrom x21 .full (PolyVec128 s6) b rem ∗ R) post) →
      Reaches onExit (pl.atomAddr stage6SubAtom.id)
        (CodeAtomLoaded stage6SubAtom pl ∗ regsOwn rb ∗
          sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * b) 4 rem ∗
          vec16PairsFrom x21 .full (PolyVec128 s5) b rem ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b rb R post hsum _ hsp hx8 hx9 hx19 hx22 hv6 hv8 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [sliceSlots, vec16PairsFrom]
      refine Reaches.mono_pre ?_
        (step_stage6_body (R := R) hs5 hs6 (by decide) hsp_align hx21_align hz_bnd hx21_bnd
          hsp hx8 hx9 hx19 hx22 hv6 hv8
          fun rb1 h1 _ _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hpst hv0 _ h18 h19 h20 h21 h22 => ?_)
      · sep_perm
      have hpst_eq : rb1.pstate = subPState 0x40#64 0x40#64 := by simpa using hpst
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, rx21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst_eq; subst hpst_eq
      sym_branch hbr
      refine Reaches.mono_pre ?_
        (hDone _ h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hv0 h18 h19 h20 h21 h22)
      dsimp only [sliceSlots, vec16PairsFrom]; sep_cancel
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      dsimp only [sliceSlots, vec16PairsFrom]
      refine Reaches.mono_pre ?_
        (step_stage6_body
          (R := sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * b + 4) 4 (rem' + 1) ∗
                vec16PairsFrom x21 .full (PolyVec128 s5) (b + 1) (rem' + 1) ∗ R)
          hs5 hs6 hb hsp_align hx21_align hz_bnd hx21_bnd
          hsp hx8 hx9 hx19 hx22 hv6 hv8
          fun rb1 h1 hx8_1 hx9_1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hpst _ hv6_1 h18 h19 h20 h21 h22 => ?_)
      · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, rx21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst; subst hpst
      sym_branch hbr
      · rw [BitVec.add_zero]
        have hmul : 4 * b + 4 = 4 * (b + 1) := by omega
        rw [hmul]
        refine Reaches.mono_pre ?_
          (ih (b + 1)
            (R := ptsTo ((zBase + 64#64) + BitVec.ofNat 64 (4 * b)) .discarded
                (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4) ∗
              ptsTo (x21 + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (PolyVec128 s6 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
                 leBytes128 (PolyVec128 s6 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) h1 hx8_1 hx9_1 h4 h7 (hv6_1.trans hv6) (h18.trans hv8)
            fun rb2 g1 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 gv0 g18 g19 g20 g21 g22 => ?_)
        · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
        refine Reaches.mono_pre ?_
          (hDone rb2 g1 g4 (g5.trans h5) (g6.trans h6) g7 (g8.trans h8) (g9.trans h9)
            (g10.trans h10) (g11.trans h11) (g12.trans h12) (g13.trans h13) (g14.trans h14)
            gv0 (g18.trans h18) (g19.trans h19) (g20.trans h20) (g21.trans h21) (g22.trans h22))
        dsimp only [sliceSlots, vec16PairsFrom]; rw [hmul]; sep_perm
      · rw [bne_0x40_true_of_lt hlt16] at hbr; cases hbr

private theorem step_stage7_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs}
    {sp x21 zBase : BitVec 64} {s6 s7 : Poly16} {b : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs6 : s6.size = 256)
    (hs7 : s7 = (neonNttStage16 2 64 s6).1)
    (hb : b < 16)
    (hsp_align : sp.toNat % 16 = 0)
    (hx21_align : x21.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64)
    (hx21_bnd : x21.toNat + 512 ≤ 2 ^ 64)
    (hsp : rb.sp = sp)
    (hx8 : rb.x8 = BitVec.ofNat 64 (8 * b))
    (hx9 : rb.x9 = (x21 + BitVec.ofNat 64 (32 * b)) + 16#64)
    (hx22 : rb.x22 = zBase)
    (hv0 : rb.simd.v0 = dup8x16 0xf301#16)
    (hv6 : rb.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
    (hv8 : rb.simd.v8 = dup8x16 0x0d01#16)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp →
      rb1.x8 = BitVec.ofNat 64 (8 * (b + 1)) →
      rb1.x9 = (x21 + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = zBase →
      rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 →
      rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.pstate = subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64 →
      rb1.simd.v0 = rb.simd.v0 → rb1.simd.v6 = rb.simd.v6 → rb1.simd.v8 = rb.simd.v8 →
      rb1.simd.v9 = rb.simd.v9 → rb1.simd.v10 = rb.simd.v10 →
      rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      Reaches onExit (pl.atomAddr stage7SubAtom.id + 0x0054#64)
        (CodeAtomLoaded stage7SubAtom pl ∗ regsOwn rb1 ∗
          ptsTo ((zBase + 128#64) + BitVec.ofNat 64 (8 * b)) .discarded
            (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8) ∗
          ptsTo (x21 + BitVec.ofNat 64 (32 * b)) .full
            (leBytes128 (PolyVec128 s7 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (PolyVec128 s7 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr stage7SubAtom.id)
      (CodeAtomLoaded stage7SubAtom pl ∗ regsOwn rb ∗
        ptsTo ((zBase + 128#64) + BitVec.ofNat 64 (8 * b)) .discarded
          (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8) ∗
        ptsTo (x21 + BitVec.ofNat 64 (32 * b)) .full
          (leBytes128 (PolyVec128 s6 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 s6 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        R) post := by
  have hzAddr : (zBase + 128#64) + BitVec.ofNat 64 (8 * b) =
      (zBase + BitVec.ofNat 64 (8 * b)) + 128#64 := by
    simp only [BitVec.add_assoc, BitVec.add_comm 128#64 (BitVec.ofNat 64 (8 * b))]
  have hx8_next : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_next : (x21 + BitVec.ofNat 64 (32 * b)) + 48#64 =
      (x21 + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen : (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8).length = 8 := by
    have : zetasAtom.bytes.length = 256 := by decide
    simp [AtomSep.Pure.readSlice, this]; omega
  rw [hzAddr]
  have hpa_align : (x21 + BitVec.ofNat 64 (32 * b)).toNat % 16 = 0 := by
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hpa_bnd : (x21 + BitVec.ofNat 64 (32 * b)).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hza_bnd : ((zBase + BitVec.ofNat 64 (8 * b)) + 128#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
      rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
      simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : x21 + BitVec.ofNat 64 (32 * b) = pairAddr at hx9 hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hx8 hza_bnd ⊢
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, rx8, rx9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, rx21, rx22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst0, fpsr0,
    ⟨rv0, v1, v2, v3, v4, v5, rv6, v7, rv8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx8 hx9 hx22 hv0 hv6 hv8 hNext
  subst hsp hx8 hx9 hx22
  rw [show ∀ a d : BitVec 64, (a + d) + 128#64 = Add.add a d + 128#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x0054
  rw [show ∀ a d : BitVec 64, Add.add a d + 128#64 = (a + d) + 128#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [readReg64_gpr_8]
  have ⟨hLo, hHi⟩ := hwStage7Pair_eq hs6 hs7 b hb rv0 rv6 rv8 hv0 hv6 hv8
  have hx9_step : ((x21 + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (x21 + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    rw [BitVec.add_assoc (x21 + _)]; exact hx9_next
  refine (show ∀ {ctx rest : SepProp} {r : MachineRegs},
      (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) →
      Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_
  intro rbCur
  refine Reaches.mono_pre ?_
    (hNext rbCur rfl hx8_next hx9_step rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [← hzAddr, hLo, hHi]; sep_perm

private theorem step_stage7_sub_from {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp x21 zBase : BitVec 64} {s6 s7 : Poly16}
    (hs6 : s6.size = 256) (hs7 : s7 = (neonNttStage16 2 64 s6).1)
    (hsp_align : sp.toNat % 16 = 0) (hx21_align : x21.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hx21_bnd : x21.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 → rb.sp = sp → rb.x8 = BitVec.ofNat 64 (8 * b) →
      rb.x9 = (x21 + BitVec.ofNat 64 (32 * b)) + 16#64 → rb.x22 = zBase →
      rb.simd.v0 = dup8x16 0xf301#16 →
      rb.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 →
      rb.simd.v8 = dup8x16 0x0d01#16 →
      (∀ (rb1 : MachineRegs),
        rb1.sp = sp → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
        rb1.x22 = zBase → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 →
        rb1.x26 = rb.x26 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
        rb1.simd.v8 = rb.simd.v8 → rb1.simd.v9 = rb.simd.v9 →
        rb1.simd.v10 = rb.simd.v10 → rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
        Reaches onExit (pl.atomAddr stage7SubAtom.id + 0x0058#64)
          (CodeAtomLoaded stage7SubAtom pl ∗ regsOwn rb1 ∗
            sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * b) 8 rem ∗
            vec16PairsFrom x21 .full (PolyVec128 s7) b rem ∗ R) post) →
      Reaches onExit (pl.atomAddr stage7SubAtom.id)
        (CodeAtomLoaded stage7SubAtom pl ∗ regsOwn rb ∗
          sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * b) 8 rem ∗
          vec16PairsFrom x21 .full (PolyVec128 s6) b rem ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b rb R post hsum _ hsp hx8 hx9 hx22 hv0 hv6 hv8 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [sliceSlots, vec16PairsFrom]
      refine Reaches.mono_pre ?_
        (step_stage7_body (R := R) hs6 hs7 (by decide) hsp_align hx21_align hz_bnd hx21_bnd
          hsp hx8 hx9 hx22 hv0 hv6 hv8
          fun rb1 h1 _ _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hpst _ _ h18 h19 h20 h21 h22 => ?_)
      · sep_perm
      have hpst_eq : rb1.pstate = subPState 0x80#64 0x80#64 := by simpa using hpst
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, rx21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst_eq; subst hpst_eq
      sym_branch hbr
      refine Reaches.mono_pre ?_
        (hDone _ h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h18 h19 h20 h21 h22)
      dsimp only [sliceSlots, vec16PairsFrom]; sep_cancel
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      dsimp only [sliceSlots, vec16PairsFrom]
      refine Reaches.mono_pre ?_
        (step_stage7_body
          (R := sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * b + 8) 8 (rem' + 1) ∗
                vec16PairsFrom x21 .full (PolyVec128 s6) (b + 1) (rem' + 1) ∗ R)
          hs6 hs7 hb hsp_align hx21_align hz_bnd hx21_bnd
          hsp hx8 hx9 hx22 hv0 hv6 hv8
          fun rb1 h1 hx8_1 hx9_1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hpst hv0_1 hv6_1 h18 h19 h20 h21 h22 => ?_)
      · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, rx21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst; subst hpst
      sym_branch hbr
      · rw [BitVec.add_zero]
        have hmul : 8 * b + 8 = 8 * (b + 1) := by omega
        rw [hmul]
        refine Reaches.mono_pre ?_
          (ih (b + 1)
            (R := ptsTo ((zBase + 128#64) + BitVec.ofNat 64 (8 * b)) .discarded
                (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8) ∗
              ptsTo (x21 + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (PolyVec128 s7 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
                 leBytes128 (PolyVec128 s7 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) h1 hx8_1 hx9_1 h7
            (hv0_1.trans hv0) (hv6_1.trans hv6) (h18.trans hv8)
            fun rb2 g1 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g18 g19 g20 g21 g22 => ?_)
        · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
        refine Reaches.mono_pre ?_
          (hDone rb2 g1 (g4.trans h4) (g5.trans h5) (g6.trans h6) g7 (g8.trans h8) (g9.trans h9)
            (g10.trans h10) (g11.trans h11) (g12.trans h12) (g13.trans h13) (g14.trans h14)
            (g18.trans h18) (g19.trans h19) (g20.trans h20) (g21.trans h21) (g22.trans h22))
        dsimp only [sliceSlots, vec16PairsFrom]; rw [hmul]; sep_perm
      · rw [bne_0x80_true_of_lt hlt16] at hbr; cases hbr

private theorem cst16_off3e0_eq_leBytes128 :
    libcrux_ml_kem_cst16_off3e0Atom.bytes =
      leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) := by
  decide

private theorem step_stage7_setup_sub {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp x23 : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0)
    (hsp_bnd : sp.toNat + 0x260 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx23 : rb.x23 = x23)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp → rb1.x8 = 0#64 → rb1.x9 = x23 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x23 = x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 →
      rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.simd.v0 = rb.simd.v0 →
      rb1.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 →
      rb1.simd.v8 = rb.simd.v8 → rb1.simd.v9 = rb.simd.v9 →
      rb1.simd.v10 = rb.simd.v10 → rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      Reaches onExit (pl.atomAddr stage7SetupSubAtom.id + 0x000c#64)
        (CodeAtomLoaded stage7SetupSubAtom pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr stage7SetupSubAtom.id)
      (CodeAtomLoaded stage7SetupSubAtom pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ R) post := by
  rw [cst16_off3e0_eq_leBytes128]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pc0, pst,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx23 hNext; subst hsp hx23
  ntt768_chunk_steps (chunk := 8, maxChunks := 1, latch := false) to 0x000c
  refine (show ∀ {ctx rest : SepProp} {r : MachineRegs},
      (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) →
      Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_
  intro rbCur
  refine Reaches.mono_pre ?_
    (hNext rbCur rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [← cst16_off3e0_eq_leBytes128]; sep_perm

/-- Combined parent-atom contract `[0x14a4 .. 0x1568]` for Stage 6 (`len = 4`) + Stage 7 (`len = 2`). -/
theorem step_ntt67 {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs}
    {sp x21 zBase : BitVec 64} {s5 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs5 : s5.size = 256)
    (hsp_align : sp.toNat % 16 = 0)
    (hx21_align : x21.toNat % 16 = 0)
    (hsp_bnd : sp.toNat + 0x260 ≤ 2 ^ 64)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64)
    (hx21_bnd : x21.toNat + 512 ≤ 2 ^ 64)
    (hsp : rb.sp = sp)
    (hx8 : rb.x8 = 0#64)
    (hx9 : rb.x9 = x21 + 16#64)
    (hx19 : rb.x19 = 0xf301#64)
    (hx21 : rb.x21 = x21)
    (hx22 : rb.x22 = zBase)
    (hx23 : rb.x23 = x21 + 16#64)
    (hv6 : rb.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    (hv8 : rb.simd.v8 = dup8x16 0x0d01#16)
    (hNext : ∀ (s7 : Poly16) (rb1 : MachineRegs),
      s7.size = 256 →
      s7 = (neonNttStage16 2 64 (neonNttStage16 4 32 s5).1).1 →
      rb1.sp = sp → rb1.x19 = 0xf301#64 → rb1.x20 = rb.x20 → rb1.x21 = x21 →
      rb1.x22 = zBase → rb1.x23 = x21 + 16#64 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 →
      rb1.x26 = rb.x26 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.simd.v8 = dup8x16 0x0d01#16 → rb1.simd.v9 = rb.simd.v9 →
      rb1.simd.v10 = rb.simd.v10 → rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1568#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb1 ∗
          ptsTo zBase .discarded zetasAtom.bytes ∗
          ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
          vec16PairsFrom x21 .full (PolyVec128 s7) 0 16 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗
        ptsTo zBase .discarded zetasAtom.bytes ∗
        ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        vec16PairsFrom x21 .full (PolyVec128 s5) 0 16 ∗ R) post := by
  set s6 := (neonNttStage16 4 32 s5).1 with hs6
  set s7 := (neonNttStage16 2 64 s6).1 with hs7
  have hs6_sz : s6.size = 256 := neonNttStage16_size 32 hs5 (by decide) (by decide)
  have hs7_sz : s7.size = 256 := neonNttStage16_size 64 hs6_sz (by decide) (by decide)
  have hSub6 : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded stage6SubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x0060) rfl (by decide) (by decide) (by decide)
      (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  have hSub7S : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded stage7SetupSubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1504#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x000c) rfl (by decide) (by decide) (by decide)
      (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  have hSub7 : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded stage7SubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1510#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x0058) rfl (by decide) (by decide) (by decide)
      (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  have hZeta := zetas_slices_extract zBase
  have hDup : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗
        ptsTo zBase .discarded zetasAtom.bytes ∗
        ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        vec16PairsFrom x21 .full (PolyVec128 s5) 0 16 ∗ R) ⊢
      (CodeAtomLoaded stage6SubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64)) ∗ regsOwn rb ∗
        sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * 0) 4 16 ∗
        vec16PairsFrom x21 .full (PolyVec128 s5) 0 16 ∗
        (sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * 0) 8 16 ∗
         ptsTo zBase .discarded zetasAtom.bytes ∗
         ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
         R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    simp only [Nat.mul_zero]
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)]
    conv => lhs; rhs; rhs; lhs; rw [AtomSep.pers_dup (ptsTo zBase .discarded zetasAtom.bytes)]
    refine Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub6 (Entails.refl _))
        (AtomSep.sepConj_mono (Entails.refl _)
          (AtomSep.sepConj_mono (AtomSep.sepConj_mono hZeta (Entails.refl _)) (Entails.refl _)))) ?_
    sep_perm
  have hx9_0 : rb.x9 = (x21 + BitVec.ofNat 64 (32 * 0)) + 16#64 := by simpa using hx9
  refine Reaches.mono_pre hDup ?_
  refine step_stage6_sub_from (pl := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64))
    hs5 hs6 hsp_align hx21_align hz_bnd hx21_bnd 16 0 (by decide) (by decide)
    hsp hx8 hx9_0 hx19 hx22 hv6 hv8
    (fun rb1 g1 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 gv0 g18 g19 g20 g21 g22 => ?_)
  dsimp only [shiftPl]
  have hPc6 : (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64) + 0x0060#64 =
      pl0.atomAddr decapsulateNeonAtom.id + 0x1504#64 := by rw [BitVec.add_assoc]; rfl
  rw [hPc6]
  have hToSetup : (CodeAtomLoaded stage6SubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64)) ∗ regsOwn rb1 ∗
        sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * 0) 4 16 ∗
        vec16PairsFrom x21 .full (PolyVec128 s6) 0 16 ∗
        (sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * 0) 8 16 ∗
         ptsTo zBase .discarded zetasAtom.bytes ∗
         ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
         R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) ⊢
      (CodeAtomLoaded stage7SetupSubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1504#64)) ∗ regsOwn rb1 ∗
        ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        (sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * 0) 8 16 ∗
         vec16PairsFrom x21 .full (PolyVec128 s6) 0 16 ∗
         ptsTo zBase .discarded zetasAtom.bytes ∗
         R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    have hpParent : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
        CodeAtomLoaded stage7SetupSubAtom
          (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1504#64)) ∗
          CodeAtomLoaded decapsulateNeonAtom pl0 := by
      conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)]
      exact AtomSep.sepConj_mono hSub7S (Entails.refl _)
    refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) <|
      AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) <|
      AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) <|
      AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) hpParent) ?_
    sep_perm
  refine Reaches.mono_pre hToSetup ?_
  refine step_stage7_setup_sub (pl := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1504#64))
    hsp_align hsp_bnd g1 (g8.trans hx23)
    (fun rb2 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 kv0 kv6 k18 k19 k20 k21 k22 => ?_)
  dsimp only [shiftPl]
  have hPc7S : (pl0.atomAddr decapsulateNeonAtom.id + 0x1504#64) + 0x000c#64 =
      pl0.atomAddr decapsulateNeonAtom.id + 0x1510#64 := by rw [BitVec.add_assoc]; rfl
  rw [hPc7S]
  have hTo7 : (CodeAtomLoaded stage7SetupSubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1504#64)) ∗ regsOwn rb2 ∗
        ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        (sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * 0) 8 16 ∗
         vec16PairsFrom x21 .full (PolyVec128 s6) 0 16 ∗
         ptsTo zBase .discarded zetasAtom.bytes ∗
         R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) ⊢
      (CodeAtomLoaded stage7SubAtom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1510#64)) ∗ regsOwn rb2 ∗
        sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * 0) 8 16 ∗
        vec16PairsFrom x21 .full (PolyVec128 s6) 0 16 ∗
        (ptsTo zBase .discarded zetasAtom.bytes ∗
         ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
         R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    have hpParent : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
        CodeAtomLoaded stage7SubAtom
          (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1510#64)) ∗
          CodeAtomLoaded decapsulateNeonAtom pl0 := by
      conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)]
      exact AtomSep.sepConj_mono hSub7 (Entails.refl _)
    refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) <|
      AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) <|
      AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) <|
      AtomSep.sepConj_mono (Entails.refl _) hpParent) ?_
    sep_perm
  have k3_0 : rb2.x9 = (x21 + BitVec.ofNat 64 (32 * 0)) + 16#64 := by simpa using k3
  refine Reaches.mono_pre hTo7 ?_
  refine step_stage7_sub_from (pl := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1510#64))
    hs6_sz hs7 hsp_align hx21_align hz_bnd hx21_bnd 16 0 (by decide) (by decide)
    k1 k2 k3_0 (k7.trans g7) (kv0.trans gv0) kv6 (k18.trans (g18.trans hv8))
    (fun rb3 m1 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m18 m19 m20 m21 m22 => ?_)
  dsimp only [shiftPl]
  have hPc7 : (pl0.atomAddr decapsulateNeonAtom.id + 0x1510#64) + 0x0058#64 =
      pl0.atomAddr decapsulateNeonAtom.id + 0x1568#64 := by rw [BitVec.add_assoc]; rfl
  rw [hPc7]
  refine Reaches.mono_pre ?_
    (hNext s7 rb3 hs7_sz rfl m1
      (m4.trans (k4.trans g4))
      (m5.trans (k5.trans g5))
      (m6.trans (k6.trans (g6.trans hx21)))
      m7
      (m8.trans k8)
      (m9.trans (k9.trans g9))
      (m10.trans (k10.trans g10))
      (m11.trans (k11.trans g11))
      (m12.trans (k12.trans g12))
      (m13.trans (k13.trans g13))
      (m14.trans (k14.trans g14))
      (m18.trans (k18.trans (g18.trans hv8)))
      (m19.trans (k19.trans g19))
      (m20.trans (k20.trans g20))
      (m21.trans (k21.trans g21))
      (m22.trans (k22.trans g22)))
  dsimp only [sliceSlots]
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt67
