/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Phase `P9` (`+0x28c4..+0x2980`) & `P10` Pure Helpers (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9`)

Defines the `segP9`/`segP10*` sub-atoms, pure NEON Montgomery-1441 / Barrett / 4-bit compression
lemmas, and the `0-sorry` symbolic execution of the `P9` normalization + error/message addition
loop (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches ptsTo regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.MLKEM (
  Poly16 neonMontgomeryMul16 neonMontgomeryReduce16 neonBarrettReduce16 neonCompressSerialize4
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane32 pack4x32 dup8x16 ext_lane16 ext_lane32
  lane32_pack4x32 lane16_dup8x16 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSqdmulh4s simdSshr8h
  simdUshl8h simdCmltZero8h simdTrn1_8h
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (montgomery_precomp_mul)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h lane16_simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h simdBarrett8h_eq_mla
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress8h lane16_neonCompress8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (
  neonSerialize4Bytes neonCompressSerialize4_eq_flatten
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  simdAdd4s simdShl4s simdUshr4s dup4x32
  lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (cst3bb0Vec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2 pairSlots32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop (polyPairFn)

/-! ## 1. Sub-Atoms `segP9`, `segP10a`, `segP10pre`, `segP10b` & Pure Bridge Lemmas -/

@[expose] def segP9     : CodeAtom := subAtom 16 (slice_sub_atom% encaps2Atom 0x28c4 0x00bc)
@[expose] def segP10a   : CodeAtom := subAtom 17 (slice_sub_atom% encaps2Atom 0x2980 0x002c)
@[expose] def segP10pre : CodeAtom := subAtom 20 (slice_sub_atom% encaps2Atom 0x29b8 0x0008)
@[expose] def segP10b   : CodeAtom := subAtom 18 (slice_sub_atom% encaps2Atom 0x29c0 0x0100)

set_option maxRecDepth 4096 in
theorem segP9_len : segP9.bytes.length = 0x00bc := rfl
theorem segP9_norel : segP9.relocs = [] := rfl
theorem segP9_al : Nat.max segP9.align 4 % 4 = 0 := rfl
theorem segP10a_len : segP10a.bytes.length = 0x002c := rfl
theorem segP10a_norel : segP10a.relocs = [] := rfl
theorem segP10a_al : Nat.max segP10a.align 4 % 4 = 0 := rfl
theorem segP10pre_len : segP10pre.bytes.length = 0x0008 := rfl
theorem segP10pre_norel : segP10pre.relocs = [] := rfl
theorem segP10pre_al : Nat.max segP10pre.align 4 % 4 = 0 := rfl
set_option maxRecDepth 4096 in
theorem segP10b_len : segP10b.bytes.length = 0x0100 := rfl
theorem segP10b_norel : segP10b.relocs = [] := rfl
theorem segP10b_al : Nat.max segP10b.align 4 % 4 = 0 := rfl

set_option maxRecDepth 65536 in
theorem subslice_p9 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP9 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x28c4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x28c4) (len := 0x00bc) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
theorem subslice_p10a (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP10a (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2980#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x2980) (len := 0x002c) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
theorem subslice_p10pre (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP10pre (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x29b8#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x29b8) (len := 0x0008) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
theorem subslice_p10b (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP10b (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x29c0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x29c0) (len := 0x0100) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

@[expose] def vPolyOf (inv err2 msgPoly : Poly16) : Poly16 :=
  Array.ofFn (n := 256) fun ⟨i, _⟩ =>
    let normal := neonMontgomeryMul16 (inv.getD i 0#16) 1441#16
    let sum1 := err2.getD i 0#16 + msgPoly.getD i 0#16
    neonBarrettReduce16 (normal + sum1)

private theorem p9_mont1441_eq (invVec : BitVec 128) :
    simdSub8h
      (simdSshr8h (simdSqdmulh8h invVec (dup8x16 1441#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h invVec (dup8x16 55457#16)) (dup8x16 3329#16)) 1) =
    simdMontMul8h invVec (dup8x16 1441#16) := by
  have hm : (55457#16 : BitVec 16) = 1441#16 * 62209#16 := by decide
  apply ext_lane16; intro j
  simp only [hm, lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16, montgomery_precomp_mul]

private theorem getD_vPolyOf (inv err2 msgPoly : Poly16) {k : Nat} (hk : k < 256) :
    (vPolyOf inv err2 msgPoly).getD k 0#16 =
      neonBarrettReduce16
        (neonMontgomeryMul16 (inv.getD k 0#16) 1441#16 +
          (err2.getD k 0#16 + msgPoly.getD k 0#16)) := by
  simp [vPolyOf, Array.getD, hk]

private theorem p9_pair_eq_vPolyOf (inv err2 msgPoly : Poly16) {c : Nat} (hc : c < 16) :
    let e0 := simdBarrett8h (simdAdd8h (simdAdd8h (polyPairFn err2 c).1 (polyPairFn msgPoly c).1)
                (simdMontMul8h (polyPairFn inv c).1 (dup8x16 1441#16)))
    let e1 := simdBarrett8h (simdAdd8h (simdMontMul8h (polyPairFn inv c).2 (dup8x16 1441#16))
                (simdAdd8h (polyPairFn err2 c).2 (polyPairFn msgPoly c).2))
    (e0, e1) = polyPairFn (vPolyOf inv err2 msgPoly) c := by
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only [polyPairFn]
  apply Prod.ext <;> (apply ext_lane16; intro j)
  · have hlt : 8 * (2 * c) + j.val < 256 := by omega
    simp only [lane16_simdBarrett8h, lane16_simdAdd8h, lane16_simdMontMul8h, lane16_dup8x16,
      lane16_polyVec128, hm0, getD_vPolyOf inv err2 msgPoly hlt]
    exact congrArg neonBarrettReduce16 (BitVec.add_comm _ _)
  · have hlt : 8 * (2 * c + 1) + j.val < 256 := by omega
    simp only [lane16_simdBarrett8h, lane16_simdAdd8h, lane16_simdMontMul8h, lane16_dup8x16,
      lane16_polyVec128, hm1, getD_vPolyOf inv err2 msgPoly hlt]

private theorem lane32_and (a b : BitVec 128) (i : Fin 4) :
    lane32 (a &&& b) i = lane32 a i &&& lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane32, hk]

theorem p10_compress_step_eq (vn : BitVec 128) :
    let u := simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn
    let evenIn := simdAdd4s (simdShl4s u 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32)
    let oddIn := simdAdd4s (simdUshr4s u 12 &&& dup4x32 0xfffffff0#32) (dup4x32 1664#32)
    let evenOut := simdUshr4s (simdSqdmulh4s evenIn (dup4x32 10321340#32)) 4
    let oddOut := simdUshr4s (simdSqdmulh4s oddIn (dup4x32 10321340#32)) 4
    (simdTrn1_8h evenOut oddOut &&& dup8x16 0x000f#16) = neonCompress8h 4 vn := by
  dsimp only
  unfold neonCompress8h
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]
  rw [hu]
  set u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  have heven : simdAdd4s (simdShl4s u 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32) =
      pack4x32 (fun k => ((lane32 u k <<< 4) &&& (0x0000ffff#32 <<< 4)) + 1664#32) := by
    apply ext_lane32; intro k
    simp [lane32_simdAdd4s, lane32_simdShl4s, lane32_pack4x32, dup4x32, lane32_and,
      show (0x0000ffff#32 <<< 4 : BitVec 32) = 0x000ffff0#32 by decide]
  have hodd : simdAdd4s (simdUshr4s u 12 &&& dup4x32 0xfffffff0#32) (dup4x32 1664#32) =
      pack4x32 (fun k => ((lane32 u k >>> (16 - 4)) &&& (0x0000ffff#32 <<< 4)) + 1664#32) := by
    apply ext_lane32; intro k
    simp only [Nat.reduceSub, lane32_simdAdd4s, lane32_and, lane32_simdUshr4s, dup4x32, lane32_pack4x32]
    congr 1
    have hlow20 : (lane32 u k >>> 12) &&& 0x000fffff#32 = lane32 u k >>> 12 := by
      apply BitVec.eq_of_toNat_eq
      change ((lane32 u k).toNat >>> 12) &&& (2 ^ 20 - 1) = (lane32 u k).toNat >>> 12
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by have := (lane32 u k).isLt; omega)
    calc (lane32 u k >>> 12) &&& 0xfffffff0#32
      _ = ((lane32 u k >>> 12) &&& 0x000fffff#32) &&& 0xfffffff0#32 := by rw [hlow20]
      _ = (lane32 u k >>> 12) &&& (0x000fffff#32 &&& 0xfffffff0#32) := BitVec.and_assoc _ _ _
      _ = (lane32 u k >>> 12) &&& (0x0000ffff#32 <<< 4) := by
          rw [show (0x000fffff#32 &&& 0xfffffff0#32 : BitVec 32) = 0x0000ffff#32 <<< 4 by decide]
  rw [heven, hodd]
  rfl

theorem p10_serialize_pair_eq (v0 v1 : BitVec 128) :
    simdUshl8h (neonCompress8h 4 v0) cst3bb0Vec =
      simdUshl8h (neonCompress8h 4 v0 &&& dup8x16 0x000f#16) cst3bb0Vec ∧
    simdUshl8h (neonCompress8h 4 v1) cst3bb0Vec =
      simdUshl8h (neonCompress8h 4 v1 &&& dup8x16 0x000f#16) cst3bb0Vec := by
  have hand (w : BitVec 128) : (neonCompress8h 4 w &&& dup8x16 0x000f#16) = neonCompress8h 4 w := by
    unfold neonCompress8h
    change (_ &&& dup8x16 0x000f#16) &&& dup8x16 0x000f#16 = _ &&& dup8x16 0x000f#16
    rw [BitVec.and_assoc, BitVec.and_self]
  exact ⟨by rw [hand], by rw [hand]⟩

theorem p10_flatten_eq_compressSerialize4 (vPoly : Poly16) :
    ((List.range 16).map fun c =>
      neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly c).1)
                          (neonCompress8h 4 (polyPairFn vPoly c).2)).flatten =
    neonCompressSerialize4 vPoly := by
  refine neonCompressSerialize4_eq_flatten vPoly
    (fun c => neonCompress8h 4 (polyPairFn vPoly c).1)
    (fun c => neonCompress8h 4 (polyPairFn vPoly c).2) ?_ ?_
  · intro c hc j
    rw [lane16_neonCompress8h (by decide) (by decide)]
    dsimp only [polyPairFn]
    rw [lane16_polyVec128]
    dsimp only
    rw [Nat.mod_eq_of_lt (show 2 * c < 32 by omega),
        show 8 * (2 * c) + j.val = 16 * c + j.val by omega]
    rfl
  · intro c hc j
    rw [lane16_neonCompress8h (by decide) (by decide)]
    dsimp only [polyPairFn]
    rw [lane16_polyVec128]
    dsimp only
    rw [Nat.mod_eq_of_lt (show 2 * c + 1 < 32 by omega),
        show 8 * (2 * c + 1) + j.val = 16 * c + 8 + j.val by omega]
    rfl

/-! ## 2. Stepping `P9` (`+0x28c4 .. +0x2980`) -/

theorem bv_mul32_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

theorem bv_mul8_succ (c : Nat) :
    BitVec.ofNat 64 (8 * c) + 8#64 = BitVec.ofNat 64 (8 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

theorem hr32 (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold AtomSep.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (by simp)

theorem dup8x16_trunc64 (n : Nat) :
    dup8x16 ((BitVec.ofNat 64 n).truncate 16) = dup8x16 (BitVec.ofNat 16 n) := by
  apply congrArg dup8x16; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

theorem dup4x32_trunc64 (n : Nat) :
    dup4x32 ((BitVec.ofNat 64 n).truncate 32) = dup4x32 (BitVec.ofNat 32 n) := by
  apply congrArg dup4x32; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p9_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {inv err2 msgPoly : Poly16} {c rem : Nat}
    {rb : MachineRegs} {invBase errBase msgBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsum : c + rem = 16) (hrem_pos : 0 < rem)
    (hx8 : rb.x8 = (invBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx9 : rb.x9 = (msgBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx10 : rb.x10 = (errBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 rem)
    (hx12 : rb.x12 = 1441#64) (hx13 : rb.x13 = 55457#64)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = dup8x16 1024#16) (hv19 : rb.simd.v19 = dup8x16 0xf2ff#16)
    (hcont_next : 1 < rem → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp →
      rb1.x8 = (invBase + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x9 = (msgBase + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x10 = (errBase + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x11 = BitVec.ofNat 64 (rem - 1) →
      rb1.x12 = 1441#64 → rb1.x13 = 55457#64 → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v16 = dup8x16 3329#16 → rb1.simd.v17 = dup8x16 20159#16 →
      rb1.simd.v18 = dup8x16 1024#16 → rb1.simd.v19 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr segP9.id + 0x0030#64)
        (CodeAtomLoaded segP9 pl ∗ regsOwn rb1 ∗
          ptsTo (invBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (vPolyOf inv err2 msgPoly) c).1 ++
             leBytes128 (polyPairFn (vPolyOf inv err2 msgPoly) c).2) ∗
          ptsTo (errBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn err2 c).1 ++ leBytes128 (polyPairFn err2 c).2) ∗
          ptsTo (msgBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn msgPoly c).1 ++ leBytes128 (polyPairFn msgPoly c).2) ∗ R) post)
    (hcont_done : rem = 1 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP9.id + 0x00bc#64)
        (CodeAtomLoaded segP9 pl ∗ regsOwn rb1 ∗
          ptsTo (invBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (vPolyOf inv err2 msgPoly) c).1 ++
             leBytes128 (polyPairFn (vPolyOf inv err2 msgPoly) c).2) ∗
          ptsTo (errBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn err2 c).1 ++ leBytes128 (polyPairFn err2 c).2) ∗
          ptsTo (msgBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn msgPoly c).1 ++ leBytes128 (polyPairFn msgPoly c).2) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP9.id + 0x0030#64)
      (CodeAtomLoaded segP9 pl ∗ regsOwn rb ∗
        ptsTo (invBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn inv c).1 ++ leBytes128 (polyPairFn inv c).2) ∗
        ptsTo (errBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn err2 c).1 ++ leBytes128 (polyPairFn err2 c).2) ∗
        ptsTo (msgBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn msgPoly c).1 ++ leBytes128 (polyPairFn msgPoly c).2) ∗ R) post := by
  generalize hInvP : invBase + BitVec.ofNat 64 (32 * c) = invPtr at hx8 hcont_next hcont_done ⊢
  generalize hMsgP : msgBase + BitVec.ofNat 64 (32 * c) = msgPtr at hx9 hcont_next hcont_done ⊢
  generalize hErrP : errBase + BitVec.ofNat 64 (32 * c) = errPtr at hx10 hcont_next hcont_done ⊢
  have hrb_ptrs : rb = { rb with
      x8 := invPtr + 16#64,
      x9 := msgPtr + 16#64,
      x10 := errPtr + 16#64 } := by
    cases rb; dsimp only at hx8 hx9 hx10; subst hx8 hx9 hx10; rfl
  have hl_inv : (leBytes128 (polyPairFn inv c).1 ++ leBytes128 (polyPairFn inv c).2).length = 32 := by simp
  have hl_err : (leBytes128 (polyPairFn err2 c).1 ++ leBytes128 (polyPairFn err2 c).2).length = 32 := by simp
  have hl_msg : (leBytes128 (polyPairFn msgPoly c).1 ++ leBytes128 (polyPairFn msgPoly c).2).length = 32 := by simp
  have hpair_eq := p9_pair_eq_vPolyOf inv err2 msgPoly hc
  have hp0 := congrArg Prod.fst hpair_eq
  have hp1 := congrArg Prod.snd hpair_eq
  dsimp only at hp0 hp1
  rw [hrb_ptrs]
  sym_encaps2_seg segP9 segP9_len segP9_norel segP9_al to 0x00b8
  sym_branch hb
  · have hrem_gt1 : 1 < rem := by
      by_contra hle
      have hr1 : rem = 1 := by omega
      subst hr1; simp [hx11] at hb
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hrem_gt1 rb1
        (by subst hrb1; rfl)
        (by subst hrb1 hInvP; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega)
        (by subst hrb1 hMsgP; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega)
        (by subst hrb1 hErrP; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega)
        (by subst hrb1; dsimp only; rw [hx11]; apply BitVec.eq_of_toNat_eq;
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
        (by subst hrb1; exact hx12) (by subst hrb1; exact hx13) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
        (by subst hrb1; exact hv16) (by subst hrb1; exact hv17)
        (by subst hrb1; exact hv18) (by subst hrb1; exact hv19))
    simp +zetaDelta only [hx12, hx13, hv16, hv17, hv18, hv19, dup8x16_trunc64,
      p9_mont1441_eq, simdBarrett8h_eq_mla, hp0, hp1]
    sep_frame
  · have hrem1 : rem = 1 := by
      by_contra hne
      have hgt1 : 1 < rem := by omega
      have hne_bv : BitVec.ofNat 64 rem ≠ 1#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hb (by simp [hx11, hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hrem1 rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))
    simp +zetaDelta only [hx12, hx13, hv16, hv17, hv18, hv19, dup8x16_trunc64,
      p9_mont1441_eq, simdBarrett8h_eq_mla, hp0, hp1]
    sep_frame

theorem step_p9_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {inv err2 msgPoly : Poly16}
    {rb : MachineRegs} {invBase errBase msgBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rem c : Nat) (hsum : c + rem = 16) (hrem_pos : 0 < rem)
    (hx8 : rb.x8 = (invBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx9 : rb.x9 = (msgBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx10 : rb.x10 = (errBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 rem)
    (hx12 : rb.x12 = 1441#64) (hx13 : rb.x13 = 55457#64)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = dup8x16 1024#16) (hv19 : rb.simd.v19 = dup8x16 0xf2ff#16)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP9.id + 0x00bc#64)
        (CodeAtomLoaded segP9 pl ∗ regsOwn rb1 ∗
          pairSlots32 rem (invBase + BitVec.ofNat 64 (32 * c))
            (fun i => polyPairFn (vPolyOf inv err2 msgPoly) (c + i)) ∗
          pairSlots32 rem (errBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn err2 (c + i)) ∗
          pairSlots32 rem (msgBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn msgPoly (c + i)) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP9.id + 0x0030#64)
      (CodeAtomLoaded segP9 pl ∗ regsOwn rb ∗
        pairSlots32 rem (invBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn inv (c + i)) ∗
        pairSlots32 rem (errBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn err2 (c + i)) ∗
        pairSlots32 rem (msgBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn msgPoly (c + i)) ∗ R) post := by
  induction rem generalizing c rb R with
  | zero => exact absurd hrem_pos (Nat.lt_irrefl 0)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [pairSlots32]; simp only [Nat.add_zero]
    refine Reaches.mono_pre (by sep_perm)
      (step_p9_iter (rb := rb) (inv := inv) (err2 := err2) (msgPoly := msgPoly)
        (R := pairSlots32 k ((invBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn inv (c + (i + 1))) ∗
              pairSlots32 k ((errBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn err2 (c + (i + 1))) ∗
              pairSlots32 k ((msgBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn msgPoly (c + (i + 1))) ∗ R)
        hc hsum (by omega) hx8 hx9 hx10 hx11 hx12 hx13 hv16 hv17 hv18 hv19
        (fun _ rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1 hx19_1 hx24_1 hv16_1 hv17_1 hv18_1 hv19_1 => ?_)
        (fun _ rb1 hsp1 hx19_1 hx24_1 => ?_))
    · have hk_pos : 0 < k := by omega
      have hadd_b (b : BitVec 64) : (b + BitVec.ofNat 64 (32 * c)) + 32#64 = b + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hfn (q : Poly16) : (fun i => polyPairFn q (c + (i + 1))) = (fun i => polyPairFn q (c + 1 + i)) := by
        funext i; congr 1; omega
      rw [hadd_b invBase, hadd_b errBase, hadd_b msgBase, hfn inv, hfn err2, hfn msgPoly]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1)
          (R := ptsTo (invBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn (vPolyOf inv err2 msgPoly) c).1 ++
                   leBytes128 (polyPairFn (vPolyOf inv err2 msgPoly) c).2) ∗
                ptsTo (errBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn err2 c).1 ++ leBytes128 (polyPairFn err2 c).2) ∗
                ptsTo (msgBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn msgPoly c).1 ++ leBytes128 (polyPairFn msgPoly c).2) ∗ R)
          (by omega) hk_pos hx8_1 hx9_1 hx10_1 (by simpa using hx11_1) hx12_1 hx13_1 hv16_1 hv17_1 hv18_1 hv19_1
          fun rb2 hsp2 hx19_2 hx24_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) (hx19_2.trans hx19_1)
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
      dsimp only [pairSlots32] at hGoal; simp only [Nat.add_zero] at hGoal
      rw [hadd_b invBase, hadd_b errBase, hadd_b msgBase,
          hfn (vPolyOf inv err2 msgPoly), hfn err2, hfn msgPoly] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx19_1 hx24_1
      dsimp only [pairSlots32] at hGoal ⊢; simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9
