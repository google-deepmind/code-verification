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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Phase `P5` Inner & Outer Loop Stepping (`+0x0bdc .. +0x0f5c`) (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop`)

Steps a single outer iteration `j < 3` of `segP5` (`+0x0bdc .. +0x0f5c`), including the 32-vector
scratch zeroing (`+0x0be8..+0x0c64`), 16-iteration NEON base-case multiplication loop
(`+0x0c68..+0x0d90` with all 4 `panic_const_neg_overflow` branches discharged), and 32-vector
accumulation (`+0x0d94..+0x0f58`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop

open Arm64 (word16OfBytesLE leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_length)
open AtomSep (SepProp Entails MachineRegs Reaches emp
  ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit
  regsOwn sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonPolyNttMul16)
open LibsignalBinary.Generated.Crypto (lanon_20fd3809e27370e8d94213001821c248_0Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  simdRev64_4s simdUzp1_4s simdIns16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  pairSlots zetas_atom_length zetas_read_u16 zetas_read_u16_ne_0x8000
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2
  uninitSlots zeroSlots16 zeroSlots16_eq_ptsTo
  uninitSlots32 pairSlots32 ptsToUninit_eq_uninitSlots32 pairSlots32_eq_pairSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure (
  unshufflePair nttMulChunkVecs nttMulChunkVecs_eq_polyVec128
)

/-! ## 1. Relocation-Free Sub-Atom `segP5` (`+0x0bdc .. +0x0f5c`) & Slot Helpers -/

@[expose] def segP5 : CodeAtom := subAtom 9 (slice_sub_atom% encaps2Atom 0x0bdc 0x0380)

set_option maxRecDepth 4096 in
private theorem segP5_len : segP5.bytes.length = 0x0380 := rfl
private theorem segP5_norel : segP5.relocs = [] := rfl
private theorem segP5_al : Nat.max segP5.align 4 % 4 = 0 := rfl

set_option maxRecDepth 65536 in
theorem subslice_p5 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP5 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0bdc#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0bdc) (len := 0x0380) rfl
    (hbnd := by rw [encaps2_bytes_len]; decide)

@[expose] def zetaSlots8 : Nat → BitVec 64 → Nat → SepProp
  | 0, _, _ => emp
  | n + 1, base, c =>
    ptsTo base .discarded
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) ∗
    zetaSlots8 n (base + 8#64) (c + 1)

private theorem zetaSlots8_eq_slice :
    ∀ (n : Nat) (base : BitVec 64) (c : Nat),
      128 + 8 * (c + n) ≤ 256 →
      ptsTo base .discarded
        (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) (8 * n)) =
      zetaSlots8 n base c
  | 0, base, c, _ => by simp [zetaSlots8, AtomSep.Pure.readSlice]
  | n + 1, base, c, hbnd => by
    have hzlen := zetas_atom_length
    have hmul : 8 * (n + 1) = 8 + 8 * n := by omega
    have hsl :
        AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) (8 * (n + 1)) =
        AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8 ++
        AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * (c + 1)) (8 * n) := by
      unfold AtomSep.Pure.readSlice
      rw [hmul, ← List.take_append_drop 8 ((lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (128 + 8 * c)).take (8 + 8 * n)),
          List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
          Nat.add_sub_cancel_left, show 128 + 8 * c + 8 = 128 + 8 * (c + 1) by omega]
    have hl1 : (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8).length = 8 :=
      AtomSep.Pure.readSlice_length (by omega)
    have hl2 : (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * (c + 1)) (8 * n)).length = 8 * n :=
      AtomSep.Pure.readSlice_length (by omega)
    rw [hsl, ptsTo_append (by omega), hl1, show BitVec.ofNat 64 8 = 8#64 from rfl,
        zetaSlots8_eq_slice n (base + 8#64) (c + 1) (by omega)]
    rfl

theorem zetas_split_slots (zBase : BitVec 64) :
    ptsTo zBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes =
      (ptsTo zBase .discarded (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take 128) ∗
       zetaSlots8 16 (zBase + 128#64) 0) := by
  have hzlen := zetas_atom_length
  have heq : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes =
      lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take 128 ++
      AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * 0) (8 * 16) := by
    unfold AtomSep.Pure.readSlice
    rw [Nat.mul_zero, Nat.add_zero,
        show (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop 128).take 128 =
          lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop 128 by
          apply List.take_of_length_le; simp [hzlen],
        List.take_append_drop]
  have hl1 : (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take 128).length = 128 := by simp [hzlen]
  have hl2 : (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * 0) (8 * 16)).length = 128 :=
    AtomSep.Pure.readSlice_length (by omega)
  conv_lhs => rw [heq]
  rw [ptsTo_append (by rw [hl1, hl2]; decide), hl1, show BitVec.ofNat 64 128 = 128#64 from rfl,
      zetaSlots8_eq_slice 16 (zBase + 128#64) 0 (by decide)]

private theorem readSlice_zeta8 {c i : Nat} (hc : c < 16) (hi : i < 4) :
    word16OfBytesLE
      (AtomSep.Pure.readSlice
        (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8)
        (2 * i) 2) 0 =
    zetaTableAt (64 + 4 * c + i) := by
  have hzlen := zetas_atom_length
  have hnest :
      AtomSep.Pure.readSlice
        (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8)
        (2 * i) 2 =
      AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes
        (2 * (64 + 4 * c + i)) 2 := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
        show 128 + 8 * c + 2 * i = 2 * (64 + 4 * c + i) by omega]
  rw [hnest]
  exact zetas_read_u16 ⟨64 + 4 * c + i, by omega⟩

private theorem trunc32_zext64_16 (z : BitVec 16) :
    (z.zeroExtend 64).truncate 32 = z.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem trunc32_zext64_zext32_16 (z : BitVec 16) :
    ((z.zeroExtend 32).zeroExtend 64).truncate 32 = z.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem trunc16_zext64_16 (z : BitVec 16) :
    (z.zeroExtend 64).truncate 16 = z := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem trunc16_zext32_16 (z : BitVec 16) :
    (z.zeroExtend 32).truncate 16 = z := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem trunc16_sub0_32 (x : BitVec 32) :
    ((0#32 - x).zeroExtend 64).truncate 16 = -(x.truncate 16) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg]

private theorem trunc16_sub_zero64 (x : BitVec 32) :
    ((BitVec.truncate 32 0#64 - x).zeroExtend 64).truncate 16 = -(x.truncate 16) :=
  trunc16_sub0_32 x

private theorem bv_mul32_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

@[expose] def polyPairFn (p : Poly16) (c : Nat) : BitVec 128 × BitVec 128 :=
  (PolyVec128 p ⟨(2 * c) % 32, by omega⟩, PolyVec128 p ⟨(2 * c + 1) % 32, by omega⟩)

/-! ## 2. `P5` Inner Loop (`+0x0c68 .. +0x0d90`, `segP5` `0x008c .. 0x01b8`) -/

@[expose] def accRegsInv (rb : MachineRegs) (acc : Fin 32 → BitVec 128) : Prop :=
  rb.simd.v0 = 0#128 ∧
  rb.simd.v22 = acc ⟨13, by decide⟩ ∧ rb.simd.v23 = acc ⟨14, by decide⟩ ∧
  rb.simd.v24 = acc ⟨15, by decide⟩ ∧ rb.simd.v25 = acc ⟨16, by decide⟩ ∧
  rb.simd.v26 = acc ⟨17, by decide⟩ ∧ rb.simd.v27 = acc ⟨18, by decide⟩ ∧
  rb.simd.v28 = acc ⟨19, by decide⟩ ∧ rb.simd.v29 = acc ⟨20, by decide⟩ ∧
  rb.simd.v30 = acc ⟨21, by decide⟩ ∧ rb.simd.v31 = acc ⟨22, by decide⟩ ∧
  rb.simd.v8 = acc ⟨23, by decide⟩ ∧ rb.simd.v9 = acc ⟨24, by decide⟩ ∧
  rb.simd.v10 = acc ⟨25, by decide⟩ ∧ rb.simd.v11 = acc ⟨26, by decide⟩ ∧
  rb.simd.v12 = acc ⟨27, by decide⟩ ∧ rb.simd.v13 = acc ⟨28, by decide⟩ ∧
  rb.simd.v14 = acc ⟨29, by decide⟩ ∧ rb.simd.v15 = acc ⟨30, by decide⟩ ∧
  rb.simd.v1 = acc ⟨31, by decide⟩

@[expose] def accSpillFn (acc : Fin 32 → BitVec 128) (s : Nat) : BitVec 128 × BitVec 128 :=
  (acc ⟨(11 - 2 * s) % 32, by omega⟩, acc ⟨(10 - 2 * s) % 32, by omega⟩)

@[expose] def nextAcc (prod : Poly16) (acc : Fin 32 → BitVec 128) (vIdx : Fin 32) : BitVec 128 :=
  simdAdd8h (PolyVec128 prod vIdx) (acc vIdx)

private theorem step_p5_inner_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {lhs rhs : Poly16} {c : Nat}
    {rb : MachineRegs} {lhsBase rhsBase prodBase zPtr : BitVec 64}
    {acc : Fin 32 → BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16)
    (hx11 : rb.x11 = 62209#64) (hx12 : rb.x12 = 3329#64)
    (hx13 : rb.x13 = BitVec.ofNat 64 (32 * c))
    (hx14 : rb.x14 = zPtr + 6#64)
    (hx20 : rb.x20 = lhsBase) (hx10 : rb.x10 = rhsBase) (hx21 : rb.x21 = prodBase)
    (hacc : accRegsInv rb acc)
    (hcont_next : c + 1 < 16 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x8 = rb.x8 → rb1.x9 = rb.x9 → rb1.x10 = rhsBase →
      rb1.x11 = 62209#64 → rb1.x12 = 3329#64 →
      rb1.x13 = BitVec.ofNat 64 (32 * (c + 1)) → rb1.x14 = (zPtr + 8#64) + 6#64 →
      rb1.x19 = rb.x19 → rb1.x20 = lhsBase → rb1.x21 = prodBase →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      accRegsInv rb1 acc →
      Reaches onExit (pl.atomAddr segP5.id + 0x008c#64)
        (CodeAtomLoaded segP5 pl ∗ regsOwn rb1 ∗
          ptsTo zPtr .discarded
            (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) ∗
          ptsTo (lhsBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn lhs c).1 ++ leBytes128 (polyPairFn lhs c).2) ∗
          ptsTo (rhsBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn rhs c).1 ++ leBytes128 (polyPairFn rhs c).2) ∗
          ptsTo (prodBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (neonPolyNttMul16 lhs rhs) c).1 ++
             leBytes128 (polyPairFn (neonPolyNttMul16 lhs rhs) c).2) ∗
          R) post)
    (hcont_done : c = 15 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x8 = rb.x8 → rb1.x9 = rb.x9 → rb1.x10 = rhsBase →
      rb1.x11 = 62209#64 → rb1.x12 = 3329#64 →
      rb1.x19 = rb.x19 → rb1.x20 = lhsBase → rb1.x21 = prodBase →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      accRegsInv rb1 acc →
      Reaches onExit (pl.atomAddr segP5.id + 0x01b8#64)
        (CodeAtomLoaded segP5 pl ∗ regsOwn rb1 ∗
          ptsTo zPtr .discarded
            (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) ∗
          ptsTo (lhsBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn lhs c).1 ++ leBytes128 (polyPairFn lhs c).2) ∗
          ptsTo (rhsBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn rhs c).1 ++ leBytes128 (polyPairFn rhs c).2) ∗
          ptsTo (prodBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (neonPolyNttMul16 lhs rhs) c).1 ++
             leBytes128 (polyPairFn (neonPolyNttMul16 lhs rhs) c).2) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP5.id + 0x008c#64)
      (CodeAtomLoaded segP5 pl ∗ regsOwn rb ∗
        ptsTo zPtr .discarded
          (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) ∗
        ptsTo (lhsBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn lhs c).1 ++ leBytes128 (polyPairFn lhs c).2) ∗
        ptsTo (rhsBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn rhs c).1 ++ leBytes128 (polyPairFn rhs c).2) ∗
        ptsToUninit (prodBase + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post := by
  subst hx20 hx10 hx21
  have hzlen := zetas_atom_length
  have hz8_len : (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8).length = 8 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hlhs_len : (leBytes128 (polyPairFn lhs c).1 ++ leBytes128 (polyPairFn lhs c).2).length = 32 := by simp
  have hrhs_len : (leBytes128 (polyPairFn rhs c).1 ++ leBytes128 (polyPairFn rhs c).2).length = 32 := by simp
  have hz0_eq : word16OfBytesLE
      (AtomSep.Pure.readSlice (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) 0 2) 0 =
      zetaTableAt (64 + 4 * c) := readSlice_zeta8 (i := 0) hc (by decide)
  have hz1_eq : word16OfBytesLE
      (AtomSep.Pure.readSlice (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) 2 2) 0 =
      zetaTableAt (64 + 4 * c + 1) := readSlice_zeta8 (i := 1) hc (by decide)
  have hz2_eq : word16OfBytesLE
      (AtomSep.Pure.readSlice (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) 4 2) 0 =
      zetaTableAt (64 + 4 * c + 2) := readSlice_zeta8 (i := 2) hc (by decide)
  have hz3_eq : word16OfBytesLE
      (AtomSep.Pure.readSlice (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) 6 2) 0 =
      zetaTableAt (64 + 4 * c + 3) := readSlice_zeta8 (i := 3) hc (by decide)
  have hrb_x14 : rb = { rb with x14 := zPtr + 6#64 } := by cases rb; dsimp only at hx14; subst hx14; rfl
  rw [← hx13, hrb_x14]
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x0094
  sym_branch hb0
  · exfalso
    rw [hz0_eq] at hb0
    exact zetas_read_u16_ne_0x8000 (64 + 4 * c) (by omega)
      (by simpa [trunc32_zext64_16, trunc32_zext64_zext32_16] using hb0)
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x00a0
  sym_branch hb1
  · exfalso
    rw [hz2_eq] at hb1
    exact zetas_read_u16_ne_0x8000 (64 + 4 * c + 2) (by omega)
      (by simpa [trunc32_zext64_16, trunc32_zext64_zext32_16] using hb1)
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x00ac
  sym_branch hb2
  · exfalso
    rw [hz1_eq] at hb2
    exact zetas_read_u16_ne_0x8000 (64 + 4 * c + 1) (by omega)
      (by simpa [trunc32_zext64_16, trunc32_zext64_zext32_16] using hb2)
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x00b8
  sym_branch hb3
  · exfalso
    rw [hz3_eq] at hb3
    exact zetas_read_u16_ne_0x8000 (64 + 4 * c + 3) (by omega)
      (by simpa [trunc32_zext64_16, trunc32_zext64_zext32_16] using hb3)
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x01b4
  have hmul_chunk := nttMulChunkVecs_eq_polyVec128 lhs rhs c hc
  have hmod0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hl0 : (polyPairFn lhs c).1 = PolyVec128 lhs ⟨2 * c, by omega⟩ := by
    dsimp only [polyPairFn]; congr 1; ext; exact hmod0
  have hl1 : (polyPairFn lhs c).2 = PolyVec128 lhs ⟨2 * c + 1, by omega⟩ := by
    dsimp only [polyPairFn]; congr 1; ext; exact hmod1
  have hr0 : (polyPairFn rhs c).1 = PolyVec128 rhs ⟨2 * c, by omega⟩ := by
    dsimp only [polyPairFn]; congr 1; ext; exact hmod0
  have hr1 : (polyPairFn rhs c).2 = PolyVec128 rhs ⟨2 * c + 1, by omega⟩ := by
    dsimp only [polyPairFn]; congr 1; ext; exact hmod1
  have hp0 : PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩ =
      (polyPairFn (neonPolyNttMul16 lhs rhs) c).1 := by
    dsimp only [polyPairFn]; congr 1; ext; exact hmod0.symm
  have hp1 : PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩ =
      (polyPairFn (neonPolyNttMul16 lhs rhs) c).2 := by
    dsimp only [polyPairFn]; congr 1; ext; exact hmod1.symm
  have hm0 := (congrArg Prod.fst hmul_chunk).trans hp0
  have hm1 := (congrArg Prod.snd hmul_chunk).trans hp1
  sym_branch hbLoop
  · have hc_lt : c + 1 < 16 := by
      by_contra hge
      have hc15 : c = 15 := by omega
      subst hc15
      simp [hx13] at hbLoop
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hc_lt rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact hx11) (by subst hrb1; exact hx12)
        (by subst hrb1; rw [hx13, bv_mul32_succ])
        (by subst hrb1; dsimp only; rw [BitVec.add_assoc]; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
        (by subst hrb1; exact hacc))
    simp +zetaDelta only [hx11, hx12, hx13, hz0_eq, hz1_eq, hz2_eq, hz3_eq, hl0, hl1, hr0, hr1]
    simp only [trunc16_zext64_16, trunc16_zext32_16, trunc16_sub_zero64]
    rw [← hm0, ← hm1]
    sep_frame
  · have hc15 : c = 15 := by
      by_contra hne
      have hlt : c + 1 < 16 := by omega
      rw [hx13, bv_mul32_succ] at hbLoop
      have hne_bv : BitVec.ofNat 64 (32 * (c + 1)) ≠ 512#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hbLoop (by simp [hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hc15 rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact hx11) (by subst hrb1; exact hx12)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
        (by subst hrb1; exact hacc))
    simp +zetaDelta only [hx11, hx12, hx13, hz0_eq, hz1_eq, hz2_eq, hz3_eq, hl0, hl1, hr0, hr1]
    simp only [trunc16_zext64_16, trunc16_zext32_16, trunc16_sub_zero64]
    rw [← hm0, ← hm1]
    sep_frame

private theorem step_p5_inner_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {lhs rhs : Poly16}
    {rb : MachineRegs} {lhsBase rhsBase prodBase zPtr : BitVec 64}
    {acc : Fin 32 → BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rem c : Nat) (hsum : c + rem = 16) (hrem_pos : 0 < rem)
    (hx11 : rb.x11 = 62209#64) (hx12 : rb.x12 = 3329#64)
    (hx13 : rb.x13 = BitVec.ofNat 64 (32 * c)) (hx14 : rb.x14 = zPtr + 6#64)
    (hx20 : rb.x20 = lhsBase) (hx10 : rb.x10 = rhsBase) (hx21 : rb.x21 = prodBase)
    (hacc : accRegsInv rb acc)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x8 = rb.x8 → rb1.x9 = rb.x9 → rb1.x10 = rhsBase →
      rb1.x11 = 62209#64 → rb1.x12 = 3329#64 →
      rb1.x19 = rb.x19 → rb1.x20 = lhsBase → rb1.x21 = prodBase →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      accRegsInv rb1 acc →
      Reaches onExit (pl.atomAddr segP5.id + 0x01b8#64)
        (CodeAtomLoaded segP5 pl ∗ regsOwn rb1 ∗
          zetaSlots8 rem zPtr c ∗
          pairSlots32 rem (lhsBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn lhs (c + i)) ∗
          pairSlots32 rem (rhsBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn rhs (c + i)) ∗
          pairSlots32 rem (prodBase + BitVec.ofNat 64 (32 * c))
            (fun i => polyPairFn (neonPolyNttMul16 lhs rhs) (c + i)) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP5.id + 0x008c#64)
      (CodeAtomLoaded segP5 pl ∗ regsOwn rb ∗
        zetaSlots8 rem zPtr c ∗
        pairSlots32 rem (lhsBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn lhs (c + i)) ∗
        pairSlots32 rem (rhsBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn rhs (c + i)) ∗
        uninitSlots32 rem (prodBase + BitVec.ofNat 64 (32 * c)) ∗ R) post := by
  induction rem generalizing c rb zPtr R with
  | zero => exact absurd hrem_pos (Nat.lt_irrefl 0)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [zetaSlots8, pairSlots32, uninitSlots32]
    simp only [Nat.add_zero]
    refine Reaches.mono_pre (by sep_perm)
      (step_p5_inner_iter (rb := rb) (lhs := lhs) (rhs := rhs)
        (R := zetaSlots8 k (zPtr + 8#64) (c + 1) ∗
              pairSlots32 k ((lhsBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn lhs (c + (i + 1))) ∗
              pairSlots32 k ((rhsBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn rhs (c + (i + 1))) ∗
              uninitSlots32 k ((prodBase + BitVec.ofNat 64 (32 * c)) + 32#64) ∗ R)
        hc hx11 hx12 hx13 hx14 hx20 hx10 hx21 hacc
        (fun hc_lt rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1 hx14_1 hx19_1 hx20_1 hx21_1 hx24_1 hacc_1 => ?_)
        (fun hc15 rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx19_1 hx20_1 hx21_1 hx24_1 hacc_1 => ?_))
    · have hk_pos : 0 < k := by omega
      have hadd_b (b : BitVec 64) : (b + BitVec.ofNat 64 (32 * c)) + 32#64 =
          b + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hfn (p : Poly16) : (fun i => polyPairFn p (c + (i + 1))) = (fun i => polyPairFn p (c + 1 + i)) := by
        funext i; congr 1; omega
      rw [hadd_b lhsBase, hadd_b rhsBase, hadd_b prodBase, hfn lhs, hfn rhs]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1)
          (R := ptsTo zPtr .discarded
                  (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8) ∗
                ptsTo (lhsBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn lhs c).1 ++ leBytes128 (polyPairFn lhs c).2) ∗
                ptsTo (rhsBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn rhs c).1 ++ leBytes128 (polyPairFn rhs c).2) ∗
                ptsTo (prodBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn (neonPolyNttMul16 lhs rhs) c).1 ++
                   leBytes128 (polyPairFn (neonPolyNttMul16 lhs rhs) c).2) ∗ R)
          (by omega) hk_pos hx11_1 hx12_1 hx13_1 hx14_1 hx20_1 hx10_1 hx21_1 hacc_1
          fun rb2 hsp2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx19_2 hx20_2 hx21_2 hx24_2 hacc_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) (hx8_2.trans hx8_1) (hx9_2.trans hx9_1) hx10_2 hx11_2 hx12_2
        (hx19_2.trans hx19_1) hx20_2 hx21_2
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
        hacc_2
      dsimp only [zetaSlots8, pairSlots32] at hGoal
      simp only [Nat.add_zero] at hGoal
      rw [hadd_b lhsBase, hadd_b rhsBase, hadd_b prodBase, hfn lhs, hfn rhs,
          hfn (neonPolyNttMul16 lhs rhs)] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx19_1 hx20_1 hx21_1 hx24_1 hacc_1
      dsimp only [zetaSlots8, pairSlots32, uninitSlots32] at hGoal ⊢
      simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

/-! ## 3. Accumulation (`0x01b8 .. 0x037c`) & Single Outer Iteration (`j < 3`) -/

private theorem eq_set_sp (rb : MachineRegs) {s : BitVec 64} (h : rb.sp = s) :
    rb = { rb with sp := s } := by
  cases rb; subst h; rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p5_accum {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {prod : Poly16} {j : Nat}
    {rbM : MachineRegs} {sp lhsBase rhsBase zBase : BitVec 64}
    {acc : Fin 32 → BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hj : j < 3) (hspM : rbM.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8M : rbM.x8 = BitVec.ofNat 64 (j + 1))
    (hx9M : rbM.x9 = zBase + 134#64) (hx10M : rbM.x10 = rhsBase)
    (hx11M : rbM.x11 = 62209#64) (hx12M : rbM.x12 = 3329#64)
    (hx20M : rbM.x20 = lhsBase) (hx21M : rbM.x21 = sp + 0x1570#64)
    (haccM : accRegsInv rbM acc)
    (hcont : ∀ rb1 : MachineRegs,
      let acc' := nextAcc prod acc
      rb1.sp = sp → rb1.x8 = BitVec.ofNat 64 (j + 1) → rb1.x9 = zBase + 134#64 →
      rb1.x10 = rhsBase + 0x200#64 → rb1.x11 = 62209#64 → rb1.x12 = 3329#64 →
      rb1.x19 = rbM.x19 → rb1.x20 = lhsBase + 0x200#64 → rb1.x21 = sp + 0x1570#64 →
      rb1.x24 = rbM.x24 ∧ rb1.x25 = rbM.x25 ∧ rb1.x26 = rbM.x26 ∧ rb1.x27 = rbM.x27 →
      accRegsInv rb1 acc' →
      Reaches onExit
        (if j + 1 < 3 then pl.atomAddr segP5.id + 0#64 else pl.atomAddr segP5.id + 0x0380#64)
        (CodeAtomLoaded segP5 pl ∗ regsOwn rb1 ∗
          ptsTo sp .full (leBytes128 (acc' ⟨12, by decide⟩)) ∗
          pairSlots32 6 (sp + 0x10#64) (accSpillFn acc') ∗
          pairSlots 16 (sp + 0xb70#64)
            (fun c => (acc' ⟨(2 * c) % 32, by omega⟩, acc' ⟨(2 * c + 1) % 32, by omega⟩)) ∗
          pairSlots 16 (sp + 0x1570#64) (polyPairFn prod) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP5.id + 0x01b8#64)
      (CodeAtomLoaded segP5 pl ∗ regsOwn rbM ∗
        ptsTo sp .full (leBytes128 (acc ⟨12, by decide⟩)) ∗
        pairSlots32 6 (sp + 0x10#64) (accSpillFn acc) ∗
        uninitSlots sp 0xb70 16 32 ∗
        pairSlots 16 (sp + 0x1570#64) (polyPairFn prod) ∗ R) post := by
  have hspM_al : rbM.sp.toNat % 16 = 0 := by rw [hspM]; exact hsp_al
  rw [eq_set_sp rbM hspM]
  dsimp only [pairSlots, pairSlots32, uninitSlots, polyPairFn, accSpillFn]
  simp only [Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add,
    AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  have hl16 (v : BitVec 128) : (leBytes128 v).length = 16 := leBytes128_length v
  have hl32 (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := by simp
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x02c8
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x037c
  apply bind_regs2; intro rb1 hrb1
  rcases haccM with ⟨hv0M, hv22M, hv23M, hv24M, hv25M, hv26M, hv27M, hv28M,
    hv29M, hv30M, hv31M, hv8M, hv9M, hv10M, hv11M, hv12M, hv13M, hv14M, hv15M, hv1M⟩
  have hacc1 : accRegsInv rb1 (nextAcc prod acc) := by
    subst hrb1
    dsimp +zetaDelta only [accRegsInv, nextAcc]
    rw [hv0M, hv22M, hv23M, hv24M, hv25M, hv26M, hv27M, hv28M, hv29M, hv30M, hv31M,
        hv8M, hv9M, hv10M, hv11M, hv12M, hv13M, hv14M, hv15M, hv1M]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let acc' := nextAcc prod acc
  refine Reaches.mono_pre (P' :=
    CodeAtomLoaded segP5 pl ∗ regsOwn rb1 ∗
      ptsTo sp .full (leBytes128 (acc' ⟨12, by decide⟩)) ∗
      pairSlots32 6 (sp + 0x10#64) (accSpillFn acc') ∗
      pairSlots 16 (sp + 0xb70#64)
        (fun c => (acc' ⟨(2 * c) % 32, by omega⟩, acc' ⟨(2 * c + 1) % 32, by omega⟩)) ∗
      pairSlots 16 (sp + 0x1570#64) (polyPairFn prod) ∗ R)
    (by
      dsimp +zetaDelta only [pairSlots, pairSlots32, polyPairFn, accSpillFn, acc', nextAcc]
      simp only [Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add,
        AtomSep.sepConj_emp,
        hv22M, hv23M, hv24M, hv25M, hv26M, hv27M, hv28M, hv29M, hv30M, hv31M,
        hv8M, hv9M, hv10M, hv11M, hv12M, hv13M, hv14M, hv15M, hv1M]
      sep_frame) ?_
  have hsp1 : rb1.sp = sp := by subst hrb1; rfl
  have hx8_1 : rb1.x8 = BitVec.ofNat 64 (j + 1) := by subst hrb1; exact hx8M
  have hx9_1 : rb1.x9 = zBase + 134#64 := by subst hrb1; exact hx9M
  have hx10_1 : rb1.x10 = rhsBase + 0x200#64 := by subst hrb1; change rbM.x10 + 0x200#64 = _; rw [hx10M]
  have hx11_1 : rb1.x11 = 62209#64 := by subst hrb1; exact hx11M
  have hx12_1 : rb1.x12 = 3329#64 := by subst hrb1; exact hx12M
  have hx19_1 : rb1.x19 = rbM.x19 := by subst hrb1; rfl
  have hx20_1 : rb1.x20 = lhsBase + 0x200#64 := by subst hrb1; change rbM.x20 + 0x200#64 = _; rw [hx20M]
  have hx21_1 : rb1.x21 = sp + 0x1570#64 := by subst hrb1; exact hx21M
  have hx24_1 : rb1.x24 = rbM.x24 ∧ rb1.x25 = rbM.x25 ∧ rb1.x26 = rbM.x26 ∧ rb1.x27 = rbM.x27 := by
    subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩
  have hpstate1 : rb1.pstate = AtomSep.subPState rbM.x8 3#64 := by
    subst hrb1; rfl
  sym_branch hbOut
  · have hj_lt : j + 1 < 3 := by
      by_contra hge
      have hj2 : j = 2 := by omega
      subst hj2
      simp [hpstate1, hx8M] at hbOut
    have hGoal := hcont rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx19_1 hx20_1 hx21_1 hx24_1 hacc1
    simp only [hj_lt, ↓reduceIte] at hGoal
    exact Reaches.mono_pre (by sep_perm) hGoal
  · have hnlt : ¬ (j + 1 < 3) := by
      intro hlt
      have hne_bv : BitVec.ofNat 64 (j + 1) ≠ 3#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hbOut (by simp [hpstate1, hx8M, hne_bv])
    have hGoal := hcont rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx19_1 hx20_1 hx21_1 hx24_1 hacc1
    simp only [hnlt, ↓reduceIte] at hGoal
    exact Reaches.mono_pre (by sep_perm) hGoal

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_p5_outer_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {lhs rhs : Poly16} {j : Nat}
    {rb : MachineRegs} {sp lhsBase rhsBase zBase : BitVec 64}
    {acc : Fin 32 → BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hj : j < 3) (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = BitVec.ofNat 64 j)
    (hx9 : rb.x9 = zBase + 134#64)
    (hx10 : rb.x10 = rhsBase)
    (hx11 : rb.x11 = 62209#64) (hx12 : rb.x12 = 3329#64)
    (hx20 : rb.x20 = lhsBase) (hx21 : rb.x21 = sp + 0x1570#64)
    (hacc : accRegsInv rb acc)
    (hcont : ∀ rb1 : MachineRegs,
      let prod := neonPolyNttMul16 lhs rhs
      let acc' := nextAcc prod acc
      rb1.sp = sp →
      rb1.x8 = BitVec.ofNat 64 (j + 1) →
      rb1.x9 = zBase + 134#64 →
      rb1.x10 = rhsBase + 0x200#64 →
      rb1.x11 = 62209#64 → rb1.x12 = 3329#64 →
      rb1.x19 = rb.x19 →
      rb1.x20 = lhsBase + 0x200#64 → rb1.x21 = sp + 0x1570#64 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      accRegsInv rb1 acc' →
      Reaches onExit
        (if j + 1 < 3 then pl.atomAddr segP5.id + 0#64 else pl.atomAddr segP5.id + 0x0380#64)
        (CodeAtomLoaded segP5 pl ∗ regsOwn rb1 ∗
          zetaSlots8 16 (zBase + 128#64) 0 ∗
          pairSlots32 16 lhsBase (polyPairFn lhs) ∗
          pairSlots32 16 rhsBase (polyPairFn rhs) ∗
          ptsTo sp .full (leBytes128 (acc' ⟨12, by decide⟩)) ∗
          pairSlots32 6 (sp + 0x10#64) (accSpillFn acc') ∗
          pairSlots 16 (sp + 0xb70#64)
            (fun c => (acc' ⟨(2 * c) % 32, by omega⟩, acc' ⟨(2 * c + 1) % 32, by omega⟩)) ∗
          pairSlots 16 (sp + 0x1570#64) (polyPairFn prod) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP5.id + 0#64)
      (CodeAtomLoaded segP5 pl ∗ regsOwn rb ∗
        zetaSlots8 16 (zBase + 128#64) 0 ∗
        pairSlots32 16 lhsBase (polyPairFn lhs) ∗
        pairSlots32 16 rhsBase (polyPairFn rhs) ∗
        ptsTo sp .full (leBytes128 (acc ⟨12, by decide⟩)) ∗
        pairSlots32 6 (sp + 0x10#64) (accSpillFn acc) ∗
        uninitSlots sp 0xb70 16 32 ∗
        uninitSlots sp 0x1570 16 32 ∗ R) post := by
  subst hsp
  let i12 : Fin 32 := ⟨12, by decide⟩
  change Reaches onExit (pl.atomAddr segP5.id + 0#64)
    (CodeAtomLoaded segP5 pl ∗ regsOwn rb ∗
      zetaSlots8 16 (zBase + 128#64) 0 ∗
      pairSlots32 16 lhsBase (polyPairFn lhs) ∗
      pairSlots32 16 rhsBase (polyPairFn rhs) ∗
      ptsTo rb.sp .full (leBytes128 (acc i12)) ∗
      pairSlots32 6 (rb.sp + 0x10#64) (accSpillFn acc) ∗
      uninitSlots rb.sp 0xb70 16 32 ∗
      uninitSlots rb.sp 0x1570 16 32 ∗ R) post
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  sym_encaps2_seg segP5 segP5_len segP5_norel segP5_al to 0x008c
  apply bind_regs2; intro rbz hrbz
  have hz_demote :
      zeroSlots16 rb.sp 0x1570 32 ⊢
        AtomSep.bupd (uninitSlots32 16 ((rb.sp + 0x1570#64) + BitVec.ofNat 64 (32 * 0))) := by
    rw [zeroSlots16_eq_ptsTo rb.sp 0x1570 32]
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
    rw [List.length_replicate, ptsToUninit_eq_uninitSlots32 16 (rb.sp + 0x1570#64) (by decide),
        Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Entails.rfl
  refine Reaches.mono_pre (P' :=
    zeroSlots16 rb.sp 0x1570 32 ∗
      (CodeAtomLoaded segP5 pl ∗ regsOwn rbz ∗
       zetaSlots8 16 (zBase + 128#64) 0 ∗
       pairSlots32 16 (lhsBase + BitVec.ofNat 64 (32 * 0)) (fun i => polyPairFn lhs (0 + i)) ∗
       pairSlots32 16 (rhsBase + BitVec.ofNat 64 (32 * 0)) (fun i => polyPairFn rhs (0 + i)) ∗
       ptsTo rb.sp .full (leBytes128 (acc i12)) ∗
       pairSlots32 6 (rb.sp + 0x10#64) (accSpillFn acc) ∗
       uninitSlots rb.sp 0xb70 16 32 ∗ R))
    (by
      simp only [hacc.1, zeroSlots16, uninitSlots, Nat.mul_zero, Nat.zero_add,
        BitVec.add_zero, Nat.reduceAdd, AtomSep.sepConj_emp]
      sep_frame) ?_
  refine AtomSep.Reaches.bupd_left
    (Entails.trans (sepConj_mono_left _ hz_demote) (AtomSep.bupd_frame_r _ _)) ?_
  have hx14_z : rbz.x14 = (zBase + 128#64) + 6#64 := by
    subst hrbz; change rb.x9 = (zBase + 128#64) + 6#64
    rw [hx9, BitVec.add_assoc]; rfl
  have hacc_z : accRegsInv rbz acc := by subst hrbz; exact hacc
  refine Reaches.mono_pre ?_
    (step_p5_inner_loop (rb := rbz) (lhs := lhs) (rhs := rhs)
      (lhsBase := lhsBase) (rhsBase := rhsBase) (prodBase := rb.sp + 0x1570#64) (zPtr := zBase + 128#64)
      (R := ptsTo rb.sp .full (leBytes128 (acc i12)) ∗
            pairSlots32 6 (rb.sp + 0x10#64) (accSpillFn acc) ∗
            uninitSlots rb.sp 0xb70 16 32 ∗ R)
      16 0 rfl (by decide)
      (by subst hrbz; exact hx11) (by subst hrbz; exact hx12)
      (by subst hrbz; rfl) hx14_z
      (by subst hrbz; exact hx20) (by subst hrbz; exact hx10) (by subst hrbz; exact hx21) hacc_z
      fun rbM hspM hx8M hx9M hx10M hx11M hx12M hx19M hx20M hx21M hx24M haccM => ?_)
  · sep_perm
  have hprod_16 :
      pairSlots32 16 ((rb.sp + 0x1570#64) + BitVec.ofNat 64 (32 * 0))
        (fun i => polyPairFn (neonPolyNttMul16 lhs rhs) (0 + i)) =
      pairSlots 16 (rb.sp + 0x1570#64) (polyPairFn (neonPolyNttMul16 lhs rhs)) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    exact pairSlots32_eq_pairSlots _ _ _
  have hlhs_16 : pairSlots32 16 (lhsBase + BitVec.ofNat 64 (32 * 0)) (fun i => polyPairFn lhs (0 + i)) =
      pairSlots32 16 lhsBase (polyPairFn lhs) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
  have hrhs_16 : pairSlots32 16 (rhsBase + BitVec.ofNat 64 (32 * 0)) (fun i => polyPairFn rhs (0 + i)) =
      pairSlots32 16 rhsBase (polyPairFn rhs) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
  sep_rw [hprod_16]
  sep_rw [hlhs_16]
  sep_rw [hrhs_16]
  have hx8M_val : rbM.x8 = BitVec.ofNat 64 (j + 1) := by
    rw [hx8M]; subst hrbz; change rb.x8 + 1#64 = BitVec.ofNat 64 (j + 1)
    rw [hx8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Reaches.mono_pre ?_
    (step_p5_accum (prod := neonPolyNttMul16 lhs rhs) (rbM := rbM)
      (R := zetaSlots8 16 (zBase + 128#64) 0 ∗
            pairSlots32 16 lhsBase (polyPairFn lhs) ∗
            pairSlots32 16 rhsBase (polyPairFn rhs) ∗ R)
      hj (hspM.trans (by subst hrbz; rfl)) hsp_al hx8M_val
      (hx9M.trans (by subst hrbz; exact hx9)) hx10M hx11M hx12M hx20M hx21M haccM
      fun rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx19_1 hx20_1 hx21_1 hx24_1 hacc1 => ?_)
  · sep_perm
  refine Reaches.mono_pre (by sep_perm)
    (hcont rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1
      (hx19_1.trans (hx19M.trans (by subst hrbz; rfl))) hx20_1 hx21_1
      ⟨hx24_1.1.trans (hx24M.1.trans (by subst hrbz; rfl)),
       hx24_1.2.1.trans (hx24M.2.1.trans (by subst hrbz; rfl)),
       hx24_1.2.2.1.trans (hx24M.2.2.1.trans (by subst hrbz; rfl)),
       hx24_1.2.2.2.trans (hx24M.2.2.2.trans (by subst hrbz; rfl))⟩
      hacc1)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop
