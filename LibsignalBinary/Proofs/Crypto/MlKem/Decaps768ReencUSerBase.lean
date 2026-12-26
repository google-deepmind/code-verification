/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `ReencU` `16`-Iteration `compress_10 + serialize_10` Loop (`[0xb6c0 .. 0xb7c0]`) (`Decaps768ReencUSerBase`)

Proves `step_reencU_ser10_poly` (`+0xb6c0 -> +0xb7c0`) and `ser10PolyLocal_eq_compressAndEncode`
for `mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails SepProp MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 Poly compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (neonSerialize10Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (vecs128BytesFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase (
  let_regs add_off_bv64 ser10ChunkAt ser10PolyBytes ser10ChunkAt_length ser10PolyBytes_length
  ser10_compress_eq ser10_mix_eq ptsTo_ser10_merge20 ser10PolyBytes_eq_compressAndEncode
  pairSlots32 outSlots20 uninitSlots20 vecs128_eq_pairSlots32 outSlots20_eq_ptsTo
  ptsToUninit_to_uninitSlots20
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len Decaps768LoadedCtx poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (with_decaps_subAtom)

private def segB6c0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb6c0 0x100

private abbrev segB6c0 : CodeAtom := subAtom 650 segB6c0Bytes

set_option maxRecDepth 200000 in
private theorem segB6c0_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded segB6c0 (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb6c0)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x100) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide)

def ser10ChunkLocal (u : Poly16) (c : Nat) : List (BitVec 8) := ser10ChunkAt u c

def ser10PolyLocal (u : Poly16) : List (BitVec 8) := ser10PolyBytes u

theorem ser10ChunkLocal_length (u : Poly16) (c : Nat) :
    (ser10ChunkLocal u c).length = 20 := ser10ChunkAt_length u c

theorem ser10PolyLocal_length (u : Poly16) : (ser10PolyLocal u).length = 320 :=
  ser10PolyBytes_length u

theorem ser10PolyLocal_eq_compressAndEncode {Bu : Int} {u : Poly16} {f : Poly}
    (hBu : Bu < 3329) (hbnd : PolyBounded16 Bu u) (hrep : PolyRepresents u f) :
    ser10PolyLocal u = compressAndEncode 10 f :=
  ser10PolyBytes_eq_compressAndEncode hBu hbnd hrep

private theorem poly16ToBytes_eq_vecs128 (u : Poly16) :
    poly16ToBytes u = vecs128BytesFrom (PolyVec128 u) 0 32 := by
  dsimp only [poly16ToBytes, Decaps768Defs.vec32ToBytes, List.finRange, List.ofFn, Fin.foldr,
    Fin.foldr.loop, List.map, List.flatten, vecs128BytesFrom]
  simp only [List.append_nil]
  rfl

private theorem polyBytes_eq_pairSlots32 (u : Poly16) (inPtr : BitVec 64) :
    ptsTo inPtr .full (poly16ToBytes u) = pairSlots32 u inPtr 0 16 := by
  rw [poly16ToBytes_eq_vecs128]; exact vecs128_eq_pairSlots32 u inPtr

set_option maxHeartbeats 400000 in
private theorem step_ser10_iter {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {u : Poly16} {c : Nat} {rb : MachineRegs} {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hc : c < 16)
    (hx8 : rb.x8 = BitVec.ofNat 64 (20 * c) - 320#64)
    (hx9 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) (hx24 : rb.x24 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hnext : c + 1 < 16 → ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x8 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64 →
      rb1.x9 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      rb1.simd.v5 = dup8x16 3329#16 ∧ rb1.simd.v6 = dup4x32 0x03fffc00#32 ∧
        rb1.simd.v7 = dup4x32 1664#32 ∧ rb1.simd.v16 = dup4x32 10321340#32 →
      Reaches onExit (plSub.atomAddr segB6c0.id + 0#64)
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb1 ∗
          ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
             leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗ R) post)
    (hdone : c = 15 → ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      Reaches onExit (plSub.atomAddr segB6c0.id + 0x100#64)
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb1 ∗
          ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
             leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗ R) post) :
    Reaches onExit (plSub.atomAddr segB6c0.id + 0#64)
      (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
        ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
           leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) 20 ∗ R) post := by
  generalize hv0_eq : PolyVec128 u ⟨2 * (c % 16), by omega⟩ = v0
  generalize hv1_eq : PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩ = v1
  generalize hslIn : inPtr + BitVec.ofNat 64 (32 * c) = slotIn at hx9 ⊢
  generalize hslOut : outBase + BitVec.ofNat 64 (20 * c) = slotBase
  have hslot : Add.add outBase (BitVec.ofNat 64 (20 * c) - 320#64) = slotBase - 320#64 := by
    subst hslOut
    change outBase + (BitVec.ofNat 64 (20 * c) - 320#64) = (outBase + BitVec.ofNat 64 (20 * c)) - 320#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsplit : CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
      ptsTo slotIn .full (leBytes128 v0 ++ leBytes128 v1) ∗ ptsToUninit slotBase 20 ∗ R ⊢
      CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
        ptsTo slotIn .full (leBytes128 v0 ++ leBytes128 v1) ∗
        ptsToUninit slotBase 4 ∗ ptsToUninit (slotBase + 4#64) 1 ∗
        ptsToUninit (slotBase + 5#64) 4 ∗ ptsToUninit (slotBase + 9#64) 1 ∗
        ptsToUninit (slotBase + 10#64) 4 ∗ ptsToUninit (slotBase + 14#64) 1 ∗
        ptsToUninit (slotBase + 15#64) 4 ∗ ptsToUninit (slotBase + 19#64) 1 ∗ R := by sep_frame
  refine Reaches.mono_pre hsplit ?_
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, _, _, _, _, _, _, _, _, _, x19, x20, x21, x22,
    x23, x24, x25, x26, _, _, x29, _, sp, _, _,
    ⟨_, _, _, _, _, sv5, sv6, sv7, _, _, _, _, _, _, _, _, sv16, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hx8 hx9 hx24 hv5 hv6 hv7 hv16; subst hx8 hx9 hx24 hv5 hv6 hv7 hv16
  ntt768_chunk_steps (latch := false) to 0x08; rw [hslot]
  ntt768_chunk_steps (latch := false) to 0x8c; rw [ser10_compress_eq v0, ser10_compress_eq v1]
  ntt768_chunk_steps (latch := false) to 0xbc; rw [ser10_mix_eq v0, ser10_mix_eq v1]
  ntt768_chunk_steps (latch := false) to 0xfc
  have hm := ptsTo_ser10_merge20 slotBase (neonCompress8h 10 v0) (neonCompress8h 10 v1)
  dsimp only at hm
  rw [show neonSerialize10Bytes (neonCompress8h 10 v0) (neonCompress8h 10 v1) =
    ser10ChunkLocal u c by rw [← hv0_eq, ← hv1_eq]; rfl] at hm
  sym_branch hbr
  · apply let_regs; intro rb1
    have hc15 : c < 15 := by
      by_contra hge
      have hc_eq : c = 15 := by omega
      subst hc_eq; nomatch hbr
    have hx8' : rb1.x8 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64 := by
      change (BitVec.ofNat 64 (20 * c) - 320#64) + 20#64 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
          c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hx9' : rb1.x9 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 := by
      change Add.add (slotIn + 16#64) 32#64 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64
      subst hslIn; change ((inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) + 32#64 = _
      rw [BitVec.add_assoc (inPtr + BitVec.ofNat 64 (32 * c)),
        show (16#64 : BitVec 64) + 32#64 = 32#64 + 16#64 from rfl,
        ← BitVec.add_assoc (inPtr + BitVec.ofNat 64 (32 * c)),
        add_off_bv64 inPtr (32 * c) 32 (32 * (c + 1)) (by omega)]
    refine Reaches.mono_pre ?_
      (hnext (by omega) rb1 rfl hx8' hx9'
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)
    subst hslIn hslOut hv0_eq hv1_eq; rw [← hm]; sep_frame
  · apply let_regs; intro rb1
    have hc_eq : c = 15 := by
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
          c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | nomatch hbr
    refine Reaches.mono_pre ?_ (hdone hc_eq rb1 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    subst hc_eq hslIn hslOut hv0_eq hv1_eq; rw [← hm]; sep_frame

private theorem step_ser10_loop {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {u : Poly16} {rb : MachineRegs} {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (rem c : Nat) (hsum : c + rem = 16) (hrem : 0 < rem)
    (hx8 : rb.x8 = BitVec.ofNat 64 (20 * c) - 320#64)
    (hx9 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) (hx24 : rb.x24 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      Reaches onExit (plSub.atomAddr segB6c0.id + 0x100#64)
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb1 ∗
          pairSlots32 u inPtr c rem ∗ outSlots20 u outBase c rem ∗ R) post) :
    Reaches onExit (plSub.atomAddr segB6c0.id + 0#64)
      (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
        pairSlots32 u inPtr c rem ∗ uninitSlots20 outBase c rem ∗ R) post := by
  induction rem generalizing c rb R with
  | zero => omega
  | succ m ih =>
    dsimp only [pairSlots32, uninitSlots20]; apply Reaches.mono_pre; swap
    refine step_ser10_iter (u := u)
      (R := pairSlots32 u inPtr (c + 1) m ∗ uninitSlots20 outBase (c + 1) m ∗ R)
      (by omega) hx8 hx9 hx24 hv5 hv6 hv7 hv16 ?_ ?_
    rotate_right 1; · sep_frame
    · intro hm_pos rb1 hsp1 hx8' hx9' hgpr1 hv1; apply Reaches.mono_pre; swap
      refine ih (R := ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
           leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗ R)
        (c + 1) (by omega) (by omega) hx8' hx9' hgpr1.2.2.2.2.2.1 hv1.1 hv1.2.1 hv1.2.2.1 hv1.2.2.2 ?_
      swap; · sep_frame
      intro rb2 hsp2 hgpr2
      refine Reaches.mono_pre ?_
        (hcont rb2 (hsp2.trans hsp1)
          ⟨hgpr2.1.trans hgpr1.1, hgpr2.2.1.trans hgpr1.2.1, hgpr2.2.2.1.trans hgpr1.2.2.1,
           hgpr2.2.2.2.1.trans hgpr1.2.2.2.1, hgpr2.2.2.2.2.1.trans hgpr1.2.2.2.2.1,
           hgpr2.2.2.2.2.2.1, hgpr2.2.2.2.2.2.2.1.trans hgpr1.2.2.2.2.2.2.1,
           hgpr2.2.2.2.2.2.2.2.1.trans hgpr1.2.2.2.2.2.2.2.1,
           hgpr2.2.2.2.2.2.2.2.2.trans hgpr1.2.2.2.2.2.2.2.2⟩)
      dsimp only [pairSlots32, outSlots20]; sep_frame
    · intro hc15 rb1 hsp1 hgpr1
      have hm0 : m = 0 := by omega
      subst hm0; refine Reaches.mono_pre ?_ (hcont rb1 hsp1 hgpr1)
      dsimp only [pairSlots32, outSlots20]; sep_frame

set_option maxRecDepth 4096 in
theorem step_reencU_ser10_poly {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {u : Poly16} (rb : MachineRegs) {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = (-320#64 : BitVec 64))
    (hx9 : rb.x9 = inPtr + 16#64) (hx24 : rb.x24 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb7c0#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo inPtr .full (poly16ToBytes u) ∗
          ptsTo outBase .full (ser10PolyLocal u) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb6c0#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo inPtr .full (poly16ToBytes u) ∗
        ptsToUninit outBase 320 ∗ R) post := by
  refine with_decaps_subAtom (len := 0x100) (endOff := 0xb7c0) segB6c0_sub rfl fun plSub exitSub => ?_
  have hx8_0 : rb.x8 = BitVec.ofNat 64 (20 * 0) - 320#64 := hx8
  have hx9_0 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * 0)) + 16#64 := by
    simpa [BitVec.add_zero] using hx9
  have hpre :
      CodeAtomLoaded segB6c0 plSub ∗ Decaps768SubReloc.keepLoadedCtx pl ∗
        regsOwn rb ∗ ptsTo inPtr .full (poly16ToBytes u) ∗ ptsToUninit outBase 320 ∗ R ⊢
      CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗ pairSlots32 u inPtr 0 16 ∗
        uninitSlots20 outBase 0 16 ∗ (Decaps768SubReloc.keepLoadedCtx pl ∗ R) := by
    rw [polyBytes_eq_pairSlots32 u inPtr]
    refine Entails.trans (Q := ptsToUninit outBase 320 ∗
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗ pairSlots32 u inPtr 0 16 ∗
          (Decaps768SubReloc.keepLoadedCtx pl ∗ R))) (by sep_perm) ?_
    refine Entails.trans (AtomSep.sepConj_mono_left _ (ptsToUninit_to_uninitSlots20 outBase)) ?_
    sep_perm
  refine Reaches.mono_pre hpre
    (step_ser10_loop (plSub := plSub) (u := u) 16 0 rfl (by decide)
      hx8_0 hx9_0 hx24 hv5 hv6 hv7 hv16 fun rb1 hsp1 hgpr1 => ?_)
  rw [← polyBytes_eq_pairSlots32 u inPtr, outSlots20_eq_ptsTo u outBase]
  refine exitSub _
    (regsOwn rb1 ∗ ptsTo inPtr .full (poly16ToBytes u) ∗ ptsTo outBase .full (ser10PolyLocal u) ∗ R)
    (by sep_perm) ?_
  exact hcont rb1 hsp1 hgpr1

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase
