/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Deser
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Phase `P4` (`+0x0710 .. +0x0bdc`) of `mlkem768::incremental::encapsulate2` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P4`)

Verifies 1-bit `msgPoly` decompression from `es[2048..2080)` into `[sp + 0x0970 .. 0x0b70)` and
zero-initialization of the `P5` accumulator slots (`[sp + 0x00 .. 0x0d0)`, `[sp + 0x0b70 .. 0x0d70)`,
and `v0, v1, v8..v15, v22..v31`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P4

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_length word128OfBytesLE_leBytes128)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  emp ptsTo ptsTo_append ptsToUninit ptsToUninit_add regsOwn StackBelow sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw decodeAndDecompress)
open LibsignalBinary.Generated.Crypto (
  cst16_off3b70Atom
  cst16_off3b80Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdSshl8h simdCmeqZero8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b80Vec pairSlots pairSlots_congr pairSlots_eq_ptsTo poly16ToBytes
  decompress1ByteVec decompress1ByteVec_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2 drop_pers calleeSaveFrame with_roData_ptsTo with_subAtom
  uninitSlots ptsToUninit_eq_uninitSlots zeroSlots16 zeroSlots16_eq_ptsTo
  uninitSlots32 pairSlots32 ptsToUninit_eq_uninitSlots32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Deser (step_encaps2_p0_p3)

/-! ## 1. Sub-Atom Slices (`P4a`, `P4b`) & `vecSlots16` Combinator -/

@[expose] def segP4a : AtomSep.ObjLink.CodeAtom := subAtom 7 (slice_sub_atom% encaps2Atom 0x0720 0x02e0)
@[expose] def segP4b : AtomSep.ObjLink.CodeAtom := subAtom 8 (slice_sub_atom% encaps2Atom 0x0a08 0x01d4)

set_option maxRecDepth 4096 in
private theorem segP4a_len : segP4a.bytes.length = 0x02e0 := rfl
private theorem segP4a_norel : segP4a.relocs = [] := rfl
private theorem segP4a_al : Nat.max segP4a.align 4 % 4 = 0 := rfl

set_option maxRecDepth 4096 in
private theorem segP4b_len : segP4b.bytes.length = 0x01d4 := rfl
private theorem segP4b_norel : segP4b.relocs = [] := rfl
private theorem segP4b_al : Nat.max segP4b.align 4 % 4 = 0 := rfl

set_option maxRecDepth 65536 in
private theorem subslice_p4a (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP4a (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0720#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0720) (len := 0x02e0) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
private theorem subslice_p4b (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP4b (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0a08#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0a08) (len := 0x01d4) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

@[expose] def vecSlots16 (base : BitVec 64) (startOff startIdx : Nat) (f : Nat → BitVec 128) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (f startIdx)) ∗
      vecSlots16 base (startOff + 16) (startIdx + 1) f n

theorem vecSlots16_append (base : BitVec 64) (startOff startIdx m n : Nat) (f : Nat → BitVec 128) :
    (vecSlots16 base startOff startIdx f m ∗
     vecSlots16 base (startOff + 16 * m) (startIdx + m) f n) =
    vecSlots16 base startOff startIdx f (m + n) := by
  induction m generalizing startOff startIdx with
  | zero => simp [vecSlots16]
  | succ k ih =>
    dsimp only [vecSlots16]
    rw [AtomSep.sepConj_assoc,
        show startOff + 16 * (k + 1) = (startOff + 16) + 16 * k by omega,
        show startIdx + (k + 1) = (startIdx + 1) + k by omega,
        ih (startOff + 16) (startIdx + 1),
        show k + 1 + n = (k + n) + 1 by omega]
    rfl

theorem vecSlots16_eq_pairSlots (base : BitVec 64) (startOff startIdx n : Nat)
    (f : Nat → BitVec 128) (_hva : base.toNat + startOff + 32 * n ≤ 2 ^ 64) :
    vecSlots16 base startOff startIdx f (2 * n) =
      pairSlots n (base + BitVec.ofNat 64 startOff)
        (fun c => (f (startIdx + 2 * c), f (startIdx + 2 * c + 1))) := by
  induction n generalizing startOff startIdx with
  | zero => rfl
  | succ k ih =>
    have hmul : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    rw [hmul]
    dsimp only [vecSlots16, pairSlots]
    have h16 : (base + BitVec.ofNat 64 startOff) + 16#64 = base + BitVec.ofNat 64 (startOff + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h32 : (base + BitVec.ofNat 64 startOff) + 32#64 = base + BitVec.ofNat 64 (startOff + 16 + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show startOff + 32 = startOff + 16 + 16 by omega]
    rw [ih (startOff + 16 + 16) (startIdx + 1 + 1) (by omega), ← h32, ← h16]
    simp only [Nat.mul_zero, Nat.add_zero]
    have hfn : (fun c => (f (startIdx + 1 + 1 + 2 * c), f (startIdx + 1 + 1 + 2 * c + 1))) =
        (fun i => (f (startIdx + 2 * (i + 1)), f (startIdx + 2 * (i + 1) + 1))) := by
      funext i; congr 1 <;> congr 1 <;> omega
    rw [hfn]

private theorem readSlice1_getD0 (msg : List (BitVec 8)) (k : Nat) :
    (AtomSep.Pure.readSlice msg k 1).getD 0 0#8 = msg.getD k 0#8 := by
  simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD]

private theorem zext64_trunc32_zext64 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, hi]

private theorem zext64_trunc32_trunc16 (b : BitVec 8) :
    (((b.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = (b.zeroExtend 64).truncate 16 := by
  rw [zext64_trunc32_zext64]

private theorem word128_readSlice_leBytes128 (v : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 v) 0 16) 0 = v := by
  have h : AtomSep.Pure.readSlice (leBytes128 v) 0 16 = leBytes128 v := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (by simp)
  rw [h]; exact word128OfBytesLE_leBytes128 v

private theorem with_codeAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : Reaches onExit pc (CodeAtomLoaded encaps2Atom pl ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hhas_ctx (sepConj_mono_left P hcode)) hk

private theorem eq_set_sp (rb : MachineRegs) {s : BitVec 64} (h : rb.sp = s) :
    rb = { rb with sp := s } := by
  cases rb; subst h; rfl

/-! ## 2. `P4a` (`+0x0720..+0x0a00`) & `P4b` (`+0x0a08..+0x0bdc`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p4a {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {msg : List (BitVec 8)}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hmsgLen : msg.length = 32)
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx9 : rb.x9 = ((msg.getD 0 0#8).zeroExtend 64))
    (hx10 : rb.x10 = ((msg.getD 1 0#8).zeroExtend 64))
    (hv2 : rb.simd.v2 = cst3b80Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x8 = 0#64 →
      rb1.x11 = 62209#64 → rb1.x12 = 3329#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = dup8x16 1#16 →
      rb1.simd.v1 = dup8x16 1665#16 →
      rb1.simd.v2 = cst3b80Vec →
      rb1.simd.v3 = simdSshl8h (dup8x16 (((msg.getD 23 0#8).zeroExtend 64).truncate 16)) cst3b80Vec &&& dup8x16 1#16 →
      rb1.simd.v4 = simdSshl8h (dup8x16 (((msg.getD 24 0#8).zeroExtend 64).truncate 16)) cst3b80Vec →
      rb1.simd.v5 = dup8x16 (((msg.getD 25 0#8).zeroExtend 64).truncate 16) →
      rb1.simd.v6 = simdSshl8h (dup8x16 (((msg.getD 22 0#8).zeroExtend 64).truncate 16)) cst3b80Vec &&& dup8x16 1#16 →
      rb1.simd.v7 = simdSshl8h (dup8x16 (((msg.getD 26 0#8).zeroExtend 64).truncate 16)) cst3b80Vec →
      rb1.simd.v16 = dup8x16 (((msg.getD 27 0#8).zeroExtend 64).truncate 16) →
      rb1.simd.v17 = dup8x16 (((msg.getD 28 0#8).zeroExtend 64).truncate 16) →
      rb1.simd.v18 = dup8x16 (((msg.getD 29 0#8).zeroExtend 64).truncate 16) →
      rb1.simd.v19 = dup8x16 (((msg.getD 30 0#8).zeroExtend 64).truncate 16) →
      rb1.simd.v20 = dup8x16 (((msg.getD 31 0#8).zeroExtend 64).truncate 16) →
      Reaches onExit (pl.atomAddr segP4a.id + 0x02e0#64)
        (CodeAtomLoaded segP4a pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x8d0#64) .full msg ∗
          vecSlots16 sp 0x970 0 (fun k => decompress1ByteVec (msg.getD k 0#8)) 22 ∗ R) post) :
    Reaches onExit (pl.atomAddr segP4a.id + 0#64)
      (CodeAtomLoaded segP4a pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x8d0#64) .full msg ∗
        uninitSlots sp 0x970 16 22 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  sym_encaps2_seg segP4a segP4a_len segP4a_norel segP4a_al to 0x02e0
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact hv2)
      (by subst hrb1; simp only [hv2, readSlice1_getD0])
      (by subst hrb1; simp only [hv2, readSlice1_getD0])
      (by subst hrb1; simp only [readSlice1_getD0])
      (by subst hrb1; simp only [hv2, readSlice1_getD0])
      (by subst hrb1; simp only [hv2, readSlice1_getD0])
      (by subst hrb1; simp only [readSlice1_getD0])
      (by subst hrb1; simp only [readSlice1_getD0])
      (by subst hrb1; simp only [readSlice1_getD0])
      (by subst hrb1; simp only [readSlice1_getD0])
      (by subst hrb1; simp only [readSlice1_getD0]))
  simp +zetaDelta only [hx9, hx10, hv2,
    readSlice1_getD0,
    vecSlots16, decompress1ByteVec, Nat.reduceAdd, AtomSep.sepConj_emp]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p4b {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {msg : List (BitVec 8)}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hv0 : rb.simd.v0 = dup8x16 1#16)
    (hv1 : rb.simd.v1 = dup8x16 1665#16)
    (hv2 : rb.simd.v2 = cst3b80Vec)
    (hv3 : rb.simd.v3 = simdSshl8h (dup8x16 (((msg.getD 23 0#8).zeroExtend 64).truncate 16)) cst3b80Vec &&& dup8x16 1#16)
    (hv4 : rb.simd.v4 = simdSshl8h (dup8x16 (((msg.getD 24 0#8).zeroExtend 64).truncate 16)) cst3b80Vec)
    (hv5 : rb.simd.v5 = dup8x16 (((msg.getD 25 0#8).zeroExtend 64).truncate 16))
    (hv6 : rb.simd.v6 = simdSshl8h (dup8x16 (((msg.getD 22 0#8).zeroExtend 64).truncate 16)) cst3b80Vec &&& dup8x16 1#16)
    (hv7 : rb.simd.v7 = simdSshl8h (dup8x16 (((msg.getD 26 0#8).zeroExtend 64).truncate 16)) cst3b80Vec)
    (hv16 : rb.simd.v16 = dup8x16 (((msg.getD 27 0#8).zeroExtend 64).truncate 16))
    (hv17 : rb.simd.v17 = dup8x16 (((msg.getD 28 0#8).zeroExtend 64).truncate 16))
    (hv18 : rb.simd.v18 = dup8x16 (((msg.getD 29 0#8).zeroExtend 64).truncate 16))
    (hv19 : rb.simd.v19 = dup8x16 (((msg.getD 30 0#8).zeroExtend 64).truncate 16))
    (hv20 : rb.simd.v20 = dup8x16 (((msg.getD 31 0#8).zeroExtend 64).truncate 16))
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x8 = rb.x8 → rb1.x9 = rb.x9 → rb1.x10 = sp + 0xd0#64 →
      rb1.x11 = rb.x11 → rb1.x12 = rb.x12 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = 0#128 → rb1.simd.v1 = 0#128 →
      rb1.simd.v8 = 0#128 ∧ rb1.simd.v9 = 0#128 ∧ rb1.simd.v10 = 0#128 ∧ rb1.simd.v11 = 0#128 ∧
      rb1.simd.v12 = 0#128 ∧ rb1.simd.v13 = 0#128 ∧ rb1.simd.v14 = 0#128 ∧ rb1.simd.v15 = 0#128 →
      rb1.simd.v22 = 0#128 ∧ rb1.simd.v23 = 0#128 ∧ rb1.simd.v24 = 0#128 ∧ rb1.simd.v25 = 0#128 ∧
      rb1.simd.v26 = 0#128 ∧ rb1.simd.v27 = 0#128 ∧ rb1.simd.v28 = 0#128 ∧ rb1.simd.v29 = 0#128 ∧
      rb1.simd.v30 = 0#128 ∧ rb1.simd.v31 = 0#128 →
      Reaches onExit (pl.atomAddr segP4b.id + 0x01d4#64)
        (CodeAtomLoaded segP4b pl ∗ regsOwn rb1 ∗
          ptsTo sp .full (leBytes128 0#128) ∗
          pairSlots32 6 (sp + 0x10#64) (fun _ => (0#128, 0#128)) ∗
          vecSlots16 sp 0xad0 22 (fun k => decompress1ByteVec (msg.getD k 0#8)) 10 ∗
          zeroSlots16 sp 0xb70 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segP4b.id + 0#64)
      (CodeAtomLoaded segP4b pl ∗ regsOwn rb ∗
        ptsToUninit sp 16 ∗
        uninitSlots32 6 (sp + 0x10#64) ∗
        uninitSlots sp 0xad0 16 10 ∗
        uninitSlots sp 0xb70 16 32 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, uninitSlots32, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  sym_encaps2_seg segP4b segP4b_len segP4b_norel segP4b_al to 0x01d4
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  simp +zetaDelta only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv16, hv17, hv18, hv19, hv20,
    pairSlots32, vecSlots16, zeroSlots16, decompress1ByteVec,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, AtomSep.sepConj_emp]
  sep_frame

/-! ## 3. Combined Prologue + `P0..P4` (`+0x0000 .. +0x0bdc`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_710_720 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {msg : List (BitVec 8)}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hmsgLen : msg.length = 32) (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (_hal_3b80 : (pl.atomAddr cst16_off3b80Atom.id).toNat % Nat.max cst16_off3b80Atom.align 1 = 0)
    (_hbnd_3b80 : (pl.atomAddr cst16_off3b80Atom.id).toNat + cst16_off3b80Atom.size ≤ 2 ^ 48)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x9 = (msg.getD 0 0#8).zeroExtend 64 →
      rb1.x10 = (msg.getD 1 0#8).zeroExtend 64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v2 = cst3b80Vec →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0720#64)
        (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x8d0#64) .full msg ∗
          ptsTo (pl.atomAddr cst16_off3b80Atom.id) .discarded cst16_off3b80Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0710#64)
      (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x8d0#64) .full msg ∗
        ptsTo (pl.atomAddr cst16_off3b80Atom.id) .discarded cst16_off3b80Atom.bytes ∗ R) post := by
  have hsp_al' : rb.sp.toNat % 16 = 0 := by rw [hsp]; exact hsp_al
  have hcst80_len : cst16_off3b80Atom.bytes.length = 16 := rfl
  have h3b80_bytes : word128OfBytesLE cst16_off3b80Atom.bytes 0 = cst3b80Vec := by decide
  rw [eq_set_sp rb hsp]
  sym_steps 4
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (hcont rb1 (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_getD0 msg 0])
      (by subst hrb1; simp only [readSlice1_getD0 msg 1])
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; exact h3b80_bytes))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_a00_a08 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hbnd_z : (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id).toNat +
      lanon_20fd3809e27370e8d94213001821c248_0Atom.size ≤ 2 ^ 48)
    (hcont : ∀ rb1 : MachineRegs,
      rb1 = { rb with x9 := pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id + 134#64 } →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0a08#64)
        (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0a00#64)
      (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗ R) post := by
  sym_step
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (hcont rb1 (by
      subst hrb1
      cases rb with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd
      dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
      simp only [BitVec.add_zero]
      rfl))

private theorem msgPoly_slots_fold (sp : BitVec 64) (msg : List (BitVec 8))
    (hmsgLen : msg.length = 32) (hva : sp.toNat + 6128 ≤ 2 ^ 64)
    (hsp970 : (sp + 0x970#64).toNat = sp.toNat + 0x970) :
    (vecSlots16 sp 0x970 0 (fun k => decompress1ByteVec (msg.getD k 0#8)) 22 ∗
     vecSlots16 sp 0xad0 22 (fun k => decompress1ByteVec (msg.getD k 0#8)) 10) =
    ptsTo (sp + 0x970#64) .full
      (poly16ToBytes ((decodeAndDecompress 1 msg).map (BitVec.ofNat 16 ·))) := by
  rw [show (0xad0 : Nat) = 0x970 + 16 * 22 from rfl,
      show (22 : Nat) = 0 + 22 from rfl,
      vecSlots16_append sp 0x970 0 22 10,
      show (22 + 10 : Nat) = 2 * 16 from rfl,
      vecSlots16_eq_pairSlots sp 0x970 0 16 _ (by omega)]
  have hcongr : pairSlots 16 (sp + 0x970#64)
      (fun c => (decompress1ByteVec (msg.getD (0 + 2 * c) 0#8),
                 decompress1ByteVec (msg.getD (0 + 2 * c + 1) 0#8))) =
    pairSlots 16 (sp + 0x970#64)
      (fun c => (PolyVec128 ((decodeAndDecompress 1 msg).map (BitVec.ofNat 16 ·)) ⟨(2 * c) % 32, by omega⟩,
                 PolyVec128 ((decodeAndDecompress 1 msg).map (BitVec.ofNat 16 ·)) ⟨(2 * c + 1) % 32, by omega⟩)) := by
    apply pairSlots_congr 16 (sp + 0x970#64)
    intro c hc
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 2 * c < 32 by omega),
      Nat.mod_eq_of_lt (show 2 * c + 1 < 32 by omega)]
    exact Prod.ext
      (decompress1ByteVec_eq_polyVec128 msg ⟨2 * c, by omega⟩ hmsgLen)
      (decompress1ByteVec_eq_polyVec128 msg ⟨2 * c + 1, by omega⟩ hmsgLen)
  rw [hcongr, pairSlots_eq_ptsTo 16 (sp + 0x970#64) _ (by rw [hsp970]; omega)]
  rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_encaps2_p0_p4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hro_3b80 : ctx ⊢ RODataAtomLoaded cst16_off3b80Atom pl)
    (hro_zetas : ctx ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none)
    (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080) (hekLen : ek.length = 1152)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64
      let sp := (spCS - 4096#64) - 0x770#64
      let tHat0 : Poly16 := (byteDecodeRaw 12 ((ek.drop 0).take 384)).map (BitVec.ofNat 16 ·)
      let tHat1 : Poly16 := (byteDecodeRaw 12 ((ek.drop 384).take 384)).map (BitVec.ofNat 16 ·)
      let tHat2 : Poly16 := (byteDecodeRaw 12 ((ek.drop 768).take 384)).map (BitVec.ofNat 16 ·)
      let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
      sp.toNat + 6128 ≤ 2 ^ 64 →
      sp.toNat % 16 = 0 →
      rb.sp = sp → rb.x8 = 0#64 →
      rb.x9 = pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id + 134#64 →
      rb.x10 = sp + 0xd0#64 →
      rb.x11 = 62209#64 → rb.x12 = 3329#64 →
      rb.x19 = sretPtr → rb.x20 = sp + 0xf70#64 → rb.x21 = sp + 0x1570#64 →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      rb.simd.v0 = 0#128 → rb.simd.v1 = 0#128 →
      rb.simd.v8 = 0#128 ∧ rb.simd.v9 = 0#128 ∧ rb.simd.v10 = 0#128 ∧ rb.simd.v11 = 0#128 ∧
      rb.simd.v12 = 0#128 ∧ rb.simd.v13 = 0#128 ∧ rb.simd.v14 = 0#128 ∧ rb.simd.v15 = 0#128 →
      rb.simd.v22 = 0#128 ∧ rb.simd.v23 = 0#128 ∧ rb.simd.v24 = 0#128 ∧ rb.simd.v25 = 0#128 ∧
      rb.simd.v26 = 0#128 ∧ rb.simd.v27 = 0#128 ∧ rb.simd.v28 = 0#128 ∧ rb.simd.v29 = 0#128 ∧
      rb.simd.v30 = 0#128 ∧ rb.simd.v31 = 0#128 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0bdc#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗
          calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
          ptsTo sp .full (leBytes128 0#128) ∗
          pairSlots32 6 (sp + 0x10#64) (fun _ => (0#128, 0#128)) ∗
          ptsTo (sp + 0xd0#64) .full es ∗
          ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsTo (sp + 0x970#64) .full (poly16ToBytes msgPoly) ∗
          ptsTo (sp + 0xb70#64) .full (List.replicate 512 0#8) ∗
          ptsToUninit (sp + 0xd70#64) 512 ∗
          ptsTo (sp + 0xf70#64) .full (poly16ToBytes tHat0) ∗
          ptsTo (sp + 0x1170#64) .full (poly16ToBytes tHat1) ∗
          ptsTo (sp + 0x1370#64) .full (poly16ToBytes tHat2) ∗
          ptsToUninit (sp + 0x1570#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine step_encaps2_p0_p3 hcode hmc_code hro_3b70 hsym_mc hven0 hven1 hven2
    hsp0_al hcap hesLen hekLen hx8 hx0 hx1
    fun rbP3 hsp_va hsp_al hspP3 hx19P3 hx20P3 hx21P3 hx24P3 => ?_
  set spCS := rb0.sp - 128#64
  set sp := (spCS - 4096#64) - 0x770#64
  have hsp_va' : sp.toNat + 6128 ≤ 2 ^ 64 := hsp_va
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  let msg := (es.drop 2048).take 32
  have hmsgLen : msg.length = 32 := by simp [msg, hesLen]
  have hes_split :
      ptsTo (sp + 0xd0#64) .full es =
        (ptsTo (sp + 0xd0#64) .full (es.take 2048) ∗ ptsTo (sp + 0x8d0#64) .full msg) := by
    have heq : es = es.take 2048 ++ msg := by
      dsimp only [msg]
      rw [show (es.drop 2048).take 32 = es.drop 2048 by apply List.take_of_length_le; simp [hesLen],
          List.take_append_drop]
    have hl2048 : (es.take 2048).length = 2048 := by simp [hesLen]
    conv_lhs => rw [heq]
    rw [ptsTo_append (by rw [hl2048, hmsgLen]; decide), hl2048,
        show (sp + 0xd0#64) + BitVec.ofNat 64 2048 = sp + 0x8d0#64 by rw [BitVec.add_assoc]; rfl]
  have hp4_slots :
      (ptsToUninit sp 0xd0 ∗ ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512) =
      (ptsToUninit sp 16 ∗ uninitSlots32 6 (sp + 0x10#64) ∗
       uninitSlots sp 0x970 16 22 ∗ uninitSlots sp 0xad0 16 10 ∗ uninitSlots sp 0xb70 16 32) := by
    rw [show (0xd0 : Nat) = 16 + 32 * 6 from rfl, ptsToUninit_add (by decide),
        show BitVec.ofNat 64 16 = 0x10#64 from rfl,
        ptsToUninit_eq_uninitSlots32 6 (sp + 0x10#64) (by decide),
        show (512 : Nat) = 352 + 160 from rfl, ptsToUninit_add (m := 352) (n := 160) (by decide),
        show (sp + 0x970#64) + BitVec.ofNat 64 352 = sp + 0xad0#64 by rw [BitVec.add_assoc]; rfl,
        show (352 : Nat) = 16 * 22 from rfl, ptsToUninit_eq_uninitSlots sp 0x970 16 22 (by decide),
        show (160 : Nat) = 16 * 10 from rfl, ptsToUninit_eq_uninitSlots sp 0xad0 16 10 (by decide),
        show (352 + 160 : Nat) = 16 * 32 from rfl, ptsToUninit_eq_uninitSlots sp 0xb70 16 32 (by decide)]
    sep_perm
  sep_rw [hes_split]
  sep_rw [hp4_slots]
  -- Step +0x0710 .. +0x0720 (4 instructions, cst16_off3b80Atom load)
  refine with_roData_ptsTo cst16_off3b80Atom hro_3b80 (hk := fun hal_3b80 hbnd_3b80 => ?_)
  refine with_roData_ptsTo lanon_20fd3809e27370e8d94213001821c248_0Atom hro_zetas (hlen := rfl) (hk := fun _hal_z hbnd_z => ?_)
  refine with_codeAtom hcode (hk := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_710_720 hmsgLen hspP3 hsp_al hal_3b80 hbnd_3b80
      fun rb720 hsp720 hx9_720 hx10_720 hx19_720 hx20_720 hx21_720 hx24_720 hv2_720 => ?_)
  -- Step segP4a (+0x0720 .. +0x0a00)
  refine with_subAtom hcode (subslice_p4a pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p4a (rb := rb720) hmsgLen hsp720 hsp_al hx9_720 hx10_720 hv2_720
      fun rb4a hsp4a hx8_4a hx11_4a hx12_4a hx19_4a hx20_4a hx21_4a hx24_4a
          hv0_4a hv1_4a hv2_4a hv3_4a hv4_4a hv5_4a hv6_4a hv7_4a hv16_4a hv17_4a hv18_4a hv19_4a hv20_4a => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x720#64)).atomAddr segP4a.id + 0x2e0#64 =
      pl.atomAddr encaps2Atom.id + 0x0a00#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine with_codeAtom hcode (hk := ?_)
  -- Step +0x0a00 .. +0x0a08 (2 instructions: adrp + add lanon + 134)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_a00_a08 hbnd_z fun rbA08 hrbA08 => ?_)
  -- Step segP4b (+0x0a08 .. +0x0bdc)
  refine with_subAtom hcode (subslice_p4b pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p4b (rb := rbA08) (by subst hrbA08; exact hsp4a) hsp_al
      (by subst hrbA08; exact hv0_4a) (by subst hrbA08; exact hv1_4a)
      (by subst hrbA08; exact hv2_4a) (by subst hrbA08; exact hv3_4a)
      (by subst hrbA08; exact hv4_4a) (by subst hrbA08; exact hv5_4a)
      (by subst hrbA08; exact hv6_4a) (by subst hrbA08; exact hv7_4a)
      (by subst hrbA08; exact hv16_4a) (by subst hrbA08; exact hv17_4a)
      (by subst hrbA08; exact hv18_4a) (by subst hrbA08; exact hv19_4a)
      (by subst hrbA08; exact hv20_4a)
      fun rb4b hsp4b hx8_4b hx9_4b hx10_4b hx11_4b hx12_4b hx19_4b hx20_4b hx21_4b hx24_4b
          hv0_4b hv1_4b hv8_15_4b hv22_31_4b => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0xa08#64)).atomAddr segP4b.id + 0x1d4#64 =
      pl.atomAddr encaps2Atom.id + 0x0bdc#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  have hmsgPoly_fold := msgPoly_slots_fold sp msg hmsgLen hsp_va (hsp_off 0x970 (by decide))
  have hzb70 : zeroSlots16 sp 0xb70 32 = ptsTo (sp + 0xb70#64) .full (List.replicate 512 0#8) :=
    zeroSlots16_eq_ptsTo sp 0xb70 32
  sep_rw [hmsgPoly_fold]
  sep_rw [hzb70]
  refine Reaches.mono_pre (by rw [hes_split]; sep_cancel)
    (hcont rb4b hsp_va hsp_al
      hsp4b
      (by subst hrbA08; exact hx8_4b.trans hx8_4a)
      (by subst hrbA08; exact hx9_4b)
      hx10_4b
      (by subst hrbA08; exact hx11_4b.trans hx11_4a)
      (by subst hrbA08; exact hx12_4b.trans hx12_4a)
      (by subst hrbA08; exact hx19_4b.trans (hx19_4a.trans (hx19_720.trans hx19P3)))
      (by subst hrbA08; exact hx20_4b.trans (hx20_4a.trans (hx20_720.trans hx20P3)))
      (by subst hrbA08; exact hx21_4b.trans (hx21_4a.trans (hx21_720.trans hx21P3)))
      (by subst hrbA08
          exact ⟨hx24_4b.1.trans (hx24_4a.1.trans (hx24_720.1.trans hx24P3.1)),
                 hx24_4b.2.1.trans (hx24_4a.2.1.trans (hx24_720.2.1.trans hx24P3.2.1)),
                 hx24_4b.2.2.1.trans (hx24_4a.2.2.1.trans (hx24_720.2.2.1.trans hx24P3.2.2.1)),
                 hx24_4b.2.2.2.trans (hx24_4a.2.2.2.trans (hx24_720.2.2.2.trans hx24P3.2.2.2))⟩)
      hv0_4b hv1_4b hv8_15_4b hv22_31_4b)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P4
