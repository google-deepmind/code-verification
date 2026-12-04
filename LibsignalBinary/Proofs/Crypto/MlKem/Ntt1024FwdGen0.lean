/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0a
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit

/-!
# Kyber-1024 Decaps General Forward NTT Setup & Layers `128..8` (`Ntt1024FwdGen0`)

Proves:
- `kyber_decaps_fwd_gen_setup_ok` (`neon::kyber_decapsulate` `+0x04bc..+0x05f0`) initializing the
  23 stack vector constants (`DecGenStackConsts`) and `[sp + 0x88]`
- `dec_fwd_gen_layers8_ok` (`neon::kyber_decapsulate` `+0x0720..+0x14c4`) transforming
  `poly32Bytes f` in-place at `uPtr` into `poly32Bytes (vecGenAfter8 f)`
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Reaches regsOwn MachineRegs SimdRegs ptsTo ptsToUninit
  sepConj_assoc sepConj_comm sepConj_left_comm bv64_aligned16_iff_mod16
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (cst16_off2120Atom cst16_off2130Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (nttLayer8hVecPair)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom zetaAtom kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  cst16_off2120_word128 cst16_off2130_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes vecStage8h vecGenAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (polySlot8 slots16 reaches_with_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom ptsTo_poly32_slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  trunc16_bv64_ofNat simdAdd8h_mont_left
  montPre_01 montPre_02 montPre_03 montPre_04 montPre_05 montPre_06 montPre_07 montPre_08
  montPre_09 montPre_10 montPre_11 montPre_12 montPre_13 montPre_14 montPre_15 montPre_16
  montPre_17 montPre_18 montPre_19 montPre_20 montPre_21 montPre_22 montPre_23 montPre_24
  montPre_25 montPre_26 montPre_27 montPre_28 montPre_29 montPre_30 montPre_31
  finish_poly32_out_via fin32_mk_ofNat
  pts16Prefix pts16Prefix_append pts16Prefix_eq_slots16 polySlot8_sp_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0a (
  decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align
  dec_gen_seg0_ok dec_gen_seg1_ok dec_gen_seg2_ok dec_gen_seg3_ok dec_gen_seg4_ok dec_gen_seg5_ok
)

/-! ## 1. Sub-Atoms `3200..3201`, Stack Constants & GPR Preservation -/

@[expose] def decFwdGenSetupAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3200 (slice_atom_bytes% kyberDecapsNeonAtom 0x04bc 0x118)
theorem decFwdGenSetupAtom_len : decFwdGenSetupAtom.bytes.length = 0x118 := by decide +kernel
theorem decFwdGenSetupAtom_norel : decFwdGenSetupAtom.relocs = [] := rfl
theorem decFwdGenSetupAtom_align : Nat.max decFwdGenSetupAtom.align 4 % 4 = 0 := rfl

@[expose] def decFwdGenEntryAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3201 (slice_atom_bytes% kyberDecapsNeonAtom 0x0720 0x18)
theorem decFwdGenEntryAtom_len : decFwdGenEntryAtom.bytes.length = 0x18 := by decide +kernel
theorem decFwdGenEntryAtom_norel : decFwdGenEntryAtom.relocs = [] := rfl
theorem decFwdGenEntryAtom_align : Nat.max decFwdGenEntryAtom.align 4 % 4 = 0 := rfl

/-- The 21 duplicated 16-byte zeta/precomp vectors at `[sp + 0x8b0 .. sp + 0x9f0]`. -/
@[expose] def DecGenZetaSlots (sp : BitVec 64) (dq : Dfrac) : SepProp :=
  polySlot8 (sp + 0x8b0#64) dq
    (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16)
    (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
  polySlot8 (sp + 0x930#64) dq
    (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16)
    (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
  ptsTo (sp + 0x9b0#64) dq (leBytes128 (dup8x16 0x3999#16)) ∗
  ptsTo (sp + 0x9c0#64) dq (leBytes128 (dup8x16 0xfe99#16)) ∗
  ptsTo (sp + 0x9d0#64) dq (leBytes128 (dup8x16 0x0d01#16)) ∗
  ptsTo (sp + 0x9e0#64) dq (leBytes128 (dup8x16 0x7b0a#16)) ∗
  ptsTo (sp + 0x9f0#64) dq (leBytes128 (dup8x16 0xfd0a#16))

/-- All 23 stack constants (`[sp + 0x180]`, `[sp + 0x190]`, `[sp + 0x8b0 .. 0x9f0]`) for `uHat` NTT. -/
@[expose] def DecGenStackConsts (sp : BitVec 64) (dq : Dfrac) : SepProp :=
  ptsTo (sp + 0x180#64) dq (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x190#64) dq (leBytes128 0x03020302030203020100010001000100#128) ∗
  DecGenZetaSlots sp dq

private theorem slots16_21_eq_polySlot8 (sp : BitVec 64)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : BitVec 128)
    (R : SepProp) :
    slots16 sp 0x8b0
        [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] ∗ R =
      polySlot8 (sp + 0x8b0#64) .full z0 z1 z2 z3 z4 z5 z6 z7 ∗
      (polySlot8 (sp + 0x930#64) .full z8 z9 z10 z11 z12 z13 z14 z15 ∗
       (ptsTo (sp + 0x9b0#64) .full (leBytes128 z16) ∗
        (ptsTo (sp + 0x9c0#64) .full (leBytes128 z17) ∗
         (ptsTo (sp + 0x9d0#64) .full (leBytes128 z18) ∗
          (ptsTo (sp + 0x9e0#64) .full (leBytes128 z19) ∗
           (ptsTo (sp + 0x9f0#64) .full (leBytes128 z20) ∗ R)))))) := by
  have hl :
      [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] =
      [z0, z1, z2, z3, z4, z5, z6, z7] ++
      ([z8, z9, z10, z11, z12, z13, z14, z15] ++ [z16, z17, z18, z19, z20]) := rfl
  rw [← pts16Prefix_eq_slots16, hl, pts16Prefix_append, pts16Prefix_append]
  dsimp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
  rw [← polySlot8_sp_eq sp 0x8b0, ← polySlot8_sp_eq sp 0x930]
  dsimp only [Nat.reduceAdd, pts16Prefix]

@[expose] def DecFwdGenSetupPost (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧
  rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x23 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = 0#64 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x19 + 0x10#64 ∧ rb'.x25 = 0xf301#64 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.sp + 0x10c0#64 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp

@[expose] def DecFwdGenPost (rb : MachineRegs) (x22' x24' : BitVec 64) (rb' : MachineRegs) :
    Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
  rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = x22' ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = x24' ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
  rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.simd.v8 = rb.simd.v8

theorem DecFwdGenPost.trans {rb rb1 rb2 : MachineRegs} {a1 b1 a2 b2 : BitVec 64}
    (h1 : DecFwdGenPost rb a1 b1 rb1) (h2 : DecFwdGenPost rb1 a2 b2 rb2) :
    DecFwdGenPost rb a2 b2 rb2 := by
  unfold DecFwdGenPost at h1 h2 ⊢
  rcases h1 with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
    _, p19, _, p21, p22, p23, p24, p25, p26, p27, p28⟩
  rcases h2 with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28⟩
  exact ⟨q0.trans p0, q1.trans p1, q2.trans p2, q3.trans p3, q4.trans p4, q5.trans p5,
    q6.trans p6, q7.trans p7, q8.trans p8, q9.trans p9, q10.trans p10, q11.trans p11,
    q12.trans p12, q13.trans p13, q14.trans p14, q15.trans p15, q16.trans p16, q17.trans p17,
    q18, q19.trans p19, q20, q21.trans p21, q22.trans p22, q23.trans p23, q24.trans p24,
    q25.trans p25, q26.trans p26, q27.trans p27, q28.trans p28⟩

/-! ## 2. Stack Constant-Table Setup Proof (`+0x04bc..+0x05f0`) -/

set_option maxHeartbeats 300000 in
theorem kyber_decaps_fwd_gen_setup_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hpost : ∀ rb' : MachineRegs,
      DecFwdGenSetupPost rb rb' →
      rb'.simd.v8 = 0x0d010d010d010d01#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
         RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
         regsOwn rb' ∗
         ptsTo (rb'.sp + 0x88#64) .full (leBytes64 rb.x23) ∗
         DecGenStackConsts rb'.sp .full ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x04bc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
       regsOwn rb ∗
       ptsToUninit (rb.sp + 0x88#64) 8 ∗
       ptsToUninit (rb.sp + 0x180#64) 32 ∗
       ptsToUninit (rb.sp + 0x8b0#64) 336 ∗ R) post := by
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
       regsOwn rb ∗ ptsToUninit (rb.sp + 0x88#64) 8 ∗
       ptsToUninit (rb.sp + 0x180#64) 32 ∗ ptsToUninit (rb.sp + 0x8b0#64) 336 ∗ R) =
      (ptsToUninit (rb.sp + 0x88#64) 8 ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x180) (16 * 2) ∗
        (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
         (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
          regsOwn rb ∗ R)))) by
      change _ = (ptsToUninit (rb.sp + 0x88#64) 8 ∗
        (ptsToUninit (rb.sp + 0x180#64) 32 ∗
         (ptsToUninit (rb.sp + 0x8b0#64) 336 ∗ _))); sep_perm]
  refine Reaches.materialize_uninit (rb.sp + 0x88#64) 8 fun bs88 hbs88 => ?_
  rw [show (ptsTo (rb.sp + 0x88#64) .full bs88 ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x180) (16 * 2) ∗
        (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
         (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
          regsOwn rb ∗ R)))) =
      (ptsToUninit (rb.sp + BitVec.ofNat 64 0x180) (16 * 2) ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
         RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
         regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗ R))) by sep_perm]
  refine reaches_with_slots16 2 0x180 (by decide) fun vs2 hvs2 => ?_
  rcases vs2 with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> try simp at hvs2
  rw [show (slots16 rb.sp 0x180 [c0, c1] ∗
       (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
         RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
         regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗ R))) =
      (ptsToUninit (rb.sp + BitVec.ofNat 64 0x8b0) (16 * 21) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
        regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        slots16 rb.sp 0x180 [c0, c1] ∗ R)) by sep_perm]
  refine reaches_with_slots16 21 0x8b0 (by decide) fun vs21 hvs21 => ?_
  rcases vs21 with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | ⟨z3, _ | ⟨z4, _ | ⟨z5, _ | ⟨z6,
    _ | ⟨z7, _ | ⟨z8, _ | ⟨z9, _ | ⟨z10, _ | ⟨z11, _ | ⟨z12, _ | ⟨z13, _ | ⟨z14,
    _ | ⟨z15, _ | ⟨z16, _ | ⟨z17, _ | ⟨z18, _ | ⟨z19, _ | ⟨z20, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hvs21
  rw [show (slots16 rb.sp 0x8b0
        [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
        regsOwn rb ∗ ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        slots16 rb.sp 0x180 [c0, c1] ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       (ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        (slots16 rb.sp 0x180 [c0, c1] ∗
         (slots16 rb.sp 0x8b0
           [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20] ∗
          (RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗ R))))) by
      sep_perm]
  rw [slots16_21_eq_polySlot8 rb.sp, ← pts16Prefix_eq_slots16 rb.sp 0x180]
  dsimp only [pts16Prefix, Nat.reduceAdd]
  refine reaches_enter_named_subAtom decFwdGenSetupAtom rfl (start := 0x04bc) (len := 0x118)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ regsOwn rb ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       (ptsTo (rb.sp + 0x88#64) .full bs88 ∗
        (ptsTo (rb.sp + 0x180#64) .full (leBytes128 c0) ∗
         (ptsTo (rb.sp + 400#64) .full (leBytes128 c1) ∗
          (polySlot8 (rb.sp + 0x8b0#64) .full z0 z1 z2 z3 z4 z5 z6 z7 ∗
           (polySlot8 (rb.sp + 0x930#64) .full z8 z9 z10 z11 z12 z13 z14 z15 ∗
            (ptsTo (rb.sp + 0x9b0#64) .full (leBytes128 z16) ∗
             (ptsTo (rb.sp + 0x9c0#64) .full (leBytes128 z17) ∗
              (ptsTo (rb.sp + 0x9d0#64) .full (leBytes128 z18) ∗
               (ptsTo (rb.sp + 0x9e0#64) .full (leBytes128 z19) ∗
                (ptsTo (rb.sp + 0x9f0#64) .full (leBytes128 z20) ∗
                 (RODataAtomLoaded cst16_off2120Atom pl ∗
                  RODataAtomLoaded cst16_off2130Atom pl ∗ R)))))))))))) =
      (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x88#64) .full bs88 ∗
       ptsTo (rb.sp + 0x180#64) .full (leBytes128 c0) ∗
       ptsTo (rb.sp + 0x190#64) .full (leBytes128 c1) ∗
       polySlot8 (rb.sp + 0x8b0#64) .full z0 z1 z2 z3 z4 z5 z6 z7 ∗
       polySlot8 (rb.sp + 0x930#64) .full z8 z9 z10 z11 z12 z13 z14 z15 ∗
       ptsTo (rb.sp + 0x9b0#64) .full (leBytes128 z16) ∗
       ptsTo (rb.sp + 0x9c0#64) .full (leBytes128 z17) ∗
       ptsTo (rb.sp + 0x9d0#64) .full (leBytes128 z18) ∗
       ptsTo (rb.sp + 0x9e0#64) .full (leBytes128 z19) ∗
       ptsTo (rb.sp + 0x9f0#64) .full (leBytes128 z20) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗
        RODataAtomLoaded cst16_off2130Atom pl ∗ R)) by sep_perm]
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19_0, x20, x21, x22, x23_0, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  cases simd
  dsimp only at hsp hsp_al ⊢
  sym_ntt_seg decFwdGenSetupAtom decFwdGenSetupAtom_len decFwdGenSetupAtom_norel
    decFwdGenSetupAtom_align to 0x118
  have hperm_s1 : ∀ (reg p88 p180 p190 q0 q1 p16 p17 p18 p19 p20 : SepProp),
      (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ reg ∗
       p88 ∗ p180 ∗ p190 ∗ q0 ∗ q1 ∗ p16 ∗ p17 ∗ p18 ∗ p19 ∗ p20 ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗
        RODataAtomLoaded cst16_off2130Atom pl ∗ R)) =
      (CodeAtomLoaded decFwdGenSetupAtom pl' ∗ reg ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        RODataAtomLoaded cst16_off2120Atom pl ∗
        RODataAtomLoaded cst16_off2130Atom pl ∗
        p180 ∗ p190 ∗ (q0 ∗ (q1 ∗ p16 ∗ p17 ∗ p18 ∗ p19 ∗ p20 ∗ p88 ∗ R)))) := by
    intros; sep_perm
  rw [hperm_s1]
  refine reaches_exit_named_subAtom decFwdGenSetupAtom rfl hlink (endOff := 0x05d4) (by decide) ?_ rfl
  rw [polySlot8_sp_eq sp 0x8b0]
  dsimp only [pts16Prefix, Nat.reduceAdd]
  iterate 7 mlkem_step_big
  simp only [cst16_off2120_word128, cst16_off2130_word128, trunc16_bv64_ofNat, Nat.reduceMod]
  have hfold_z0 : ∀ (v1 v2 v3 v4 v5 v6 v7 : BitVec 128) (tail : SepProp),
      (ptsTo (sp + BitVec.ofNat 64 0x8b0) .full (leBytes128 (dup8x16 0x03c2#16)) ∗
       (ptsTo (sp + BitVec.ofNat 64 2240) .full (leBytes128 v1) ∗
        (ptsTo (sp + BitVec.ofNat 64 2256) .full (leBytes128 v2) ∗
         (ptsTo (sp + BitVec.ofNat 64 2272) .full (leBytes128 v3) ∗
          (ptsTo (sp + BitVec.ofNat 64 2288) .full (leBytes128 v4) ∗
           (ptsTo (sp + BitVec.ofNat 64 2304) .full (leBytes128 v5) ∗
            (ptsTo (sp + BitVec.ofNat 64 2320) .full (leBytes128 v6) ∗
             (ptsTo (sp + BitVec.ofNat 64 2336) .full (leBytes128 v7) ∗ tail)))))))) =
      (polySlot8 (sp + 0x8b0#64) .full (dup8x16 0x03c2#16) v1 v2 v3 v4 v5 v6 v7 ∗ tail) := by
    intros v1 v2 v3 v4 v5 v6 v7 tail
    rw [polySlot8_sp_eq sp 0x8b0]
    dsimp only [pts16Prefix, Nat.reduceAdd]
  rw [hfold_z0]
  have hperm_s2 : ∀ (reg : SepProp),
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ reg ∗
       ptsTo (sp + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
       RODataAtomLoaded cst16_off2130Atom pl ∗
       ptsTo (sp + 400#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗
       polySlot8 (sp + 0x8b0#64) .full
         (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16)
         (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
       polySlot8 (sp + 0x930#64) .full
         (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16)
         (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
       ptsTo (sp + 0x9b0#64) .full (leBytes128 (dup8x16 0x3999#16)) ∗
       ptsTo (sp + 0x9c0#64) .full (leBytes128 (dup8x16 0xfe99#16)) ∗
       ptsTo (sp + 0x9d0#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
       ptsTo (sp + 0x9e0#64) .full (leBytes128 (dup8x16 0x7b0a#16)) ∗
       ptsTo (sp + 0x9f0#64) .full (leBytes128 (dup8x16 0xfd0a#16)) ∗
       ptsTo (sp + 0x88#64) .full (leBytes64 x23_0) ∗ R) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
       reg ∗
       ptsTo (sp + 0x88#64) .full (leBytes64 x23_0) ∗
       DecGenStackConsts sp .full ∗ R) := by
    intro reg; dsimp only [DecGenStackConsts, DecGenZetaSlots]; sep_perm
  rw [hperm_s2]
  refine hpost _ ?_
    (by dsimp +zetaDelta only [Arm64.mapSimdLanes]
        simp only [Std.Legacy.Range.forIn_eq_forIn_range']
        decide +kernel)
  unfold DecFwdGenSetupPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Segments `6..7` & Unrolled General Forward NTT Layers `128..8` (`+0x0720..+0x14c4`) -/

set_option maxHeartbeats 300000 in
private theorem dec_gen_seg6_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (vd1 : BitVec 128)
      (sv_129 : BitVec 128)
      (_hsv_129 : sv_129 = (simdSub8h (simdSshr8h (simdSqdmulh8h o11 (dup8x16 (BitVec.truncate 16 0x5b2#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o11 (dup8x16 (BitVec.truncate 16 0xfbb2#64))) v10) 1)))
      (sv_130 : BitVec 128)
      (_hsv_130 : sv_130 = (simdSshr8h (simdSqdmulh8h o13 (dup8x16 (BitVec.truncate 16 0xf9be#64))) 1))
      (sv_131 : BitVec 128)
      (_hsv_131 : sv_131 = (simdSshr8h (simdSqdmulh8h (simdMul8h o13 (dup8x16 (BitVec.truncate 16 0x53be#64))) v10) 1))
      (sv_132 : BitVec 128)
      (_hsv_132 : sv_132 = (simdSqdmulh8h o17 (dup8x16 (BitVec.truncate 16 0xfd57#64))))
      (sv_133 : BitVec 128)
      (_hsv_133 : sv_133 = (simdSshr8h (simdSqdmulh8h (simdMul8h o15 (dup8x16 (BitVec.truncate 16 0x997e#64))) v10) 1))
      (sv_134 : BitVec 128)
      (_hsv_134 : sv_134 = (simdSshr8h (simdSqdmulh8h o15 (dup8x16 0xff7e#16)) 1))
      (sv_135 : BitVec 128)
      (_hsv_135 : sv_135 = (simdMul8h o17 (dup8x16 (BitVec.truncate 16 0x9257#64))))
      (vd22 : BitVec 128)
      (sv_136 : BitVec 128)
      (_hsv_136 : sv_136 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o11 (dup8x16 (BitVec.truncate 16 0x5b2#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o11 (dup8x16 (BitVec.truncate 16 0xfbb2#64))) v10) 1)) o10))
      (sv_137 : BitVec 128)
      (_hsv_137 : sv_137 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v20 v3) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v20 v18) v10) 1)) v1))
      (sv_138 : BitVec 128)
      (_hsv_138 : sv_138 = (simdSub8h v1 (simdSub8h (simdSshr8h (simdSqdmulh8h v20 v3) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v20 v18) v10) 1))))
      (sv_139 : BitVec 128)
      (_hsv_139 : sv_139 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v22 v23) 1) (simdSshr8h (simdSqdmulh8h v21 v10) 1)) v2))
      (sv_140 : BitVec 128)
      (_hsv_140 : sv_140 = (simdSub8h v2 (simdSub8h (simdSshr8h (simdSqdmulh8h v22 v23) 1) (simdSshr8h (simdSqdmulh8h v21 v10) 1))))
      (sv_141 : BitVec 128)
      (_hsv_141 : sv_141 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o5 (dup8x16 (BitVec.truncate 16 0x108#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o5 v24) v10) 1)) o4))
      (sv_142 : BitVec 128)
      (_hsv_142 : sv_142 = (simdSub8h o4 (simdSub8h (simdSshr8h (simdSqdmulh8h o5 (dup8x16 (BitVec.truncate 16 0x108#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o5 v24) v10) 1))))
      (sv_143 : BitVec 128)
      (_hsv_143 : sv_143 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o7 (dup8x16 (BitVec.truncate 16 0x17f#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o7 (dup8x16 (BitVec.truncate 16 0x8e7f#64))) v10) 1)) o6))
      (sv_144 : BitVec 128)
      (_hsv_144 : sv_144 = (simdSub8h o6 (simdSub8h (simdSshr8h (simdSqdmulh8h o7 (dup8x16 (BitVec.truncate 16 0x17f#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o7 (dup8x16 (BitVec.truncate 16 0x8e7f#64))) v10) 1))))
      (sv_145 : BitVec 128)
      (_hsv_145 : sv_145 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o9 (dup8x16 (BitVec.truncate 16 0xfcc3#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o9 (dup8x16 (BitVec.truncate 16 0x15c3#64))) v10) 1)) o8))
      (sv_146 : BitVec 128)
      (_hsv_146 : sv_146 = (simdSub8h o8 (simdSub8h (simdSshr8h (simdSqdmulh8h o9 (dup8x16 (BitVec.truncate 16 0xfcc3#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o9 (dup8x16 (BitVec.truncate 16 0x15c3#64))) v10) 1)))),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0xbd0#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 0xd6dc#64 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
          x20 x21 uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk o10 vd1 o12 o14 o16 sv_129 (dup8x16 (BitVec.truncate 16 0x5ef9#64)) sv_130 v8 v9
          v10 v11 v12 v13 v14 v15 sv_131 sv_132 o19 sv_133 sv_134 sv_135 vd22 o18 sv_136
          (dup8x16 (BitVec.truncate 16 0x3f9#64)) v26 v27 v28 v29 v30 v31)) ∗
         polySlot8 uPtr .full sv_137 sv_138 sv_139 sv_140 sv_141 sv_142 sv_143 sv_144 ∗
         polySlot8 (uPtr + 0x80#64) .full sv_145 sv_146 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 (simdAdd8h v16 v4) (simdAdd8h (simdSub8h v19 v7) v0) (simdSub8h v4 v16) (simdSub8h v0 (simdSub8h v19 v7)) ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0xa20#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0xbd0
  exact hcont _ _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ rfl _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
private theorem dec_gen_seg7_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (vd0 : BitVec 128)
      (vd1 : BitVec 128)
      (vd2 : BitVec 128)
      (vd3 : BitVec 128)
      (vd4 : BitVec 128)
      (vd5 : BitVec 128)
      (vd7 : BitVec 128)
      (vd16 : BitVec 128)
      (vd17 : BitVec 128)
      (vd18 : BitVec 128)
      (vd19 : BitVec 128)
      (vd20 : BitVec 128)
      (vd21 : BitVec 128)
      (vd22 : BitVec 128)
      (vd23 : BitVec 128)
      (vd24 : BitVec 128)
      (vd25 : BitVec 128)
      (vd26 : BitVec 128)
      (sv_147 : BitVec 128)
      (_hsv_147 : sv_147 = (simdAdd8h (simdSub8h (simdSshr8h v17 1) (simdSshr8h (simdSqdmulh8h v21 v10) 1)) v4))
      (sv_148 : BitVec 128)
      (_hsv_148 : sv_148 = (simdSub8h v4 (simdSub8h (simdSshr8h v17 1) (simdSshr8h (simdSqdmulh8h v21 v10) 1))))
      (sv_149 : BitVec 128)
      (_hsv_149 : sv_149 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v18 v25) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v18 v6) v10) 1)) v23))
      (sv_150 : BitVec 128)
      (_hsv_150 : sv_150 = (simdSub8h v23 (simdSub8h (simdSshr8h (simdSqdmulh8h v18 v25) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v18 v6) v10) 1))))
      (sv_151 : BitVec 128)
      (_hsv_151 : sv_151 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o21 (dup8x16 (BitVec.truncate 16 0x2dc#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 (dup8x16 (BitVec.truncate 16 x9))) v10) 1)) o20))
      (sv_152 : BitVec 128)
      (_hsv_152 : sv_152 = (simdSub8h o20 (simdSub8h (simdSshr8h (simdSqdmulh8h o21 (dup8x16 (BitVec.truncate 16 0x2dc#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 (dup8x16 (BitVec.truncate 16 x9))) v10) 1))))
      (sv_153 : BitVec 128)
      (_hsv_153 : sv_153 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o23 (dup8x16 (BitVec.truncate 16 0x260#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 (dup8x16 (BitVec.truncate 16 0x2260#64))) v10) 1)) o22))
      (sv_154 : BitVec 128)
      (_hsv_154 : sv_154 = (simdSub8h o22 (simdSub8h (simdSshr8h (simdSqdmulh8h o23 (dup8x16 (BitVec.truncate 16 0x260#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 (dup8x16 (BitVec.truncate 16 0x2260#64))) v10) 1))))
      (sv_155 : BitVec 128)
      (_hsv_155 : sv_155 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o25 (dup8x16 (BitVec.truncate 16 0xf9fa#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o25 (dup8x16 (BitVec.truncate 16 0x47fa#64))) v10) 1)) o24))
      (sv_156 : BitVec 128)
      (_hsv_156 : sv_156 = (simdSub8h o24 (simdSub8h (simdSshr8h (simdSqdmulh8h o25 (dup8x16 (BitVec.truncate 16 0xf9fa#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o25 (dup8x16 (BitVec.truncate 16 0x47fa#64))) v10) 1))))
      (sv_157 : BitVec 128)
      (_hsv_157 : sv_157 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o27 (dup8x16 (BitVec.truncate 16 0x19b#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o27 (dup8x16 (BitVec.truncate 16 0x229b#64))) v10) 1)) o26))
      (sv_158 : BitVec 128)
      (_hsv_158 : sv_158 = (simdSub8h o26 (simdSub8h (simdSshr8h (simdSqdmulh8h o27 (dup8x16 (BitVec.truncate 16 0x19b#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o27 (dup8x16 (BitVec.truncate 16 0x229b#64))) v10) 1))))
      (sv_159 : BitVec 128)
      (_hsv_159 : sv_159 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o29 v27) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o29 (dup8x16 (BitVec.truncate 16 0x6833#64))) v10) 1)) o28))
      (sv_160 : BitVec 128)
      (_hsv_160 : sv_160 = (simdSub8h o28 (simdSub8h (simdSshr8h (simdSqdmulh8h o29 v27) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o29 (dup8x16 (BitVec.truncate 16 0x6833#64))) v10) 1))))
      (sv_161 : BitVec 128)
      (_hsv_161 : sv_161 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o31 (dup8x16 (BitVec.truncate 16 0xf9dd#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o31 (dup8x16 (BitVec.truncate 16 0xc0dd#64))) v10) 1)) o30))
      (sv_162 : BitVec 128)
      (_hsv_162 : sv_162 = (simdSub8h o30 (simdSub8h (simdSshr8h (simdSqdmulh8h o31 (dup8x16 (BitVec.truncate 16 0xf9dd#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o31 (dup8x16 (BitVec.truncate 16 0xc0dd#64))) v10) 1)))),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0xd84#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 (uPtr + 0x10#64) x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk vd0 vd1 vd2 vd3 vd4 vd5 0x03020302030203020100010001000100#128 vd7 v8 v9 v10 v11
          v12 v13 v14 v15 vd16 vd17 vd18 vd19 vd20 vd21 vd22 vd23 vd24 vd25 vd26 v27 v28 v29
          v30 v31)) ∗
         polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 v24 (simdSub8h v0 v5) (simdAdd8h (simdSub8h v7 v16) v2) (simdSub8h v2 (simdSub8h v7 v16)) (simdAdd8h (simdSub8h v20 v19) v3) (simdSub8h v3 (simdSub8h v20 v19)) ∗
         polySlot8 (uPtr + 0x100#64) .full sv_147 sv_148 sv_149 sv_150 sv_151 sv_152 sv_153 sv_154 ∗
         polySlot8 (uPtr + 0x180#64) .full sv_155 sv_156 sv_157 sv_158 sv_159 sv_160 sv_161 sv_162 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0xbd0#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0xd84
  exact hcont _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 300000 in
theorem dec_fwd_gen_layers8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uPtr : BitVec 64} {dC : Dfrac}
    {f : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx22 : rb.x22 = uPtr) (hx24 : rb.x24 = uPtr + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdGenPost rb uPtr (uPtr + 0x10#64) rb' →
      rb'.x8 = 0#64 → rb'.x9 = uPtr + 0x10#64 → rb'.x11 = pl.atomAddr zetaAtom.id →
      rb'.simd.v6 = 0x03020302030203020100010001000100#128 →
      rb'.simd.v10 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x14c4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         DecGenStackConsts rb'.sp dC ∗
         ptsTo uPtr .full (poly32Bytes (vecGenAfter8 f)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0720#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       DecGenStackConsts rb.sp dC ∗
       ptsTo uPtr .full (poly32Bytes f) ∗ R) post := by
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  refine reaches_enter_named_subAtom decFwdGenEntryAtom rfl (start := 0x0720) (len := 0x18)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl1 hlink1 => ?_
  rw [show (CodeAtomLoaded decFwdGenEntryAtom pl1 ∗ regsOwn rb ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       (DecGenStackConsts rb.sp dC ∗ ptsTo uPtr .full (poly32Bytes f) ∗ R)) =
      (CodeAtomLoaded decFwdGenEntryAtom pl1 ∗ regsOwn rb ∗
       ptsTo uPtr .full (poly32Bytes f) ∗
       DecGenStackConsts rb.sp dC ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) by sep_perm]
  dsimp only [DecGenStackConsts, DecGenZetaSlots]
  rw [ptsTo_poly32_slots uPtr]
  simp only [sepConj_assoc]
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hsp hsp_al hx22 hx24 ⊢
  cases hx22.symm; cases hx24
  sym_ntt_seg decFwdGenEntryAtom decFwdGenEntryAtom_len decFwdGenEntryAtom_norel
    decFwdGenEntryAtom_align to 0x18
  have hperm_e1 : ∀ (reg : SepProp),
      (CodeAtomLoaded decFwdGenEntryAtom pl1 ∗ reg ∗
       polySlot8 uPtr .full (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
       polySlot8 (uPtr + 0x80#64) .full (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
       polySlot8 (uPtr + 0x100#64) .full (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
       polySlot8 (uPtr + 0x180#64) .full (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
       ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
       polySlot8 (sp + 0x8b0#64) dC
         (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16)
         (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
       polySlot8 (sp + 0x930#64) dC
         (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16)
         (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
       ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
       ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
       ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
       ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
       ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) =
      (CodeAtomLoaded decFwdGenEntryAtom pl1 ∗ reg ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        ptsTo uPtr .full (poly32Bytes f) ∗
        DecGenStackConsts sp dC ∗ R)) := by
    intro reg; rw [ptsTo_poly32_slots uPtr]; dsimp only [DecGenStackConsts, DecGenZetaSlots]; sep_perm
  rw [hperm_e1]
  refine reaches_exit_named_subAtom decFwdGenEntryAtom rfl hlink1 (endOff := 0x0738) (by decide) ?_ rfl
  mlkem_step_big
  refine reaches_enter_named_subAtom decFwdGenLayersAtom rfl (start := 0x0740) (len := 0xd84)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl2 hlink2 => ?_
  have hperm_e2 : ∀ (reg : SepProp),
      (CodeAtomLoaded decFwdGenLayersAtom pl2 ∗ reg ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       (ptsTo uPtr .full (poly32Bytes f) ∗ DecGenStackConsts sp dC ∗ R)) =
      (CodeAtomLoaded decFwdGenLayersAtom pl2 ∗ reg ∗
       ptsTo uPtr .full (poly32Bytes f) ∗
       DecGenStackConsts sp dC ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) := by
    intro reg; sep_perm
  rw [hperm_e2]
  dsimp only [DecGenStackConsts, DecGenZetaSlots]
  rw [ptsTo_poly32_slots uPtr]
  simp only [sepConj_assoc]
  refine dec_gen_seg0_ok hsp_al ?_; intros
  refine dec_gen_seg1_ok hsp_al ?_; intros
  refine dec_gen_seg2_ok hsp_al ?_; intros
  refine dec_gen_seg3_ok hsp_al ?_; intros
  refine dec_gen_seg4_ok hsp_al ?_; intros
  refine dec_gen_seg5_ok hsp_al ?_; intros
  refine dec_gen_seg6_ok hsp_al ?_; intros
  refine dec_gen_seg7_ok hsp_al ?_; intros
  refine finish_poly32_out_via (vecGenAfter8 f) (vecGenAfter8 f) rfl ?_ ?_
  · have hst : ∀ (vCnt kInit : Nat) (v : Fin 32 → BitVec 128) (n : Nat),
        vecStage8h vCnt kInit v (OfNat.ofNat n) =
          (if (n % 32) % (2 * vCnt) < vCnt then
            if h : n % 32 + vCnt < 32 then
              (nttLayer8hVecPair (v (OfNat.ofNat n))
                (v ⟨n % 32 + vCnt, h⟩) (kInit + (n % 32) / (2 * vCnt))).1
            else v (OfNat.ofNat n)
           else
            (nttLayer8hVecPair (v ⟨n % 32 - vCnt, by
                have := Nat.mod_lt n (by decide : 0 < 32); omega⟩)
              (v (OfNat.ofNat n)) (kInit + (n % 32) / (2 * vCnt))).2) :=
      fun _ _ _ _ => rfl
    simp only [vecGenAfter8, ↓hst, nttLayer8hVecPair, ↓fin32_mk_ofNat, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
      ↓reduceDIte, ↓reduceIte]
    simp_ntt_out [trunc16_bv64_ofNat, Nat.reduceMod,
      montPre_01, montPre_02, montPre_03, montPre_04, montPre_05, montPre_06, montPre_07,
      montPre_08, montPre_09, montPre_10, montPre_11, montPre_12, montPre_13, montPre_14,
      montPre_15, montPre_16, montPre_17, montPre_18, montPre_19, montPre_20, montPre_21,
      montPre_22, montPre_23, montPre_24, montPre_25, montPre_26, montPre_27, montPre_28,
      montPre_29, montPre_30, montPre_31, simdAdd8h_mont_left]
  · have hperm_e3 : ∀ (reg : SepProp),
        (CodeAtomLoaded decFwdGenLayersAtom pl2 ∗ reg ∗
         ptsTo uPtr .full (poly32Bytes (vecGenAfter8 f)) ∗
         (ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
          (ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
           (polySlot8 (sp + 0x8b0#64) dC
              (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16)
              (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
            (polySlot8 (sp + 0x930#64) dC
               (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16)
               (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
             (ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
              (ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
               (ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
                (ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
                 (ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
                  (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R))))))))))) =
        (CodeAtomLoaded decFwdGenLayersAtom pl2 ∗ reg ∗
         (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          DecGenStackConsts sp dC ∗
          ptsTo uPtr .full (poly32Bytes (vecGenAfter8 f)) ∗ R)) := by
      intro reg; dsimp only [DecGenStackConsts, DecGenZetaSlots]; sep_perm
    rw [hperm_e3]
    refine reaches_exit_named_subAtom decFwdGenLayersAtom rfl hlink2 (endOff := 0x14c4) (by decide)
      (hcont _ ?_ rfl rfl rfl rfl rfl) rfl
    unfold DecFwdGenPost; dsimp -zeta only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0
