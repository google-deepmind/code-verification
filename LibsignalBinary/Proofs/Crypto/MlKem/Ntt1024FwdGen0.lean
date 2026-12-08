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
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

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
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs SimdRegs ptsTo ptsToUninit
  sepConj_assoc sepConj_comm sepConj_left_comm bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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
  trunc16_bv64_ofNat pts16Prefix pts16Prefix_append pts16Prefix_eq_slots16 polySlot8_sp_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (sub_pc_adv_gen sub_pc_enter_gen)

/-! ## 1. Sub-Atoms `3200..3201`, Stack Constants & GPR Preservation -/

@[expose] def decFwdGenSetupAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 3200 (slice_atom_bytes% kyberDecapsNeonAtom 0x04bc 0x118)
theorem decFwdGenSetupAtom_len : decFwdGenSetupAtom.bytes.length = 0x118 := by decide +kernel
theorem decFwdGenSetupAtom_norel : decFwdGenSetupAtom.relocs = [] := rfl
theorem decFwdGenSetupAtom_align : Nat.max decFwdGenSetupAtom.align 4 % 4 = 0 := rfl

@[expose] def decFwdGenEntryAtom : AtomSep.ObjLink.CodeAtom :=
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


/-! ## 3. 4-Slice Fast General Forward NTT Layers `128..8` (`+0x0720..+0x14c4`) -/

private def gnSlotsFrom (base : BitVec 64) (dq : Dfrac) (u : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq (leBytes128 (bnAt u k)) ∗
    gnSlotsFrom base dq u (startOff + 16) (k + 1) n

private theorem ptsTo_poly32_gn_eq (uPtr : BitVec 64) (u : Fin 32 → BitVec 128) :
    ptsTo uPtr .full (poly32Bytes u) = gnSlotsFrom uPtr .full u 0 0 32 := by
  rw [ptsTo_poly32_slots]
  dsimp only [polySlot8, gnSlotsFrom, bnAt]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp, BitVec.add_assoc, BitVec.add_zero,
    BitVec.reduceAdd, Nat.reduceAdd, Nat.reduceMod]
  rfl

private theorem vecGenAfter8_eq (f : Fin 32 → BitVec 128) :
    FromSeedPolyBase.vecStage8h 1 16
      (FromSeedPolyBase.vecStage8h 2 8
        (FromSeedPolyBase.vecStage8h 4 4
          (FromSeedPolyBase.vecStage8h 8 2
            (FromSeedPolyBase.vecStage8h 16 1 f)))) = vecGenAfter8 f := rfl

set_option maxRecDepth 8192 in
private def g0e : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0720 0x18
set_option maxRecDepth 8192 in
private def g0s0 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0740 0x360
set_option maxRecDepth 8192 in
private def g0s1 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0aa0 0x360
set_option maxRecDepth 8192 in
private def g0s2 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x0e00 0x360
set_option maxRecDepth 8192 in
private def g0s3 : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x1160 0x364

private theorem cal_g0e (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 3209 g0e) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0720#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3209) (start := 0x0720) (len := 0x18) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)
private theorem cal_g0s0 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 3210 g0s0) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0740#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3210) (start := 0x0740) (len := 0x360) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)
private theorem cal_g0s1 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 3211 g0s1) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0aa0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3211) (start := 0x0aa0) (len := 0x360) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)
private theorem cal_g0s2 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 3212 g0s2) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0e00#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3212) (start := 0x0e00) (len := 0x360) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)
private theorem cal_g0s3 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 3213 g0s3) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1160#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 3213) (start := 0x1160) (len := 0x364) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

attribute [local irreducible] bnAt FromSeedPolyBase.vecStage8h

set_option maxRecDepth 262144 in
set_option maxHeartbeats 600000 in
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
  rw [ptsTo_poly32_gn_eq uPtr f]
  dsimp only [DecGenStackConsts, DecGenZetaSlots, polySlot8, gnSlotsFrom, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx22 hx24 ⊢
  cases hx22.symm; cases hx24
  apply with_sub_front (cal_g0e pl); conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 3209 g0e 0x0720#64]
  fast_binom_steps to 0x18
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 3209 g0e 0x0720#64 0x18#64 0x0738#64 rfl]
  mlkem_step_big
  apply with_sub_front (cal_g0s0 pl); conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 3210 g0s0 0x0740#64]
  fast_binom_steps to 0x360
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 3210 g0s0 0x0740#64 0x360#64 0x0aa0#64 rfl]
  apply with_sub_front (cal_g0s1 pl); conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 3211 g0s1 0x0aa0#64]
  fast_binom_steps to 0x360
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 3211 g0s1 0x0aa0#64 0x360#64 0x0e00#64 rfl]
  apply with_sub_front (cal_g0s2 pl); conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 3212 g0s2 0x0e00#64]
  fast_binom_steps to 0x360
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 3212 g0s2 0x0e00#64 0x360#64 0x1160#64 rfl]
  apply with_sub_front (cal_g0s3 pl); conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 3213 g0s3 0x1160#64]
  fast_binom_steps to 0x364
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 3213 g0s3 0x1160#64 0x364#64 0x14c4#64 rfl]
  apply bind_regs2; intro rb' hrb'
  have hfin_out := ptsTo_poly32_gn_eq uPtr
    (FromSeedPolyBase.vecStage8h 1 16 (FromSeedPolyBase.vecStage8h 2 8 (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecStage8h 16 1 f)))))
  dsimp only [gnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfin_out
  simp only [AtomSep.sepConj_emp] at hfin_out
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [DecFwdGenPost]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [show rb'.sp = sp by subst hrb'; rfl, ← vecGenAfter8_eq f, hfin_out]
  dsimp only [DecGenStackConsts, DecGenZetaSlots, polySlot8]
  simp only [AtomSep.sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0
