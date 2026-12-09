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
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Phase `P8` Assembly (`+0x1078 .. +0x28c4`) & Combined `P0..P8` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB`)

Steps all 1,554 straight-line NEON butterfly instructions (`+0x1078..+0x28c0`) inline across 8
relocation-free sub-atoms via `AutoFastNttStepper` and steps `+0x28c0: bl memcpy`, establishing
`ptsTo (sp + 0xd70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot))` at `+0x28c4`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  ptsTo ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open CryptoGames.MLKEM (
  Poly16 byteDecodeRaw bytesToPoly16 decodeAndDecompress
  neonPolyNttMul16 neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Generated.Crypto (
  cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom cst16_off3ba0Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  pairSlots pairSlots_congr pairSlots_eq_ptsTo poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2 drop_pers calleeSaveFrame
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop (polyPairFn)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA (step_encaps2_p0_p7)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  polyVec128_eq_st0 st0 stOut stOut_eq_inv_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  swap_raw_front sub_pc_adv_gen sub_pc_enter_gen
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
attribute [local irreducible] CodeAtomLoaded RODataAtomLoaded StackBelow calleeSaveFrame
attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

private theorem drop_code {a : CodeAtom} {pl : LinkPlacement} {Q : SepProp} :
    CodeAtomLoaded a pl ∗ Q ⊢ Q := drop_pers

private theorem bind_regs4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 C2 C3 : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C1 ∗ C2 ∗ C3 ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C1 ∗ C2 ∗ C3 ∗ regsOwn r ∗ Rest) post :=
  h r rfl

private theorem with_codeAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : Reaches onExit pc (CodeAtomLoaded encaps2Atom pl ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hhas_ctx (sepConj_mono_left P hcode)) hk

/-! ## 1. Slot Helpers & 8 Sub-Atom Slices (`+0x1078 .. +0x28c0`) -/

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (f k)) ∗
    natVecSlotsFrom base f (startOff + 16) (k + 1) n

private theorem pairSlots16_to_st0 (sp : BitVec 64) (p : Poly16) :
    pairSlots 16 (sp + 0xb70#64) (polyPairFn p) =
      natVecSlotsFrom sp (st0 p) 0xb70 0 32 := by
  have hcongr : pairSlots 16 (sp + 0xb70#64) (polyPairFn p) =
      pairSlots 16 (sp + 0xb70#64) (fun c => (st0 p (2 * c), st0 p (2 * c + 1))) := by
    refine pairSlots_congr 16 _ fun c hc => Prod.ext ?_ ?_
    · dsimp only [polyPairFn]; rw [← polyVec128_eq_st0 p (2 * c) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
    · dsimp only [polyPairFn]; rw [← polyVec128_eq_st0 p (2 * c + 1) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hcongr]
  dsimp only [pairSlots, natVecSlotsFrom]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, AtomSep.sepConj_emp]
  rfl

private theorem stOut_slots_to_ptsTo (sp : BitVec 64) {dot : Poly16} (hdot : dot.size = 256)
    (hva : (sp + 0xb70#64).toNat + 512 ≤ 2 ^ 64) :
    let s1 := (neonInvNttStage16 2 127 true dot).1
    let s2 := (neonInvNttStage16 4 63 false s1).1
    natVecSlotsFrom sp (stOut s2) 0xb70 0 32 =
    ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) := by
  intro s1 s2
  have hpoly : poly16ToBytes (neonInvNttMontgomery16 dot) =
      Encaps2Defs.pairSlotsBytes 16 (polyPairFn (neonInvNttMontgomery16 dot)) := rfl
  rw [hpoly, ← pairSlots_eq_ptsTo 16 (sp + 0xb70#64) (polyPairFn (neonInvNttMontgomery16 dot)) hva]
  have hcongr : pairSlots 16 (sp + 0xb70#64) (polyPairFn (neonInvNttMontgomery16 dot)) =
      pairSlots 16 (sp + 0xb70#64) (fun c => (stOut s2 (2 * c), stOut s2 (2 * c + 1))) := by
    refine pairSlots_congr 16 _ fun c hc => Prod.ext ?_ ?_
    · dsimp only [polyPairFn]; rw [stOut_eq_inv_polyVec128 hdot (2 * c) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
    · dsimp only [polyPairFn]; rw [stOut_eq_inv_polyVec128 hdot (2 * c + 1) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hcongr]
  dsimp only [pairSlots, natVecSlotsFrom]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, AtomSep.sepConj_emp]
  rfl

set_option maxRecDepth 8192 in
private def p8s0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1078 0x30c
set_option maxRecDepth 8192 in
private def p8s1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1384 0x30c
set_option maxRecDepth 8192 in
private def p8s2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1690 0x30c
set_option maxRecDepth 8192 in
private def p8s3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x199c 0x30c
set_option maxRecDepth 8192 in
private def p8s4 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1ca8 0x30c
set_option maxRecDepth 8192 in
private def p8s5 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1fb4 0x30c
set_option maxRecDepth 8192 in
private def p8s6 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x22c0 0x30c
set_option maxRecDepth 8192 in
private def p8s7 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x25cc 0x2f4

private theorem cal_p8s0 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 820 p8s0) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1078#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 820) (start := 0x1078) (len := 0x30c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)
private theorem cal_p8s1 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 821 p8s1) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1384#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 821) (start := 0x1384) (len := 0x30c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)
private theorem cal_p8s2 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 822 p8s2) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1690#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 822) (start := 0x1690) (len := 0x30c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)
private theorem cal_p8s3 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 823 p8s3) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x199c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 823) (start := 0x199c) (len := 0x30c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)
private theorem cal_p8s4 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 824 p8s4) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1ca8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 824) (start := 0x1ca8) (len := 0x30c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)
private theorem cal_p8s5 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 825 p8s5) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1fb4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 825) (start := 0x1fb4) (len := 0x30c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)
private theorem cal_p8s6 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 826 p8s6) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x22c0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 826) (start := 0x22c0) (len := 0x30c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)
private theorem cal_p8s7 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded (subAtom 827 p8s7) (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x25cc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 827) (start := 0x25cc) (len := 0x2f4) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) (by decide +kernel)

/-! ## 2. Isolated Phase `P8` (`+0x1078 .. +0x28c0`) with Opaque `s2` & Frame `R` -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 262144 in
private theorem step_encaps2_p8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp : BitVec 64} {rb7 : MachineRegs} {s2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp7 : rb7.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hcont : ∀ rb8 : MachineRegs,
      rb8.sp = sp →
      rb8.x0 = sp + 0xd70#64 →
      rb8.x1 = sp + 0xb70#64 →
      rb8.x2 = 512#64 →
      rb8.x19 = rb7.x19 →
      rb8.x20 = sp + 0xd70#64 →
      rb8.x24 = rb7.x24 →
      rb8.x25 = rb7.x25 →
      rb8.x26 = rb7.x26 →
      rb8.x27 = rb7.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c0#64)
        (CodeAtomLoaded encaps2Atom pl ∗
          regsOwn rb8 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x70#64) 0x40 ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0xc0#64) 16 ∗
          natVecSlotsFrom sp (stOut s2) 0xb70 0 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1078#64)
      (CodeAtomLoaded encaps2Atom pl ∗
        regsOwn rb7 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7) ∗
        natVecSlotsFrom sp (st0 s2) 0xb70 0 32 ∗ R) post := by
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 sp 6 7 (by decide) fun fSc => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb7 ∗ _) ?_
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  rcases rb7 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp7 hcont
  subst spR
  apply with_sub_front (cal_p8s0 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 820 p8s0 0x1078#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 820 p8s0 0x1078#64 0x30c#64 0x1384#64 rfl]
  apply with_sub_front (cal_p8s1 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 821 p8s1 0x1384#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 821 p8s1 0x1384#64 0x30c#64 0x1690#64 rfl]
  apply with_sub_front (cal_p8s2 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 822 p8s2 0x1690#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 822 p8s2 0x1690#64 0x30c#64 0x199c#64 rfl]
  apply with_sub_front (cal_p8s3 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 823 p8s3 0x199c#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 823 p8s3 0x199c#64 0x30c#64 0x1ca8#64 rfl]
  apply with_sub_front (cal_p8s4 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 824 p8s4 0x1ca8#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 824 p8s4 0x1ca8#64 0x30c#64 0x1fb4#64 rfl]
  apply with_sub_front (cal_p8s5 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 825 p8s5 0x1fb4#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 825 p8s5 0x1fb4#64 0x30c#64 0x22c0#64 rfl]
  apply with_sub_front (cal_p8s6 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 826 p8s6 0x22c0#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 826 p8s6 0x22c0#64 0x30c#64 0x25cc#64 rfl]
  apply with_sub_front (cal_p8s7 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 827 p8s7 0x25cc#64]
  fast_invntt_steps to 0x2f4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encaps2Atom pl 827 p8s7 0x25cc#64 0x2f4#64 0x28c0#64 rfl]
  sponge_free_range sp 0x70 0xb0
  sponge_free_range sp 0xc0 0xd0
  apply bind_regs4; intro rb8 hrb8
  refine Reaches.mono_pre ?_ (hcont rb8
    (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl)
    (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl)
    (by subst hrb8; rfl) (by subst hrb8; rfl))
  dsimp only [natVecSlotsFrom, Nat.reduceAdd]
  simp only [AtomSep.sepConj_emp, AtomSep.emp_sepConj]
  invntt_frame

/-! ## 3. Combined `P0..P8` (`+0x0000 .. +0x28c4`) -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 262144 in
theorem step_encaps2_p0_p8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hro_3b80 : ctx ⊢ RODataAtomLoaded cst16_off3b80Atom pl)
    (hro_3b90 : ctx ⊢ RODataAtomLoaded cst16_off3b90Atom pl)
    (hro_3ba0 : ctx ⊢ RODataAtomLoaded cst16_off3ba0Atom pl)
    (hro_zetas : ctx ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none)
    (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none)
    (hven3 : pl.veneerAt encaps2Atom.id 0x28c0 = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080) (hekLen : ek.length = 1152)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64
      let sp := (spCS - 4096#64) - 0x770#64
      let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
      let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        bytesToPoly16 ((es.drop (512 * i)).take 512)
      let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
      let dot : Poly16 := (List.range 3).foldl
        (fun acc j =>
          let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
          Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
        (Array.replicate 256 0#16)
      let inv : Poly16 := neonInvNttMontgomery16 dot
      sp.toNat + 6128 ≤ 2 ^ 64 →
      sp.toNat % 16 = 0 →
      rb.sp = sp →
      rb.x19 = sretPtr →
      rb.x20 = sp + 0xd70#64 →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗
          calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
          ptsToUninit sp 0x60 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x70#64) 0x40 ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0xc0#64) 16 ∗
          ptsTo (sp + 0xd0#64) .full es ∗
          ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsTo (sp + 0x970#64) .full (poly16ToBytes msgPoly) ∗
          ptsToUninit (sp + 0xb70#64) 512 ∗
          ptsTo (sp + 0xd70#64) .full (poly16ToBytes inv) ∗
          ptsToUninit (sp + 0xf70#64) 2048 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine step_encaps2_p0_p7 hcode hmc_code hro_3b70 hro_3b80 hro_3b90 hro_3ba0 hro_zetas
    hsym_mc hven0 hven1 hven2 hsp0_al hcap hesLen hekLen hx8 hx0 hx1
    fun rb7 hsp_va hsp_al hsp7 hx19_7 hx24_7 => ?_
  set spCS := rb0.sp - 128#64
  set sp := (spCS - 4096#64) - 0x770#64
  have hsp_va' : sp.toNat + 6128 ≤ 2 ^ 64 := hsp_va
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
  let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    bytesToPoly16 ((es.drop (512 * i)).take 512)
  let dot : Poly16 := (List.range 3).foldl
    (fun acc j =>
      let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
      Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
    (Array.replicate 256 0#16)
  have hdot_sz : dot.size = 256 := by
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    dsimp only [dot]; rw [hr3]; simp
  let s1 : Poly16 := (neonInvNttStage16 2 127 true dot).1
  let s2 : Poly16 := (neonInvNttStage16 4 63 false s1).1
  have hva_b70 : (sp + 0xb70#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0xb70 (by decide)]; omega
  have hd0_split : ptsToUninit sp 0xd0 =
      (ptsToUninit sp 0x60 ∗ ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7)) := by
    rw [show (0xd0 : Nat) = 0x60 + 16 * 7 from rfl, ptsToUninit_add (by decide)]
  have hb70_in := pairSlots16_to_st0 sp s2
  refine with_codeAtom hcode (hk := ?_)
  sep_rw [hd0_split]
  sep_rw [hb70_in]
  refine Reaches.mono_pre
    (by invntt_frame :
      _ ⊢ CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb7 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7) ∗
        natVecSlotsFrom sp (st0 s2) 0xb70 0 32 ∗
        (ctx ∗ StackBelow sp (cap - 6128) ∗ calleeSaveFrame spCS rb0 ∗
         ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
         ptsToUninit sp 0x60 ∗
         ptsTo (sp + 0xd0#64) .full es ∗
         ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
         ptsTo (sp + 0x970#64) .full (poly16ToBytes ((decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·))) ∗
         ptsToUninit (sp + 0xd70#64) 512 ∗
         ptsToUninit (sp + 0xf70#64) 2048 ∗ R)) ?_
  refine step_encaps2_p8 hsp7 hsp_al fun rb8 hsp8 hx0_8 hx1_8 hx2_8 hx19_8 hx20_8 hx24_8 hx25_8 hx26_8 hx27_8 => ?_
  have hb70_out := stOut_slots_to_ptsTo sp hdot_sz hva_b70
  dsimp only at hb70_out
  sep_rw [hb70_out]
  have hrb8_eq : { rb8 with sp := sp, x0 := sp + 0xd70#64, x1 := sp + 0xb70#64, x2 := 512#64 } = rb8 := by
    cases rb8; subst hsp8 hx0_8 hx1_8 hx2_8; rfl
  rw [← hrb8_eq]
  have hmc3 := AbiCallOk.mono_ctx hmc_code
    (memcpy_uninit_sym_ok (onExit := onExit) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) hsym_mc)
  have hlen_inv : (poly16ToBytes (neonInvNttMontgomery16 dot)).length = 512 := poly16ToBytes_length _
  sym_call hmc3
  repeat refine Reaches.mono_pre drop_code ?_
  apply bind_regs2; intro rb9 hrb9
  have hb70_free : ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ⊢
      AtomSep.bupd (ptsToUninit (sp + 0xb70#64) 512) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_; rw [hlen_inv]; exact Entails.rfl
  refine AtomSep.Reaches.bupd_left
    (Q := ptsToUninit (sp + 0xb70#64) 512 ∗
      (ctx ∗ regsOwn rb9 ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
       ptsToUninit sp 0x60 ∗
       ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
       ptsToUninit (sp + 0x70#64) 0x40 ∗
       ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
       ptsToUninit (sp + 0xc0#64) 16 ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsTo (sp + 0x970#64) .full (poly16ToBytes ((decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·))) ∗
       ptsTo (sp + 0xd70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ∗
       ptsToUninit (sp + 0xf70#64) 2048 ∗ R)) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hb70_free) (AtomSep.bupd_frame_r _ _))
    sep_cancel
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rb9 hsp_va hsp_al (by subst hrb9; rfl) (by subst hrb9; dsimp only; exact hx19_8.trans hx19_7)
      (by subst hrb9; dsimp only; exact hx20_8)
      (by subst hrb9; dsimp only; exact ⟨hx24_8.trans hx24_7.1, hx25_8.trans hx24_7.2.1, hx26_8.trans hx24_7.2.2.1, hx27_8.trans hx24_7.2.2.2⟩))

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB
