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
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# `encapsulate1_serialized` Phase 4c: Unrolled Stages 3–7 NEON `InvNTT` (`Encaps1InvNtt37`)

Steps the `1,392`-instruction unrolled 5-stage NEON `InvNTT` block (`+0x60e8 .. +0x76a8`) across
8 relocation-free sub-atoms via `AutoFastNttStepper` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser polySlots128 vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 stOut polyVec128_eq_st0 stOut_eq_inv_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front pull_uninit4
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  swap_raw_front sub_pc_adv_gen sub_pc_enter_gen
)

export LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (bind_regs2)

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (f k)) ∗
    natVecSlotsFrom base f (startOff + 16) (k + 1) n

attribute [local irreducible] PolyVec128 neonInvNttMontgomery16 neonInvNttStage16

private theorem polySlots128_eq_st0_slots (base : BitVec 64) (p : Poly16) :
    polySlots128 base .full (PolyVec128 p) = natVecSlotsFrom base (st0 p) 0 0 32 := by
  have haux : ∀ off k n, k + n ≤ 32 →
      vecSlotsFrom base .full (PolyVec128 p) off k n = natVecSlotsFrom base (st0 p) off k n := by
    intro off k n hkn
    induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vecSlotsFrom, natVecSlotsFrom]
      rw [ih (off + 16) (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, polyVec128_eq_st0 p k hk]
  exact haux 0 0 32 (by decide)

private theorem stOut_slots_eq_polySlots128 (base : BitVec 64) {dot p2 : Poly16}
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) :
    natVecSlotsFrom base (stOut p2) 0 0 32 =
      polySlots128 base .full (PolyVec128 (neonInvNttMontgomery16 dot)) := by
  subst hp2
  have haux : ∀ off k n, k + n ≤ 32 →
      natVecSlotsFrom base (stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) off k n =
        vecSlotsFrom base .full (PolyVec128 (neonInvNttMontgomery16 dot)) off k n := by
    intro off k n hkn
    induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [natVecSlotsFrom, vecSlotsFrom]
      rw [ih (off + 16) (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, stOut_eq_inv_polyVec128 hdot k hk]
  exact haux 0 0 32 (by decide)

/-- Preserved GPRs across `p4Inv37Bytes` (`+0x60e8 .. +0x76a8`). -/
@[expose] def Inv37Preserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x21 = rb.x21 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 ∧ rb'.x29 = rb.x29 ∧
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.simd.v0 = rb.simd.v0

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private noncomputable def fastMatchAll : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAll ss rem

private theorem fastMatchAll_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAll ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAll at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAll_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem inv37_norel_win :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < 0x60e8 ∨ 0x76a8 ≤ r.offset)) = true := by
  decide

private theorem inv37_norel {start : Nat}
    (hge : 0x60e8 ≤ start := by decide) (hle : start + 0x2b8 ≤ 0x76a8 := by decide) :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < start ∨ start + 0x2b8 ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp inv37_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

set_option maxRecDepth 8192 in
private def inv37s0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x60e8 0x2b8
set_option maxRecDepth 8192 in
private def inv37s1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x63a0 0x2b8
set_option maxRecDepth 8192 in
private def inv37s2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6658 0x2b8
set_option maxRecDepth 8192 in
private def inv37s3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6910 0x2b8
set_option maxRecDepth 8192 in
private def inv37s4 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6bc8 0x2b8
set_option maxRecDepth 8192 in
private def inv37s5 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6e80 0x2b8
set_option maxRecDepth 8192 in
private def inv37s6 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7138 0x2b8
set_option maxRecDepth 8192 in
private def inv37s7 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x73f0 0x2b8

private theorem inv37_all_slices :
    inv37s0 = (encapsulate1SerializedAtom.bytes.drop 0x60e8).take 0x2b8 ∧
    inv37s1 = (encapsulate1SerializedAtom.bytes.drop 0x63a0).take 0x2b8 ∧
    inv37s2 = (encapsulate1SerializedAtom.bytes.drop 0x6658).take 0x2b8 ∧
    inv37s3 = (encapsulate1SerializedAtom.bytes.drop 0x6910).take 0x2b8 ∧
    inv37s4 = (encapsulate1SerializedAtom.bytes.drop 0x6bc8).take 0x2b8 ∧
    inv37s5 = (encapsulate1SerializedAtom.bytes.drop 0x6e80).take 0x2b8 ∧
    inv37s6 = (encapsulate1SerializedAtom.bytes.drop 0x7138).take 0x2b8 ∧
    inv37s7 = (encapsulate1SerializedAtom.bytes.drop 0x73f0).take 0x2b8 := by
  have hm : fastMatchAll [inv37s0, inv37s1, inv37s2, inv37s3, inv37s4, inv37s5, inv37s6, inv37s7]
      (AtomSep.Process.fastDropBytes 0x60e8 encapsulate1SerializedAtom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off : Nat},
      encapsulate1SerializedAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = 0x2b8 →
      s = (encapsulate1SerializedAtom.bytes.drop off).take 0x2b8 ∧
      encapsulate1SerializedAtom.bytes.drop (off + 0x2b8) = rest := by
    intro s rest off h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail rfl
  obtain ⟨h1, r1⟩ := step r0 rfl
  obtain ⟨h2, r2⟩ := step r1 rfl
  obtain ⟨h3, r3⟩ := step r2 rfl
  obtain ⟨h4, r4⟩ := step r3 rfl
  obtain ⟨h5, r5⟩ := step r4 rfl
  obtain ⟨h6, r6⟩ := step r5 rfl
  obtain ⟨h7, _⟩ := step r6 rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem cal_inv37s0 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 270 inv37s0) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 270) (start := 0x60e8) (len := 0x2b8) inv37_all_slices.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)
private theorem cal_inv37s1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 271 inv37s1) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x63a0#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 271) (start := 0x63a0) (len := 0x2b8) inv37_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)
private theorem cal_inv37s2 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 272 inv37s2) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6658#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 272) (start := 0x6658) (len := 0x2b8) inv37_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)
private theorem cal_inv37s3 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 273 inv37s3) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6910#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 273) (start := 0x6910) (len := 0x2b8) inv37_all_slices.2.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)
private theorem cal_inv37s4 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 274 inv37s4) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6bc8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 274) (start := 0x6bc8) (len := 0x2b8) inv37_all_slices.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)
private theorem cal_inv37s5 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 275 inv37s5) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6e80#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 275) (start := 0x6e80) (len := 0x2b8) inv37_all_slices.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)
private theorem cal_inv37s6 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 276 inv37s6) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x7138#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 276) (start := 0x7138) (len := 0x2b8) inv37_all_slices.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)
private theorem cal_inv37s7 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 277 inv37s7) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x73f0#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 277) (start := 0x73f0) (len := 0x2b8) inv37_all_slices.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) inv37_norel)

attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Steps the unrolled 5-stage NEON `InvNTT` block `p4Inv37Bytes` (`+0x60e8 .. +0x76a8`, `1,392` insns). -/
theorem step_p4_invntt_37 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr : BitVec 64} {rb : MachineRegs} {dot p2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx7 : rb.x7 = uAddr)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1)
    (hcont : ∀ rb' : MachineRegs, Inv37Preserved rb rb' →
      rb'.x7 = 16#64 → rb'.x10 = rb.x11 → rb'.x15 = rb.x12 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 0xd01#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          polySlots128 uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)) ∗
          ptsToUninit (sp + 0x720#64) 0x190 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ polySlots128 uAddr .full (PolyVec128 p2) ∗
        ptsToUninit (sp + 0x720#64) 0x190 ∗ R) post := by
  rw [pull_uninit4,
      show sp + 0x720#64 = sp + BitVec.ofNat 64 (16 * 114) from rfl,
      show (0x190 : Nat) = 16 * 25 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 114 25 (by decide) fun fScratch => ?_
  rw [swap_raw_front, polySlots128_eq_st0_slots uAddr p2]
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx7 hv11 hv16 hv17
  subst spR x7 hv11 hv16 hv17
  apply with_sub_front (cal_inv37s0 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 270 inv37s0 0x60e8#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 270 inv37s0 0x60e8#64 0x2b8#64 0x63a0#64 rfl]
  apply with_sub_front (cal_inv37s1 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 271 inv37s1 0x63a0#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 271 inv37s1 0x63a0#64 0x2b8#64 0x6658#64 rfl]
  apply with_sub_front (cal_inv37s2 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 272 inv37s2 0x6658#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 272 inv37s2 0x6658#64 0x2b8#64 0x6910#64 rfl]
  apply with_sub_front (cal_inv37s3 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 273 inv37s3 0x6910#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 273 inv37s3 0x6910#64 0x2b8#64 0x6bc8#64 rfl]
  apply with_sub_front (cal_inv37s4 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 274 inv37s4 0x6bc8#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 274 inv37s4 0x6bc8#64 0x2b8#64 0x6e80#64 rfl]
  apply with_sub_front (cal_inv37s5 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 275 inv37s5 0x6e80#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 275 inv37s5 0x6e80#64 0x2b8#64 0x7138#64 rfl]
  apply with_sub_front (cal_inv37s6 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 276 inv37s6 0x7138#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 276 inv37s6 0x7138#64 0x2b8#64 0x73f0#64 rfl]
  apply with_sub_front (cal_inv37s7 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 277 inv37s7 0x73f0#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 277 inv37s7 0x73f0#64 0x2b8#64 0x76a8#64 rfl]
  sponge_free_range sp 0x720 0x8b0
  have hfold_u : natVecSlotsFrom uAddr (stOut p2) 0 0 32 =
      polySlots128 uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)) :=
    stOut_slots_eq_polySlots128 uAddr hdot hp2
  dsimp only [natVecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_u
  simp only [AtomSep.sepConj_emp] at hfold_u
  have hswap_free : ∀ {f c r rest : SepProp}, (f ∗ c ∗ r ∗ rest) = (c ∗ r ∗ f ∗ rest) := fun {_ _ _ _} => swap_raw_front
  rw [hswap_free]
  apply bind_regs2; intro rb' hrb'
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [Inv37Preserved]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  simp only [AtomSep.emp_sepConj]
  rw [← hfold_u]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37
