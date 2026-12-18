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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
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
# Kyber-1024 `decapsulate` `u` Unrolled `InvNTT` (`len = 8..128 + Barrett`) (`Ntt1024InvU1`)

Proves the 1,390-instruction relocation-free unrolled `invert_ntt_montgomery` block
(`kyberDecapsNeonAtom +0xa604..+0xbbbc`) via `AutoFastNttStepper` for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches MachineRegs regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyPairRange polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 stOut polyVec128_eq_st0 stOut_eq_inv_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (uninitSlots16 ptsToUninit_eq_uninitSlots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

/-- GPRs preserved across `kyberDecapsNeonAtom +0xa604..+0xbbbc`. -/
@[expose] def DecUUnrolledRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧
  rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧
  rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
  rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp

theorem DecUUnrolledRegsPreserved_refl (rb : MachineRegs) : DecUUnrolledRegsPreserved rb rb := by
  simp [DecUUnrolledRegsPreserved]

theorem DecUUnrolledRegsPreserved_trans {a b c : MachineRegs}
    (h1 : DecUUnrolledRegsPreserved a b) (h2 : DecUUnrolledRegsPreserved b c) : DecUUnrolledRegsPreserved a c := by
  simp only [DecUUnrolledRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (f k)) ∗
    natVecSlotsFrom base f (startOff + 16) (k + 1) n

private theorem natVecSlotsFrom_eq_polyVecSlots (base : BitVec 64) (f : Nat → BitVec 128) (p : Poly16)
    (hf : ∀ k (hk : k < 32), f k = PolyVec128 p ⟨k, hk⟩) :
    natVecSlotsFrom base f 0 0 32 = polyVecSlots base .full p := by
  have haux : ∀ i n, i + n ≤ 16 →
      natVecSlotsFrom base f (32 * i) (2 * i) (2 * n) = polyPairRange base .full p i n := by
    intro i n hin
    induction n generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      dsimp only [polyPairRange, natVecSlotsFrom]
      have h1 : 32 * i + 16 + 16 = 32 * (i + 1) := by omega
      have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
      rw [h1, h2, ih (i + 1) (by omega)]
      have hlt0 : 2 * i < 32 := by omega
      have hlt1 : 2 * i + 1 < 32 := by omega
      have hf0 : (⟨(2 * i) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * i, hlt0⟩ := by
        ext; exact Nat.mod_eq_of_lt hlt0
      have hf1 : (⟨(2 * i + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * i + 1, hlt1⟩ := by
        ext; exact Nat.mod_eq_of_lt hlt1
      rw [hf0, hf1, hf (2 * i) hlt0, hf (2 * i + 1) hlt1]
      rfl
  exact haux 0 16 (by decide)

private theorem polyVecSlots_eq_st0_slots (base : BitVec 64) (p : Poly16) :
    polyVecSlots base .full p = natVecSlotsFrom base (st0 p) 0 0 32 :=
  (natVecSlotsFrom_eq_polyVecSlots base (st0 p) p fun k hk => (polyVec128_eq_st0 p k hk).symm).symm

private theorem stOut_slots_eq_polyVecSlots (base : BitVec 64) {dot p2 : Poly16}
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) :
    natVecSlotsFrom base (stOut p2) 0 0 32 =
      polyVecSlots base .full (neonInvNttMontgomery16 dot) :=
  natVecSlotsFrom_eq_polyVecSlots base (stOut p2) (neonInvNttMontgomery16 dot) fun k hk => by
    rw [hp2]; exact stOut_eq_inv_polyVec128 hdot k hk

private theorem uninitSlots_eq_ptsToUninit (sp : BitVec 64) :
    uninitSlots sp 0x870 16 25 = ptsToUninit (sp + 0x870#64) 0x190 := by
  rw [show (0x190 : Nat) = 16 * 25 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x870 25 (by decide)]
  rfl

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

private def u1Seg0Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xa604 0x0400
private def u1Seg1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xaa04 0x0400
private def u1Seg2Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xae04 0x0400
private def u1Seg3Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xb204 0x0400
private def u1Seg4Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xb604 0x02f4
private def u1Seg5Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xb8f8 0x02c4

private theorem u1_norel_win :
    kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < 0xa604 ∨ 0xbbbc ≤ r.offset)) = true := by
  decide

private theorem u1_norel {start len : Nat}
    (hge : 0xa604 ≤ start := by decide) (hle : start + len ≤ 0xbbbc := by decide) :
    kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp u1_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem u1_all_slices :
    u1Seg0Bytes = (kyberDecapsNeonAtom.bytes.drop 0xa604).take 0x0400 ∧
    u1Seg1Bytes = (kyberDecapsNeonAtom.bytes.drop 0xaa04).take 0x0400 ∧
    u1Seg2Bytes = (kyberDecapsNeonAtom.bytes.drop 0xae04).take 0x0400 ∧
    u1Seg3Bytes = (kyberDecapsNeonAtom.bytes.drop 0xb204).take 0x0400 ∧
    u1Seg4Bytes = (kyberDecapsNeonAtom.bytes.drop 0xb604).take 0x02f4 ∧
    u1Seg5Bytes = (kyberDecapsNeonAtom.bytes.drop 0xb8f8).take 0x02c4 := by
  have hm : fastMatchAll [u1Seg0Bytes, u1Seg1Bytes, u1Seg2Bytes, u1Seg3Bytes, u1Seg4Bytes, u1Seg5Bytes]
      (AtomSep.Process.fastDropBytes 0xa604 kyberDecapsNeonAtom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      kyberDecapsNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (kyberDecapsNeonAtom.bytes.drop off).take len ∧
      kyberDecapsNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x0400) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x0400) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0x0400) rfl
  obtain ⟨h3, r3⟩ := step r2 (len := 0x0400) rfl
  obtain ⟨h4, r4⟩ := step r3 (len := 0x02f4) rfl
  obtain ⟨h5, _⟩ := step r4 (len := 0x02c4) rfl
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem cal_u1Seg0 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4110 u1Seg0Bytes) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4110) (start := 0xa604) (len := 0x0400) u1_all_slices.1 (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) u1_norel
private theorem cal_u1Seg1 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4111 u1Seg1Bytes) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xaa04#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4111) (start := 0xaa04) (len := 0x0400) u1_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) u1_norel
private theorem cal_u1Seg2 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4112 u1Seg2Bytes) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xae04#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4112) (start := 0xae04) (len := 0x0400) u1_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) u1_norel
private theorem cal_u1Seg3 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4113 u1Seg3Bytes) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xb204#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4113) (start := 0xb204) (len := 0x0400) u1_all_slices.2.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) u1_norel
private theorem cal_u1Seg4 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4114 u1Seg4Bytes) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xb604#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4114) (start := 0xb604) (len := 0x02f4) u1_all_slices.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) u1_norel
private theorem cal_u1Seg5 (pl : LinkPlacement) : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4115 u1Seg5Bytes) (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xb8f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4115) (start := 0xb8f8) (len := 0x02c4) u1_all_slices.2.2.2.2.2 (by decide) (by decide) (by decide) (by rw [kyberDecapsNeonAtom_bytes_len]; omega) u1_norel

attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
/-- `Poly16` bridge for `kyberDecapsNeonAtom +0xa604..+0xbbbc` taking the
    `len = 2, 4` output polynomial and producing `neonInvNttMontgomery16 dot`. -/
theorem decUUnrolled_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (dot : Poly16) (hdot : dot.size = 256)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx30 : rb.x30 = uBase)
    (hw25 : rb.x25.truncate 16 = 0xfd0a#16)
    (hw26 : rb.x26.truncate 16 = 0x7b0a#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb', DecUUnrolledRegsPreserved rb rb' →
      rb'.x1 = 16#64 →
      rb'.x9 = rb.x11 →
      rb'.x15 = rb.x13 →
      rb'.simd.v0 = rb.simd.v0 →
      rb'.simd.v11 = dup8x16 1024#16 →
      rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 →
      rb'.simd.v23 = dup8x16 62207#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbbbc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots uBase .full (neonInvNttMontgomery16 dot) ∗
          uninitSlots rb.sp 0x870 16 25 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots uBase .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        uninitSlots rb.sp 0x870 16 25 ∗ R) post := by
  set p2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 with hp2
  rw [polyVecSlots_eq_st0_slots uBase p2, uninitSlots_eq_ptsToUninit rb.sp]
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ ptsToUninit (rb.sp + BitVec.ofNat 64 (16 * 135)) (16 * 25) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 rb.sp 135 25 (by decide) fun fSc => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ _) ?_
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx30 hw25 hw26 hv11 hv16 hv17 ⊢
  subst x30 hv11 hv16 hv17
  apply with_sub_front (cal_u1Seg0 pl)
  conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 4110 u1Seg0Bytes 0xa604#64]
  fast_invntt_steps to 0x400
  apply drop_sub_front
  conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 4110 u1Seg0Bytes 0xa604#64 0x400#64 0xaa04#64 rfl]
  apply with_sub_front (cal_u1Seg1 pl)
  conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 4111 u1Seg1Bytes 0xaa04#64]
  fast_invntt_steps to 0x400
  apply drop_sub_front
  conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 4111 u1Seg1Bytes 0xaa04#64 0x400#64 0xae04#64 rfl]
  apply with_sub_front (cal_u1Seg2 pl)
  conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 4112 u1Seg2Bytes 0xae04#64]
  fast_invntt_steps to 0x400
  apply drop_sub_front
  conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 4112 u1Seg2Bytes 0xae04#64 0x400#64 0xb204#64 rfl]
  apply with_sub_front (cal_u1Seg3 pl)
  conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 4113 u1Seg3Bytes 0xb204#64]
  fast_invntt_steps to 0x400
  apply drop_sub_front
  conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 4113 u1Seg3Bytes 0xb204#64 0x400#64 0xb604#64 rfl]
  apply with_sub_front (cal_u1Seg4 pl)
  conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 4114 u1Seg4Bytes 0xb604#64]
  fast_invntt_steps to 0x2f4
  apply drop_sub_front
  conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 4114 u1Seg4Bytes 0xb604#64 0x2f4#64 0xb8f8#64 rfl]
  rw [hw25, hw26]; invntt_fold
  apply with_sub_front (cal_u1Seg5 pl)
  conv => arg 2; rw [sub_pc_enter_gen kyberDecapsNeonAtom pl 4115 u1Seg5Bytes 0xb8f8#64]
  fast_invntt_steps to 0x2c4
  apply drop_sub_front
  conv => arg 2; rw [sub_pc_adv_gen kyberDecapsNeonAtom pl 4115 u1Seg5Bytes 0xb8f8#64 0x2c4#64 0xbbbc#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range spR 0x870 0xa00
  have hfold_u : natVecSlotsFrom uBase (stOut p2) 0 0 32 =
      polyVecSlots uBase .full (neonInvNttMontgomery16 dot) :=
    stOut_slots_eq_polyVecSlots uBase hdot hp2
  dsimp only [natVecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_u
  simp only [AtomSep.sepConj_emp] at hfold_u
  refine Reaches.mono_pre ?_
    (hnext rb'
      (by subst hrb'; dsimp only [DecUUnrolledRegsPreserved]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [← hfold_u, uninitSlots_eq_ptsToUninit spR]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1
