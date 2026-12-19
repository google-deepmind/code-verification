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
# Kyber-1024 `encapsulate` `u` Unrolled `InvNTT` (`len = 8..128 + Barrett`) (`Ntt1024InvU0`)

Proves the 1,393-instruction relocation-free unrolled `invert_ntt_montgomery` block
(`kyberEncapsNeonAtom +0x6c94..+0x8258`) via `AutoFastNttStepper` for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU0

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches MachineRegs regsOwn ptsTo ptsToU128 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len uninitSlots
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

/-- GPRs preserved across `kyberEncapsNeonAtom +0x6c94..+0x8258`. -/
@[expose] def EncUUnrolledRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧
  rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp

theorem EncUUnrolledRegsPreserved_refl (rb : MachineRegs) : EncUUnrolledRegsPreserved rb rb := by
  simp [EncUUnrolledRegsPreserved]

theorem EncUUnrolledRegsPreserved_trans {a b c : MachineRegs}
    (h1 : EncUUnrolledRegsPreserved a b) (h2 : EncUUnrolledRegsPreserved b c) : EncUUnrolledRegsPreserved a c := by
  simp only [EncUUnrolledRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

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
    uninitSlots sp 0x810 16 25 = ptsToUninit (sp + 0x810#64) 0x190 := by
  rw [show (0x190 : Nat) = 16 * 25 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x810 25 (by decide)]
  rfl

set_option maxRecDepth 8192 in
private def u0s0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x6c94 0x304
set_option maxRecDepth 8192 in
private def u0s1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x6f98 0x39c
set_option maxRecDepth 8192 in
private def u0s2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x7334 0x3c0
set_option maxRecDepth 8192 in
private def u0s3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x76f4 0x2e8
set_option maxRecDepth 8192 in
private def u0s4 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x79dc 0x2e4
set_option maxRecDepth 8192 in
private def u0s5 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x7cc0 0x2d4
set_option maxRecDepth 8192 in
private def u0s6 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x7f94 0x148
set_option maxRecDepth 8192 in
private def u0s7 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x80dc 0x17c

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

private theorem u0_norel_win :
    kyberEncapsNeonAtom.relocs.all (fun r => decide (r.offset < 0x6c94 ∨ 0x8258 ≤ r.offset)) = true := by
  decide

private theorem u0_norel {start len : Nat}
    (hge : 0x6c94 ≤ start := by decide) (hle : start + len ≤ 0x8258 := by decide) :
    kyberEncapsNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp u0_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

set_option maxRecDepth 8000 in
private theorem u0_all_slices :
    u0s0 = (kyberEncapsNeonAtom.bytes.drop 0x6c94).take 0x304 ∧
    u0s1 = (kyberEncapsNeonAtom.bytes.drop 0x6f98).take 0x39c ∧
    u0s2 = (kyberEncapsNeonAtom.bytes.drop 0x7334).take 0x3c0 ∧
    u0s3 = (kyberEncapsNeonAtom.bytes.drop 0x76f4).take 0x2e8 ∧
    u0s4 = (kyberEncapsNeonAtom.bytes.drop 0x79dc).take 0x2e4 ∧
    u0s5 = (kyberEncapsNeonAtom.bytes.drop 0x7cc0).take 0x2d4 ∧
    u0s6 = (kyberEncapsNeonAtom.bytes.drop 0x7f94).take 0x148 ∧
    u0s7 = (kyberEncapsNeonAtom.bytes.drop 0x80dc).take 0x17c := by
  have hm : fastMatchAll [u0s0, u0s1, u0s2, u0s3, u0s4, u0s5, u0s6, u0s7]
      (AtomSep.Process.fastDropBytes 0x6c94 kyberEncapsNeonAtom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      kyberEncapsNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (kyberEncapsNeonAtom.bytes.drop off).take len ∧
      kyberEncapsNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x304) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x39c) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0x3c0) rfl
  obtain ⟨h3, r3⟩ := step r2 (len := 0x2e8) rfl
  obtain ⟨h4, r4⟩ := step r3 (len := 0x2e4) rfl
  obtain ⟨h5, r5⟩ := step r4 (len := 0x2d4) rfl
  obtain ⟨h6, r6⟩ := step r5 (len := 0x148) rfl
  obtain ⟨h7, _⟩ := step r6 (len := 0x17c) rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem cal_u0s0 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4100 u0s0) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4100) (start := 0x6c94) (len := 0x304) u0_all_slices.1 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel
private theorem cal_u0s1 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4101 u0s1) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x6f98#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4101) (start := 0x6f98) (len := 0x39c) u0_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel
private theorem cal_u0s2 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4102 u0s2) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x7334#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4102) (start := 0x7334) (len := 0x3c0) u0_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel
private theorem cal_u0s3 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4103 u0s3) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x76f4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4103) (start := 0x76f4) (len := 0x2e8) u0_all_slices.2.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel
private theorem cal_u0s4 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4104 u0s4) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x79dc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4104) (start := 0x79dc) (len := 0x2e4) u0_all_slices.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel
private theorem cal_u0s5 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4105 u0s5) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x7cc0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4105) (start := 0x7cc0) (len := 0x2d4) u0_all_slices.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel
private theorem cal_u0s6 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4106 u0s6) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x7f94#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4106) (start := 0x7f94) (len := 0x148) u0_all_slices.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel
private theorem cal_u0s7 (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded (subAtom 4107 u0s7) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x80dc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 4107) (start := 0x80dc) (len := 0x17c) u0_all_slices.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by rw [kyberEncapsNeonAtom_bytes_len]; omega) u0_norel

attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
/-- `Poly16` bridge for `kyberEncapsNeonAtom +0x6c94..+0x8258` taking the
    `len = 2, 4` output polynomial and producing `neonInvNttMontgomery16 dot`. -/
theorem encUUnrolled_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (dot : Poly16) (hdot : dot.size = 256)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = uBase)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb', EncUUnrolledRegsPreserved rb rb' →
      rb'.x3 = 16#64 →
      rb'.x9 = rb.x11 →
      rb'.x15 = rb.x12 →
      rb'.simd.v0 = rb.simd.v0 →
      rb'.simd.v11 = dup8x16 1024#16 →
      rb'.simd.v16 = dup8x16 3329#16 →
      rb'.simd.v17 = dup8x16 20159#16 →
      rb'.simd.v23 = dup8x16 62207#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8258#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots uBase .full (neonInvNttMontgomery16 dot) ∗
          ptsToU128 (rb.sp + 0x7f0#64) .full rb.simd.v2 ∗ uninitSlots rb.sp 0x810 16 25 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots uBase .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        ptsToUninit (rb.sp + 0x7f0#64) 16 ∗ uninitSlots rb.sp 0x810 16 25 ∗ R) post := by
  set p2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 with hp2
  rw [polyVecSlots_eq_st0_slots uBase p2, uninitSlots_eq_ptsToUninit rb.sp]
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ ptsToUninit (rb.sp + BitVec.ofNat 64 (16 * 127)) (16 * 1) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 rb.sp 127 1 (by decide) fun f7f0 => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ ptsToUninit (rb.sp + BitVec.ofNat 64 (16 * 129)) (16 * 25) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 rb.sp 129 25 (by decide) fun fSc => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ _) ?_
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx24 hv11 hv16 hv17 ⊢
  subst x24 hv11 hv16 hv17
  apply with_sub_front (cal_u0s0 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4100 u0s0 0x6c94#64]
  fast_invntt_steps to 0x304
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4100 u0s0 0x6c94#64 0x304#64 0x6f98#64 rfl]
  apply with_sub_front (cal_u0s1 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4101 u0s1 0x6f98#64]
  fast_invntt_steps to 0x39c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4101 u0s1 0x6f98#64 0x39c#64 0x7334#64 rfl]
  apply with_sub_front (cal_u0s2 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4102 u0s2 0x7334#64]
  fast_invntt_steps to 0x3c0
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4102 u0s2 0x7334#64 0x3c0#64 0x76f4#64 rfl]
  apply with_sub_front (cal_u0s3 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4103 u0s3 0x76f4#64]
  fast_invntt_steps to 0x2e8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4103 u0s3 0x76f4#64 0x2e8#64 0x79dc#64 rfl]
  apply with_sub_front (cal_u0s4 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4104 u0s4 0x79dc#64]
  fast_invntt_steps to 0x2e4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4104 u0s4 0x79dc#64 0x2e4#64 0x7cc0#64 rfl]
  apply with_sub_front (cal_u0s5 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4105 u0s5 0x7cc0#64]
  fast_invntt_steps to 0x2d4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4105 u0s5 0x7cc0#64 0x2d4#64 0x7f94#64 rfl]
  apply with_sub_front (cal_u0s6 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4106 u0s6 0x7f94#64]
  fast_invntt_steps to 0x148
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4106 u0s6 0x7f94#64 0x148#64 0x80dc#64 rfl]
  apply with_sub_front (cal_u0s7 pl); conv => arg 2; rw [sub_pc_enter_gen kyberEncapsNeonAtom pl 4107 u0s7 0x80dc#64]
  fast_invntt_steps to 0x17c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberEncapsNeonAtom pl 4107 u0s7 0x80dc#64 0x17c#64 0x8258#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range spR 0x810 0x9a0
  have hfold_u : natVecSlotsFrom uBase (stOut p2) 0 0 32 =
      polyVecSlots uBase .full (neonInvNttMontgomery16 dot) :=
    stOut_slots_eq_polyVecSlots uBase hdot hp2
  dsimp only [natVecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_u
  simp only [AtomSep.sepConj_emp] at hfold_u
  refine Reaches.mono_pre ?_
    (hnext rb'
      (by subst hrb'; dsimp only [EncUUnrolledRegsPreserved]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [← hfold_u, uninitSlots_eq_ptsToUninit spR]
  dsimp only [ptsToU128]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU0
