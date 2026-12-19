/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# 4-Row `u' = NTT⁻¹(Âᵀ ∘ r̂') + e₁` Loop (`+0xa1dc .. +0xbc58`) (`KyberDecapsUV0`)

Chains `Ntt1024Dot.kyber_decaps_dot_u_full_ok` (`+0xa1dc..+0xa528`),
`Ntt1024InvLoopsDecU.decUL2_spec` (`+0xa538..+0xa5a0`), `Ntt1024InvLoopsDecU.decUL4_spec`
(`+0xa5ac..+0xa604`), and `Ntt1024InvU.decUInvNttPost_spec` (`+0xa604..+0xbc3c`) across rows
`0..3`, establishing `u0..u3` at `spF + 0x7770 .. 0x7f70` while preserving the hoisted SIMD
`tbl` index spills at `spF + 0x90` and `spF + 0xa0` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp regsOwn ptsTo ptsToU128 ptsToUninit subPState
  bv64_aligned16_iff_mod16 sepConj_mono_left sepConj_elim_right
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded relocSiteAt step_atom_pure_noReloc
)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyInvNtt vecDotNtt bytesToPoly16
  neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom zetaAtom kyberDecapsNeonAtom_bytes_len subAtom
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots
  poly16Bytes_bytesToPoly16 neonInvNttStage16_size uPostPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot (DotDecUPost)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU (
  InvDecUL2RegsPreserved InvDecUL4RegsPreserved decUL2_spec decUL4_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU (decUInvNttPost_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE (DecapsULoopInitRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot (kyber_decaps_dot_u_full_ok)

/-! ## 1. Persistent Context & Bounds Helpers -/

private def uCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl

private theorem ctx_decNeon (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

private theorem ctx_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl := by
  have hro : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  exact hro.trans (by dsimp only [KyberDecapsRodataCtx]; sep_cancel)

section ExtractCtx
attribute [local irreducible]
  Kyber1024LoadedCtx CodeAtomLoaded RODataAtomLoaded

private theorem extract_u_ctx (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ uCodeCtx pl ∗ Kyber1024LoadedCtx pl := by
  refine Entails.trans (AtomSep.extract_pers (ctx_decNeon pl)) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.extract_pers (ctx_zeta pl))) ?_
  dsimp only [uCodeCtx]; exact Entails.of_eq (by sep_perm)
end ExtractCtx

private theorem drop_u_ctx (pl : LinkPlacement) (Q : SepProp) : uCodeCtx pl ∗ Q ⊢ Q := by
  dsimp only [uCodeCtx]; exact sepConj_elim_right _ _

theorem polyBounded16_mono {b1 b2 : Int} {p : Poly16} (hle : b1 ≤ b2) (h : PolyBounded16 b1 p) :
    PolyBounded16 b2 p :=
  ⟨h.1, fun i hi => ⟨by have := (h.2 i hi).1; omega, by have := (h.2 i hi).2; omega⟩⟩

/-! ## 2. Per-Row Register Invariant & Small Glue Sub-Atoms -/

@[expose] def DecURowRegs (pl : LinkPlacement) (spF : BitVec 64) (row : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧ rb.x29 = spF + 0x8830#64 ∧ rb.x0 = 0x4ebf#64 ∧ rb.x1 = 0#64 ∧
  rb.x2 = spF + BitVec.ofNat 64 (0x10c0 + 0x800 * row) ∧ rb.x5 = pl.atomAddr zetaAtom.id + 134#64 ∧
  rb.x8 = BitVec.ofNat 64 (0x800 * (row + 1)) ∧ rb.x9 = spF + BitVec.ofNat 64 (0x10c0 + 0x800 * row) ∧
  rb.x10 = spF + BitVec.ofNat 64 (0x7780 + 0x200 * row) ∧
  rb.x11 = spF + BitVec.ofNat 64 (0x6f60 + 0x200 * row) ∧
  rb.x12 = BitVec.ofNat 64 (row + 1) ∧ rb.x13 = BitVec.ofNat 64 (0x10 + 0x200 * row) ∧
  rb.x14 = spF + 0x6750#64 ∧ rb.x16 = 0xf301#64 ∧ rb.x17 = 0x0d01#64 ∧
  rb.x18 = spF + 0x38e0#64 ∧ rb.x19 = spF + 0x30c0#64 ∧ rb.x20 = spF + 0x7770#64 ∧
  rb.x25 = 0xfd0a#64 ∧ rb.x26 = 0x7b0a#64 ∧ rb.x27 = 0x05a1#64 ∧ rb.x28 = 0xd8a1#64 ∧
  rb.x30 = spF + BitVec.ofNat 64 (0x7770 + 0x200 * row) ∧
  rb.simd.v0 = 0#128 ∧ rb.simd.v11 = dup8x16 1024#16 ∧
  rb.simd.v22 = 0x01000100050405040302030207060706#128 ∧ rb.simd.v23 = dup8x16 0xf2ff#16

private theorem decURowRegs_zero {pl : LinkPlacement} {spF : BitVec 64} {rb : MachineRegs}
    (h : DecapsULoopInitRegs pl spF rb) : DecURowRegs pl spF 0 rb := h

private def decUL2PrepAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5210 }
    align := 4
    bytes := lit_slice_bytes% kyberDecapsNeonAtom 0xa528 0x10
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xa528 0x10 }

private theorem decUL2PrepAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decUL2PrepAtom 0xa528 = true := by decide +kernel

private theorem step_dec_u_l2_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa538#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       regsOwn { rb with x1 := pl.atomAddr zetaAtom.id, x9 := rb.x10, x15 := 248#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa528#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ R) post := by
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decUL2PrepAtom.id 0xa528
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0xa528#64 =
      plSub.atomAddr decUL2PrepAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢ CodeAtomLoaded decUL2PrepAtom plSub :=
    codeAtomLoaded_subAtom decUL2PrepAtom_ok
  rw [hpc_in]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl).trans hsub)) ?_
  ntt768_chunk_steps to 0x10
  refine bind_regs_code fun rb' hrb' => ?_
  have hpc_out : plSub.atomAddr decUL2PrepAtom.id + 0x10#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0xa538#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  have hrb_eq : rb' = { rb with x1 := pl.atomAddr zetaAtom.id, x9 := rb.x10, x15 := 248#64 } := by
    subst hrb'
    have hres : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
      shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id decUL2PrepAtom.id zetaAtom.id 0xa528
    dsimp only [zetaAtom, lanon_20fd3809e27370e8d94213001821c248_0Atom] at hres
    cases rb; rename_i simd; cases simd; dsimp only; rw [hres]; rfl
  rw [hpc_out, hrb_eq]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded decUL2PrepAtom plSub) _) ?_
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm)) hcont

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w := by rfl) :
    word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

@[expose] def decUL4PrepAtom : CodeAtom :=
  subAtom 5211 (lit_slice_bytes% kyberDecapsNeonAtom 0xa5a0 0x0c)

private theorem step_dec_u_l4_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa5ac#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       regsOwn { rb with
         x9 := rb.x10, x15 := 124#64,
         simd := { rb.simd with v2 := 0x01000100010001000302030203020302#128 } } ∗
       ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa5a0#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗ R) post := by
  refine reaches_enter_named_subAtom decUL4PrepAtom rfl (start := 0xa5a0) (len := 0x0c)
    kyberDecapsNeonAtom_bytes_len fast_slice_eq fun pl' hlink => ?_
  have hsp_b : ((spF &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 spF).mpr hsp_al
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp, _, _, simd⟩
  cases simd; dsimp only at hrsp ⊢; subst rsp
  mlkem_step; mlkem_step; mlkem_step
  exact reaches_exit_named_subAtom decUL4PrepAtom rfl hlink (endOff := 0xa5ac) (by decide) hcont

@[expose] def decURowEndAtom : CodeAtom :=
  subAtom 5212 (lit_slice_bytes% kyberDecapsNeonAtom 0xbc3c 0x18)

private theorem step_dec_u_row_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {spF : BitVec 64} (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hx8 : rb.x8 = BitVec.ofNat 64 (0x800 * (row + 1)))
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc54#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       regsOwn { rb with
         x2 := rb.x2 + 0x800#64, x10 := rb.x10 + 0x200#64,
         x11 := rb.x11 + 0x200#64, x13 := rb.x13 + 0x200#64,
         pstate := subPState (BitVec.ofNat 64 (0x800 * (row + 1))) 0x2000#64,
         simd := { rb.simd with v22 := 0x01000100050405040302030207060706#128 } } ∗
       ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc3c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗ R) post := by
  refine reaches_enter_named_subAtom decURowEndAtom rfl (start := 0xbc3c) (len := 0x18)
    kyberDecapsNeonAtom_bytes_len fast_slice_eq fun pl' hlink => ?_
  have hsp_b : ((spF &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 spF).mpr hsp_al
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp, _, _, simd⟩
  cases simd; dsimp only at hrsp hx8 ⊢; subst rsp; subst x8v
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hcont ⊢
    iterate 6 mlkem_step
    exact reaches_exit_named_subAtom decURowEndAtom rfl hlink (endOff := 0xbc54) (by decide) hcont

private theorem dec_wbc54 : word32OfBytesLE kyberDecapsNeonAtom.bytes 0xbc54 = 0x54ff2ba1#32 :=
  fast_word32_eq
private theorem dec_relbc54 : relocSiteAt kyberDecapsNeonAtom.relocs 0xbc54 = none := by decide +kernel

private theorem step_dec_u_bne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState (BitVec.ofNat 64 (0x800 * (row + 1))) 0x2000#64)
    (hnext : Reaches onExit
      (if row < 3 then pl.atomAddr kyberDecapsNeonAtom.id + 0xa1c8#64
       else pl.atomAddr kyberDecapsNeonAtom.id + 0xbc58#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc54#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc (atom := kyberDecapsNeonAtom) (off := 0xbc54)
    (inst := .bCond .NE (-0x1a8c#64))
    Entails.rfl (by decide) (kyberDecapsNeonAtom_bytes_len ▸ by decide)
    dec_relbc54 (by decide) (by rw [dec_wbc54]; rfl) rfl ?_
  rw [hpst]
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  · have hc : Arm64.ConditionHolds .NE (subPState 0x800#64 0x2000#64) = true := rfl
    rw [hc]; simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc54#64) + (-0x1a8c#64) =
        pl.atomAddr kyberDecapsNeonAtom.id + 0xa1c8#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 0x1000#64 0x2000#64) = true := rfl
    rw [hc]; simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc54#64) + (-0x1a8c#64) =
        pl.atomAddr kyberDecapsNeonAtom.id + 0xa1c8#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 0x1800#64 0x2000#64) = true := rfl
    rw [hc]; simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc54#64) + (-0x1a8c#64) =
        pl.atomAddr kyberDecapsNeonAtom.id + 0xa1c8#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 0x2000#64 0x2000#64) = false := rfl
    rw [hc]; simp only [show ¬(3 < 3) by decide, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc54#64) + 4#64 =
        pl.atomAddr kyberDecapsNeonAtom.id + 0xbc58#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext

@[expose] def decURowNextAtom : CodeAtom :=
  subAtom 5213 (lit_slice_bytes% kyberDecapsNeonAtom 0xa1c8 0x14)

private theorem step_dec_u_row_next {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 3) {spF : BitVec 64} (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = BitVec.ofNat 64 (0x800 * (row + 1)))
    (hx12 : rb.x12 = BitVec.ofNat 64 (row + 1))
    (hx20 : rb.x20 = spF + 0x7770#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       regsOwn { rb with
         x1 := 0#64,
         x8 := BitVec.ofNat 64 (0x800 * (row + 2)),
         x9 := rb.x2,
         x12 := BitVec.ofNat 64 (row + 2),
         x30 := spF + BitVec.ofNat 64 (0x7770 + 0x200 * (row + 1)) } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1c8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ R) post := by
  refine reaches_enter_named_subAtom decURowNextAtom rfl (start := 0xa1c8) (len := 0x14)
    kyberDecapsNeonAtom_bytes_len fast_slice_eq fun pl' hlink => ?_
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8v, _, _, _, x12v, _, _, _, _, _, _, _, x20v, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
  cases simd; dsimp only at hx8 hx12 hx20 ⊢
  subst x8v; subst x12v; subst x20v
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl
  all_goals
    dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hcont ⊢
    iterate 5 mlkem_step
    exact reaches_exit_named_subAtom decURowNextAtom rfl hlink (endOff := 0xa1dc) (by decide) hcont

/-! ## 3. Single-Row & 4-Row `u'` Composition (`+0xa1dc .. +0xbc58`) -/

private def rHatSlots (spF : BitVec 64) (dR : Dfrac) (r0 r1 r2 r3 : List (BitVec 8)) : SepProp :=
  ptsTo (spF + 0x6750#64) dR r0 ∗ ptsTo (spF + 0x6950#64) dR r1 ∗
  ptsTo (spF + 0x6b50#64) dR r2 ∗ ptsTo (spF + 0x6d50#64) dR r3

private def aRowSlots (base : BitVec 64) (dA : Dfrac) (a0 a1 a2 a3 : List (BitVec 8)) : SepProp :=
  ptsTo base dA a0 ∗ ptsTo (base + 0x200#64) dA a1 ∗
  ptsTo (base + 0x400#64) dA a2 ∗ ptsTo (base + 0x600#64) dA a3

private theorem fold_rHatSlots (spF : BitVec 64) (dR : Dfrac)
    (r0 r1 r2 r3 : List (BitVec 8)) (S : SepProp) :
    (ptsTo (spF + 0x6750#64) dR r0 ∗ ptsTo (spF + 0x6950#64) dR r1 ∗
     ptsTo (spF + 0x6b50#64) dR r2 ∗ ptsTo (spF + 0x6d50#64) dR r3 ∗ S) =
      (rHatSlots spF dR r0 r1 r2 r3 ∗ S) := by
  dsimp only [rHatSlots]; sep_perm

private theorem fold_aRowSlots (base : BitVec 64) (dA : Dfrac)
    (a0 a1 a2 a3 : List (BitVec 8)) (S : SepProp) :
    (ptsTo base dA a0 ∗ ptsTo (base + 0x200#64) dA a1 ∗
     ptsTo (base + 0x400#64) dA a2 ∗ ptsTo (base + 0x600#64) dA a3 ∗ S) =
      (aRowSlots base dA a0 a1 a2 a3 ∗ S) := by
  dsimp only [aRowSlots]; sep_perm

section RowOnly
attribute [local irreducible]
  CodeAtomLoaded RODataAtomLoaded ptsToU128
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  Kyber1024LoadedCtx polyVecSlots uninitSlots
  uPostPoly16 neonInvNttMontgomery16 neonInvNttStage16
  polyAdd polyInvNtt vecDotNtt bytesToPoly16

private theorem step_dec_u_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {spF : BitVec 64} {dR dA : Dfrac}
    {r0Bs r1Bs r2Bs r3Bs a0Bs a1Bs a2Bs a3Bs : List (BitVec 8)}
    {e1 : Poly16} {aRow rHat : Array Poly} {e1Spec : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hregs : DecURowRegs pl spF row rb)
    (hr0 : r0Bs.length = 512) (hr1 : r1Bs.length = 512)
    (hr2 : r2Bs.length = 512) (hr3 : r3Bs.length = 512)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512)
    (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hr0_b : PolyBounded16 4095 (bytesToPoly16 r0Bs))
    (hr1_b : PolyBounded16 4095 (bytesToPoly16 r1Bs))
    (hr2_b : PolyBounded16 4095 (bytesToPoly16 r2Bs))
    (hr3_b : PolyBounded16 4095 (bytesToPoly16 r3Bs))
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hr0_r : PolyRepresents (bytesToPoly16 r0Bs) (rHat.getD 0 zeroPoly))
    (hr1_r : PolyRepresents (bytesToPoly16 r1Bs) (rHat.getD 1 zeroPoly))
    (hr2_r : PolyRepresents (bytesToPoly16 r2Bs) (rHat.getD 2 zeroPoly))
    (hr3_r : PolyRepresents (bytesToPoly16 r3Bs) (rHat.getD 3 zeroPoly))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (aRow.getD 0 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (aRow.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (aRow.getD 2 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (aRow.getD 3 zeroPoly))
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 e1Spec)
    (hcont : ∀ (rbOut : MachineRegs) (uOut : Poly16),
      (if row < 3 then DecURowRegs pl spF (row + 1) rbOut
       else rbOut.sp = spF ∧ rbOut.x19 = spF + 0x30c0#64 ∧ rbOut.x29 = spF + 0x8830#64) →
      PolyBounded16 1664 uOut →
      PolyRepresents uOut (polyAdd (polyInvNtt (vecDotNtt 4 aRow rHat)) e1Spec) →
      Reaches onExit
        (if row < 3 then pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64
         else pl.atomAddr kyberDecapsNeonAtom.id + 0xbc58#64)
        (uCodeCtx pl ∗ regsOwn rbOut ∗
         ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
         ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
         rHatSlots spF dR r0Bs r1Bs r2Bs r3Bs ∗
         aRowSlots (spF + BitVec.ofNat 64 (0x10c0 + 0x800 * row)) dA a0Bs a1Bs a2Bs a3Bs ∗
         polyVecSlots (spF + BitVec.ofNat 64 (0x6f50 + 0x200 * row)) .full e1 ∗
         polyVecSlots (spF + BitVec.ofNat 64 (0x7770 + 0x200 * row)) .full uOut ∗
         uninitSlots spF 0x870 16 25 ∗
         ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (uCodeCtx pl ∗ regsOwn rb ∗
       ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
       ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
       rHatSlots spF dR r0Bs r1Bs r2Bs r3Bs ∗
       aRowSlots (spF + BitVec.ofNat 64 (0x10c0 + 0x800 * row)) dA a0Bs a1Bs a2Bs a3Bs ∗
       polyVecSlots (spF + BitVec.ofNat 64 (0x6f50 + 0x200 * row)) .full e1 ∗
       ptsTo (spF + BitVec.ofNat 64 (0x7770 + 0x200 * row)) .full (List.replicate 512 0#8) ∗
       uninitSlots spF 0x870 16 25 ∗
       ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post := by
  dsimp only [uCodeCtx, rHatSlots, aRowSlots]
  rcases hregs with ⟨hrsp, hx29, hx0, hx1, hx2, hx5, hx8, hx9, hx10, hx11, hx12, hx13,
    hx14, hx16, hx17, hx18, hx19, hx20, hx25, hx26, hx27, hx28, hx30, hv0, hv11, hv22, hv23⟩
  let uBase := spF + BitVec.ofNat 64 (0x7770 + 0x200 * row)
  let e1Base := spF + BitVec.ofNat 64 (0x6f50 + 0x200 * row)
  let bBase := spF + BitVec.ofNat 64 (0x10c0 + 0x800 * row)
  let rBase := spF + 0x6750#64
  have hr1_off : rBase + 0x200#64 = spF + 0x6950#64 := by dsimp [rBase]; rw [BitVec.add_assoc]; rfl
  have hr2_off : rBase + 0x400#64 = spF + 0x6b50#64 := by dsimp [rBase]; rw [BitVec.add_assoc]; rfl
  have hr3_off : rBase + 0x600#64 = spF + 0x6d50#64 := by dsimp [rBase]; rw [BitVec.add_assoc]; rfl
  rw [← hr1_off, ← hr2_off, ← hr3_off]
  let tailDot :=
    ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
    ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
    polyVecSlots e1Base .full e1 ∗ uninitSlots spF 0x870 16 25 ∗ R
  refine Reaches.mono_pre
    (by dsimp only [tailDot, rBase, bBase, uBase, e1Base]; rw [hrsp]; exact Entails.of_eq (by sep_perm))
    (kyber_decaps_dot_u_full_ok (aBase := rBase) (bBase := bBase) (accPtr := uBase)
      (dA := dR) (dB := dA) (fa := rHat) (fb := aRow) (R := tailDot)
      (hrsp ▸ hsp_al) hx1 hx5 hx9 hx14 hx16 hx17 (hrsp.symm ▸ hx18) hx30 hv0
      hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
      hr0_b hr1_b hr2_b hr3_b ha0_b ha1_b ha2_b ha3_b
      hr0_r hr1_r hr2_r hr3_r ha0_r ha1_r ha2_r ha3_r
      fun rb1 outBs hdot hv16_1 hv18_1 hout_len hdot_b hdot_r => ?_)
  have hdotf := hdot; simp only [DotDecUPost] at hdotf
  have hsp1 : rb1.sp = spF := by simp [hdotf, hrsp]
  rw [hsp1, hr1_off, hr2_off, hr3_off]
  let dot := bytesToPoly16 outBs
  have hout_slots : ptsTo uBase .full outBs = polyVecSlots uBase .full dot := by
    rw [← poly16Bytes_bytesToPoly16 hout_len, ptsTo_poly16Bytes_eq_polyVecSlots]
  rw [hout_slots]; dsimp only [tailDot]
  let rHatMem := ptsTo (spF + 0x6750#64) dR r0Bs ∗ ptsTo (spF + 0x6950#64) dR r1Bs ∗
    ptsTo (spF + 0x6b50#64) dR r2Bs ∗ ptsTo (spF + 0x6d50#64) dR r3Bs
  let aRowMem := ptsTo bBase dA a0Bs ∗ ptsTo (bBase + 0x200#64) dA a1Bs ∗
    ptsTo (bBase + 0x400#64) dA a2Bs ∗ ptsTo (bBase + 0x600#64) dA a3Bs
  refine Reaches.mono_pre (by dsimp only [rHatMem, aRowMem, rBase]; exact Entails.of_eq (by sep_perm))
    (step_dec_u_l2_prep rb1 (R := RODataAtomLoaded zetaAtom pl ∗
      ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
      ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
      rHatMem ∗ aRowMem ∗ polyVecSlots uBase .full dot ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗
      polyVecSlots e1Base .full e1 ∗ uninitSlots spF 0x870 16 25 ∗ R) ?_)
  have huBase16 : spF + BitVec.ofNat 64 (0x7780 + 0x200 * row) = uBase + 16#64 := by
    dsimp [uBase]; rw [BitVec.add_assoc]
    rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have he1Base16 : spF + BitVec.ofNat 64 (0x6f60 + 0x200 * row) = e1Base + 16#64 := by
    dsimp [e1Base]; rw [BitVec.add_assoc]
    rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hx10_1 : rb1.x10 = spF + BitVec.ofNat 64 (0x7780 + 0x200 * row) := by simp [hdotf, hx10]
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (decUL2_spec onExit pl uBase dot hdot_b.1
      { rb1 with x1 := pl.atomAddr zetaAtom.id, x9 := rb1.x10, x15 := 248#64 }
      (ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
       ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
       rHatMem ∗ aRowMem ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗
       polyVecSlots e1Base .full e1 ∗ uninitSlots spF 0x870 16 25 ∗ R) post
      (by simp [hdotf, hx0]) rfl (by dsimp only; exact hx10_1.trans huBase16) rfl
      (by simp [hdotf, hv11]) hv16_1 hv18_1 (by simp [hdotf, hv22]) (by simp [hdotf, hv23])
      fun rb2 hp2 _ _ hv17_2 => ?_)
  have hp2f := hp2; simp only [InvDecUL2RegsPreserved] at hp2f
  have hsp2 : rb2.sp = spF := by simp [hp2f, hsp1]
  have hx10_2 : rb2.x10 = spF + BitVec.ofNat 64 (0x7780 + 0x200 * row) := by simp [hp2f, hx10_1]
  let p1 := (neonInvNttStage16 2 127 true dot).1
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (step_dec_u_l4_prep rb2 hsp_al hsp2
      (R := RODataAtomLoaded zetaAtom pl ∗
        ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
        polyVecSlots uBase .full p1 ∗ rHatMem ∗ aRowMem ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗
        polyVecSlots e1Base .full e1 ∗ uninitSlots spF 0x870 16 25 ∗ R) ?_)
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (decUL4_spec onExit pl uBase p1 (neonInvNttStage16_size hdot_b.1 (by decide) (by decide))
      { rb2 with
        x9 := rb2.x10, x15 := 124#64,
        simd := { rb2.simd with v2 := 0x01000100010001000302030203020302#128 } }
      (ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
       ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
       rHatMem ∗ aRowMem ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗
       polyVecSlots e1Base .full e1 ∗ uninitSlots spF 0x870 16 25 ∗ R) post
      (by simp [hp2f]) (by dsimp only; exact hx10_2.trans huBase16) rfl
      rfl (by simp [hp2f, hv16_1]) (by simp [hp2f, hv18_1])
      fun rb3 hp3 _ _ => ?_)
  have hp3f := hp3; simp only [InvDecUL4RegsPreserved] at hp3f
  have hsp3 : rb3.sp = spF := by simp [hp3f, hsp2]
  have hx11_3 : rb3.x11 = spF + BitVec.ofNat 64 (0x6f60 + 0x200 * row) := by
    simp [hp3f, hp2f, hdotf, hx11]
  have hx13_3 : rb3.x13 = BitVec.ofNat 64 (0x10 + 0x200 * row) := by
    simp [hp3f, hp2f, hdotf, hx13]
  have hx20_3 : rb3.x20 = spF + 0x7770#64 := by simp [hp3f, hp2f, hdotf, hx20]
  have hx25_3 : rb3.x25 = 0xfd0a#64 := by simp [hp3f, hp2f, hdotf, hx25]
  have hx26_3 : rb3.x26 = 0x7b0a#64 := by simp [hp3f, hp2f, hdotf, hx26]
  have hx27_3 : rb3.x27 = 0x05a1#64 := by simp [hp3f, hp2f, hdotf, hx27]
  have hx28_3 : rb3.x28 = 0xd8a1#64 := by simp [hp3f, hp2f, hdotf, hx28]
  have hx30_3 : rb3.x30 = uBase := by dsimp only [uBase]; simp [hp3f, hp2f, hdotf, hx30]
  have hx20_13_3 : rb3.x20 + rb3.x13 = uBase + 16#64 := by
    rw [hx20_3, hx13_3]; dsimp [uBase]; rw [BitVec.add_assoc, BitVec.add_assoc]
    rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  refine Reaches.mono_pre
    (by rw [hsp3]; exact Entails.of_eq (by sep_perm))
    (decUInvNttPost_spec onExit pl uBase e1Base .full dot e1 aRow rHat e1Spec
      hdot_b hdot_r he1_b he1_r rb3
      (RODataAtomLoaded zetaAtom pl ∗
       ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
       ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗
       rHatMem ∗ aRowMem ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post
      (hsp3 ▸ hsp_al) (hx11_3.trans he1Base16) hx20_13_3
      (by rw [hx25_3]; rfl) (by rw [hx26_3]; rfl) (by rw [hx27_3]; rfl) (by rw [hx28_3]; rfl)
      hx30_3
      (by simp [hp3f, hp2f, hdotf, hv11]) (by simp [hp3f, hp2f, hv16_1]) (by simp [hp3f, hv17_2])
      fun rb4 hp4 _ _ _ hu_b hu_r => ?_)
  have hsp4 : rb4.sp = spF := by simp [hp4, hsp3]
  have hx8_4 : rb4.x8 = BitVec.ofNat 64 (0x800 * (row + 1)) := by simp [hp4, hp3f, hp2f, hdotf, hx8]
  rw [hsp3]
  let uOut := uPostPoly16 (neonInvNttMontgomery16 dot) e1
  let midMem := RODataAtomLoaded zetaAtom pl ∗
    ptsToU128 (spF + 0x90#64) .full 0x01000100010001000302030203020302#128 ∗
    rHatMem ∗ aRowMem ∗ polyVecSlots e1Base .full e1 ∗ polyVecSlots uBase .full uOut ∗
    uninitSlots spF 0x870 16 25 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ R
  refine Reaches.mono_pre
    (by dsimp only [midMem, uOut]; exact Entails.of_eq (by sep_perm))
    (step_dec_u_row_end row hrow rb4 hsp_al hsp4 hx8_4 (R := midMem) ?_)
  let rbEnd : MachineRegs := { rb4 with
    x2 := rb4.x2 + 0x800#64, x10 := rb4.x10 + 0x200#64,
    x11 := rb4.x11 + 0x200#64, x13 := rb4.x13 + 0x200#64,
    pstate := subPState (BitVec.ofNat 64 (0x800 * (row + 1))) 0x2000#64,
    simd := { rb4.simd with v22 := 0x01000100050405040302030207060706#128 } }
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [rbEnd]))
    (step_dec_u_bne row hrow (rb := rbEnd)
      (R := ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗ midMem)
      rfl ?_)
  by_cases hlt3 : row < 3
  · simp only [hlt3, ↓reduceIte]
    have hx12_4 : rb4.x12 = BitVec.ofNat 64 (row + 1) := by simp [hp4, hp3f, hp2f, hdotf, hx12]
    have hx20_4 : rb4.x20 = spF + 0x7770#64 := by simp [hp4, hx20_3]
    refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
      (step_dec_u_row_next row hlt3 rbEnd hx8_4 hx12_4 hx20_4
        (R := ptsToU128 (spF + 0xa0#64) .full 0x01000100050405040302030207060706#128 ∗ midMem) ?_)
    let rbNext : MachineRegs := { rbEnd with
      x1 := 0#64, x8 := BitVec.ofNat 64 (0x800 * (row + 2)),
      x9 := rbEnd.x2, x12 := BitVec.ofNat 64 (row + 2),
      x30 := spF + BitVec.ofNat 64 (0x7770 + 0x200 * (row + 1)) }
    have hcont' := hcont rbNext uOut
    simp only [hlt3, ↓reduceIte] at hcont'
    have hx2_4 : rb4.x2 = spF + BitVec.ofNat 64 (0x10c0 + 0x800 * row) := by
      simp [hp4, hp3f, hp2f, hdotf, hx2]
    have hx10_4 : rb4.x10 = spF + BitVec.ofNat 64 (0x7780 + 0x200 * row) := by
      simp [hp4, hp3f, hx10_2]
    have hx11_4 : rb4.x11 = spF + BitVec.ofNat 64 (0x6f60 + 0x200 * row) := by simp [hp4, hx11_3]
    have hx13_4 : rb4.x13 = BitVec.ofNat 64 (0x10 + 0x200 * row) := by simp [hp4, hx13_3]
    refine Reaches.mono_pre
      (by dsimp only [rbNext, uCodeCtx, rHatSlots, aRowSlots, midMem, rHatMem, aRowMem,
            uBase, e1Base, bBase, uOut]
          exact Entails.of_eq (by sep_perm))
      (hcont' ?_ hu_b hu_r)
    dsimp only [DecURowRegs, rbNext, rbEnd]
    refine ⟨hsp4, by simp [hp4, hp3f, hp2f, hdotf, hx29],
      by simp [hp4, hp3f, hp2f, hdotf, hx0], rfl, ?_,
      by simp [hp4, hp3f, hp2f, hdotf, hx5], rfl, ?_, ?_, ?_, rfl, ?_,
      by simp [hp4, hp3f, hp2f, hdotf, hx14], by simp [hp4, hp3f, hp2f, hdotf, hx16],
      by simp [hp4, hp3f, hp2f, hdotf, hx17], by simp [hp4, hp3f, hp2f, hdotf, hx18],
      by simp [hp4, hp3f, hp2f, hdotf, hx19], hx20_4,
      by simp [hp4, hx25_3], by simp [hp4, hx26_3],
      by simp [hp4, hx27_3], by simp [hp4, hx28_3], rfl,
      by simp [hp4, hp3f, hp2f, hdotf, hv0], by simp [hp4], rfl, by simp [hp4]⟩
    · rw [hx2_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx2_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx10_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx11_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx13_4]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
  · have hr3_eq : row = 3 := by omega
    subst hr3_eq; simp only [hlt3, ↓reduceIte]
    have hcont' := hcont rbEnd uOut
    simp only [hlt3, ↓reduceIte] at hcont'
    refine Reaches.mono_pre
      (by dsimp only [uCodeCtx, rHatSlots, aRowSlots, midMem, rHatMem, aRowMem,
            uBase, e1Base, bBase, uOut, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat]
          exact Entails.of_eq (by sep_perm))
      (hcont' ?_ hu_b hu_r)
    dsimp only [rbEnd]
    exact ⟨hsp4, by simp [hp4, hp3f, hp2f, hdotf, hx19], by simp [hp4, hp3f, hp2f, hdotf, hx29]⟩
end RowOnly

private theorem ptsTo_leBytes128_eq_u128 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (leBytes128 v) = ptsToU128 a .full v := rfl

private theorem sp_off_add (spF : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (spF + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = spF + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section LoopOnly
attribute [local irreducible]
  BitVec.add
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  CodeAtomLoaded RODataAtomLoaded ptsToU128
  rHatSlots aRowSlots List.replicate
  uCodeCtx Kyber1024LoadedCtx polyVecSlots uninitSlots poly16Bytes
  uPostPoly16 neonInvNttMontgomery16 neonInvNttStage16
  polyAdd polyInvNtt vecDotNtt bytesToPoly16

/-- Unrolled 4-row `u' = NTT⁻¹(Âᵀ ∘ r̂') + e₁` loop (`kyberDecapsNeonAtom +0xa1dc .. +0xbc58`). -/
theorem step_dec_u_rows {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} {dR dA : Dfrac}
    {r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)}
    {a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
     a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs : List (BitVec 8)}
    {e1_0 e1_1 e1_2 e1_3 : Poly16}
    {aTrans : Array (Array Poly)} {rHat : Array Poly}
    {e1Spec0 e1Spec1 e1Spec2 e1Spec3 : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hinit : DecapsULoopInitRegs pl spF rb)
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (hr_b : PolyBounded16 4095 (bytesToPoly16 r0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 r2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r3Bs))
    (hr_r : PolyRepresents (bytesToPoly16 r0Bs) (rHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r1Bs) (rHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r2Bs) (rHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r3Bs) (rHat.getD 3 zeroPoly))
    (ha0_len : a00Bs.length = 512 ∧ a01Bs.length = 512 ∧ a02Bs.length = 512 ∧ a03Bs.length = 512)
    (ha1_len : a10Bs.length = 512 ∧ a11Bs.length = 512 ∧ a12Bs.length = 512 ∧ a13Bs.length = 512)
    (ha2_len : a20Bs.length = 512 ∧ a21Bs.length = 512 ∧ a22Bs.length = 512 ∧ a23Bs.length = 512)
    (ha3_len : a30Bs.length = 512 ∧ a31Bs.length = 512 ∧ a32Bs.length = 512 ∧ a33Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a00Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a01Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a02Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a03Bs))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a10Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a11Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a12Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a13Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a20Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a21Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a22Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a23Bs))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a30Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a31Bs) ∧
             PolyBounded16 4095 (bytesToPoly16 a32Bs) ∧ PolyBounded16 4095 (bytesToPoly16 a33Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a00Bs) ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a01Bs) ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a02Bs) ((aTrans.getD 0 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a03Bs) ((aTrans.getD 0 #[]).getD 3 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a10Bs) ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a11Bs) ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a12Bs) ((aTrans.getD 1 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a13Bs) ((aTrans.getD 1 #[]).getD 3 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a20Bs) ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a21Bs) ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a22Bs) ((aTrans.getD 2 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a23Bs) ((aTrans.getD 2 #[]).getD 3 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a30Bs) ((aTrans.getD 3 #[]).getD 0 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a31Bs) ((aTrans.getD 3 #[]).getD 1 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a32Bs) ((aTrans.getD 3 #[]).getD 2 zeroPoly) ∧
             PolyRepresents (bytesToPoly16 a33Bs) ((aTrans.getD 3 #[]).getD 3 zeroPoly))
    (he1_b : PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧
             PolyBounded16 2 e1_2 ∧ PolyBounded16 2 e1_3)
    (he1_r : PolyRepresents e1_0 e1Spec0 ∧ PolyRepresents e1_1 e1Spec1 ∧
             PolyRepresents e1_2 e1Spec2 ∧ PolyRepresents e1_3 e1Spec3)
    (hcont : ∀ (rbOut : MachineRegs) (u0 u1 u2 u3 : Poly16),
      rbOut.sp = spF → rbOut.x19 = spF + 0x30c0#64 → rbOut.x29 = spF + 0x8830#64 →
      PolyBounded16 1664 u0 ∧ PolyBounded16 1664 u1 ∧
        PolyBounded16 1664 u2 ∧ PolyBounded16 1664 u3 →
      PolyRepresents u0 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1Spec0) ∧
      PolyRepresents u1 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1Spec1) ∧
      PolyRepresents u2 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1Spec2) ∧
      PolyRepresents u3 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1Spec3) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc58#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
         ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
         ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
         ptsTo (spF + 0x6750#64) dR r0Bs ∗ ptsTo (spF + 0x6950#64) dR r1Bs ∗
         ptsTo (spF + 0x6b50#64) dR r2Bs ∗ ptsTo (spF + 0x6d50#64) dR r3Bs ∗
         ptsTo (spF + 0x10c0#64) dA a00Bs ∗ ptsTo (spF + 0x12c0#64) dA a01Bs ∗
         ptsTo (spF + 0x14c0#64) dA a02Bs ∗ ptsTo (spF + 0x16c0#64) dA a03Bs ∗
         ptsTo (spF + 0x18c0#64) dA a10Bs ∗ ptsTo (spF + 0x1ac0#64) dA a11Bs ∗
         ptsTo (spF + 0x1cc0#64) dA a12Bs ∗ ptsTo (spF + 0x1ec0#64) dA a13Bs ∗
         ptsTo (spF + 0x20c0#64) dA a20Bs ∗ ptsTo (spF + 0x22c0#64) dA a21Bs ∗
         ptsTo (spF + 0x24c0#64) dA a22Bs ∗ ptsTo (spF + 0x26c0#64) dA a23Bs ∗
         ptsTo (spF + 0x28c0#64) dA a30Bs ∗ ptsTo (spF + 0x2ac0#64) dA a31Bs ∗
         ptsTo (spF + 0x2cc0#64) dA a32Bs ∗ ptsTo (spF + 0x2ec0#64) dA a33Bs ∗
         polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗ polyVecSlots (spF + 0x7150#64) .full e1_1 ∗
         polyVecSlots (spF + 0x7350#64) .full e1_2 ∗ polyVecSlots (spF + 0x7550#64) .full e1_3 ∗
         ptsTo (spF + 0x7770#64) .full (poly16Bytes u0) ∗ ptsTo (spF + 0x7970#64) .full (poly16Bytes u1) ∗
         ptsTo (spF + 0x7b70#64) .full (poly16Bytes u2) ∗ ptsTo (spF + 0x7d70#64) .full (poly16Bytes u3) ∗
         ptsToUninit (spF + 0x870#64) 0x190 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
       ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
       ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
       ptsTo (spF + 0x6750#64) dR r0Bs ∗ ptsTo (spF + 0x6950#64) dR r1Bs ∗
       ptsTo (spF + 0x6b50#64) dR r2Bs ∗ ptsTo (spF + 0x6d50#64) dR r3Bs ∗
       ptsTo (spF + 0x10c0#64) dA a00Bs ∗ ptsTo (spF + 0x12c0#64) dA a01Bs ∗
       ptsTo (spF + 0x14c0#64) dA a02Bs ∗ ptsTo (spF + 0x16c0#64) dA a03Bs ∗
       ptsTo (spF + 0x18c0#64) dA a10Bs ∗ ptsTo (spF + 0x1ac0#64) dA a11Bs ∗
       ptsTo (spF + 0x1cc0#64) dA a12Bs ∗ ptsTo (spF + 0x1ec0#64) dA a13Bs ∗
       ptsTo (spF + 0x20c0#64) dA a20Bs ∗ ptsTo (spF + 0x22c0#64) dA a21Bs ∗
       ptsTo (spF + 0x24c0#64) dA a22Bs ∗ ptsTo (spF + 0x26c0#64) dA a23Bs ∗
       ptsTo (spF + 0x28c0#64) dA a30Bs ∗ ptsTo (spF + 0x2ac0#64) dA a31Bs ∗
       ptsTo (spF + 0x2cc0#64) dA a32Bs ∗ ptsTo (spF + 0x2ec0#64) dA a33Bs ∗
       polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗ polyVecSlots (spF + 0x7150#64) .full e1_1 ∗
       polyVecSlots (spF + 0x7350#64) .full e1_2 ∗ polyVecSlots (spF + 0x7550#64) .full e1_3 ∗
       ptsTo (spF + 0x7770#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x7970#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗
       ptsToUninit (spF + 0x870#64) 0x190 ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post := by
  have h870 := ptsToUninit_eq_uninitSlots spF 0x870 16 25 (by decide)
  have hc90 := ptsTo_leBytes128_eq_u128 (spF + 0x90#64) 0x01000100010001000302030203020302#128
  have hca0 := ptsTo_leBytes128_eq_u128 (spF + 0xa0#64) 0x01000100050405040302030207060706#128
  rw [h870, hc90, hca0]
  have ha01 := sp_off_add spF 0x10c0 0x200 0x12c0; have ha02 := sp_off_add spF 0x10c0 0x400 0x14c0
  have ha03 := sp_off_add spF 0x10c0 0x600 0x16c0; have ha11 := sp_off_add spF 0x18c0 0x200 0x1ac0
  have ha12 := sp_off_add spF 0x18c0 0x400 0x1cc0; have ha13 := sp_off_add spF 0x18c0 0x600 0x1ec0
  have ha21 := sp_off_add spF 0x20c0 0x200 0x22c0; have ha22 := sp_off_add spF 0x20c0 0x400 0x24c0
  have ha23 := sp_off_add spF 0x20c0 0x600 0x26c0; have ha31 := sp_off_add spF 0x28c0 0x200 0x2ac0
  have ha32 := sp_off_add spF 0x28c0 0x400 0x2cc0; have ha33 := sp_off_add spF 0x28c0 0x600 0x2ec0
  rw [← ha01, ← ha02, ← ha03, ← ha11, ← ha12, ← ha13, ← ha21, ← ha22, ← ha23, ← ha31, ← ha32, ← ha33,
      fold_rHatSlots, fold_aRowSlots, fold_aRowSlots, fold_aRowSlots, fold_aRowSlots]
  refine Reaches.mono_pre (sepConj_mono_left _ (extract_u_ctx pl)) ?_
  let baseTail : SepProp := Kyber1024LoadedCtx pl ∗ R
  refine Reaches.mono_pre
    (Entails.of_eq (by dsimp only [baseTail, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_dec_u_row 0 (by decide) (dR := dR) (dA := dA) hsp_al (decURowRegs_zero hinit)
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha0_len.1 ha0_len.2.1 ha0_len.2.2.1 ha0_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha0_b.1 ha0_b.2.1 ha0_b.2.2.1 ha0_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha0_r.1 ha0_r.2.1 ha0_r.2.2.1 ha0_r.2.2.2 he1_b.1 he1_r.1
      (R := aRowSlots (spF + 0x18c0#64) dA a10Bs a11Bs a12Bs a13Bs ∗
            aRowSlots (spF + 0x20c0#64) dA a20Bs a21Bs a22Bs a23Bs ∗
            aRowSlots (spF + 0x28c0#64) dA a30Bs a31Bs a32Bs a33Bs ∗
            polyVecSlots (spF + 0x7150#64) .full e1_1 ∗ polyVecSlots (spF + 0x7350#64) .full e1_2 ∗
            polyVecSlots (spF + 0x7550#64) .full e1_3 ∗
            ptsTo (spF + 0x7970#64) .full (List.replicate 512 0#8) ∗
            ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
            ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗ baseTail)
      fun rb1 u0 hr1_regs hu0_b hu0_r => ?_)
  simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at hr1_regs ⊢
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hr1_regs ⊢
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_dec_u_row 1 (by decide) (dR := dR) (dA := dA) hsp_al hr1_regs
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha1_len.1 ha1_len.2.1 ha1_len.2.2.1 ha1_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha1_b.1 ha1_b.2.1 ha1_b.2.2.1 ha1_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha1_r.1 ha1_r.2.1 ha1_r.2.2.1 ha1_r.2.2.2 he1_b.2.1 he1_r.2.1
      (R := aRowSlots (spF + 0x10c0#64) dA a00Bs a01Bs a02Bs a03Bs ∗
            aRowSlots (spF + 0x20c0#64) dA a20Bs a21Bs a22Bs a23Bs ∗
            aRowSlots (spF + 0x28c0#64) dA a30Bs a31Bs a32Bs a33Bs ∗
            polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗ polyVecSlots (spF + 0x7350#64) .full e1_2 ∗
            polyVecSlots (spF + 0x7550#64) .full e1_3 ∗ polyVecSlots (spF + 0x7770#64) .full u0 ∗
            ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
            ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗ baseTail)
      fun rb2 u1 hr2_regs hu1_b hu1_r => ?_)
  simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at hr2_regs ⊢
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hr2_regs ⊢
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_dec_u_row 2 (by decide) (dR := dR) (dA := dA) hsp_al hr2_regs
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha2_len.1 ha2_len.2.1 ha2_len.2.2.1 ha2_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha2_b.1 ha2_b.2.1 ha2_b.2.2.1 ha2_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha2_r.1 ha2_r.2.1 ha2_r.2.2.1 ha2_r.2.2.2 he1_b.2.2.1 he1_r.2.2.1
      (R := aRowSlots (spF + 0x10c0#64) dA a00Bs a01Bs a02Bs a03Bs ∗
            aRowSlots (spF + 0x18c0#64) dA a10Bs a11Bs a12Bs a13Bs ∗
            aRowSlots (spF + 0x28c0#64) dA a30Bs a31Bs a32Bs a33Bs ∗
            polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗ polyVecSlots (spF + 0x7150#64) .full e1_1 ∗
            polyVecSlots (spF + 0x7550#64) .full e1_3 ∗ polyVecSlots (spF + 0x7770#64) .full u0 ∗
            polyVecSlots (spF + 0x7970#64) .full u1 ∗
            ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗ baseTail)
      fun rb3 u2 hr3_regs hu2_b hu2_r => ?_)
  simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at hr3_regs ⊢
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hr3_regs ⊢
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_dec_u_row 3 (by decide) (dR := dR) (dA := dA) hsp_al hr3_regs
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha3_len.1 ha3_len.2.1 ha3_len.2.2.1 ha3_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha3_b.1 ha3_b.2.1 ha3_b.2.2.1 ha3_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha3_r.1 ha3_r.2.1 ha3_r.2.2.1 ha3_r.2.2.2 he1_b.2.2.2 he1_r.2.2.2
      (R := aRowSlots (spF + 0x10c0#64) dA a00Bs a01Bs a02Bs a03Bs ∗
            aRowSlots (spF + 0x18c0#64) dA a10Bs a11Bs a12Bs a13Bs ∗
            aRowSlots (spF + 0x20c0#64) dA a20Bs a21Bs a22Bs a23Bs ∗
            polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗ polyVecSlots (spF + 0x7150#64) .full e1_1 ∗
            polyVecSlots (spF + 0x7350#64) .full e1_2 ∗ polyVecSlots (spF + 0x7770#64) .full u0 ∗
            polyVecSlots (spF + 0x7970#64) .full u1 ∗ polyVecSlots (spF + 0x7b70#64) .full u2 ∗ baseTail)
      fun rbOut u3 hout_regs hu3_b hu3_r => ?_)
  simp only [show ¬(3 < 3) by decide, ↓reduceIte] at hout_regs ⊢
  dsimp only [baseTail, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hout_regs ⊢
  rcases hout_regs with ⟨hspO, hx19O, hx29O⟩
  rw [← fold_rHatSlots, ← fold_aRowSlots, ← fold_aRowSlots, ← fold_aRowSlots, ← fold_aRowSlots,
      ha01, ha02, ha03, ha11, ha12, ha13, ha21, ha22, ha23, ha31, ha32, ha33,
      ← h870, ← hc90, ← hca0,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7770#64) .full u0,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7970#64) .full u1,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7b70#64) .full u2,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7d70#64) .full u3]
  refine Reaches.mono_pre (drop_u_ctx pl _) ?_
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (hcont rbOut u0 u1 u2 u3 hspO hx19O hx29O ⟨hu0_b, hu1_b, hu2_b, hu3_b⟩ ⟨hu0_r, hu1_r, hu2_r, hu3_r⟩)

end LoopOnly

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0
