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
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoops
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# 4-Row `u = NTT⁻¹(Âᵀ ∘ r̂) + e₁` Loop (`+0x686c .. +0x82f4`) (`KyberEncapsUV0`)

Chains `Ntt1024Dot.dot_enc_u_v16_v18_ok` (`+0x686c..+0x6bb8`),
`Ntt1024InvLoops.encUL2_spec` (`+0x6bc0..+0x6c2c`), `Ntt1024InvLoops.encUL4_spec`
(`+0x6c38..+0x6c94`), and `Ntt1024InvU.encUInvNttPost_spec` (`+0x6c94..+0x82d8`) across rows
`0..3`, establishing `u0..u3` at `spF + 0x70e0 .. 0x78e0` and spilling the layer-2/layer-4
`tbl` index vectors at `spF + 0x7d0` and `spF + 0x7f0` for `v` `InvNTT` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV0

open Arm64 (leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp regsOwn ptsTo ptsToU128 ptsToUninit subPState
  bv64_aligned16_iff_mod16 sepConj_mono_left sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded relocSiteAt step_atom_pure_noReloc
)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyInvNtt vecDotNtt bytesToPoly16
  neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  cst16_off2720Atom cst16_off2730Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom zetaAtom kyberEncapsNeonAtom_bytes_len subAtom
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberEncapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots
  poly16Bytes_bytesToPoly16 neonInvNttStage16_size uPostPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot (DotEncUPost)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoops (
  InvEncUL2RegsPreserved InvEncUL4RegsPreserved encUL2_spec encUL4_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU (encUInvNttPost_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE (EncULoopInitRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot (dot_enc_u_v16_v18_ok)

/-! ## 1. Persistent Context, Algebraic Bounds, & Stack Scratch Splitting -/

private def uCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
  RODataAtomLoaded cst16_off2720Atom pl ∗ RODataAtomLoaded cst16_off2730Atom pl

private theorem ctx_encNeon (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem ctx_rodata (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ KyberEncapsRodataCtx pl := by
  dsimp only [Kyber1024LoadedCtx]
  iterate 4 refine Entails.trans (sepConj_elim_right _ _) ?_
  exact sepConj_elim_left _ _

private theorem ctx_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
  (ctx_rodata pl).trans (by dsimp only [KyberEncapsRodataCtx]; exact sepConj_elim_left _ _)

private theorem ctx_cst2720 (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2720Atom pl := by
  refine (ctx_rodata pl).trans ?_; dsimp only [KyberEncapsRodataCtx]
  iterate 32 refine Entails.trans (sepConj_elim_right _ _) ?_
  exact sepConj_elim_left _ _

private theorem ctx_cst2730 (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2730Atom pl := by
  refine (ctx_rodata pl).trans ?_; dsimp only [KyberEncapsRodataCtx]
  iterate 33 refine Entails.trans (sepConj_elim_right _ _) ?_
  exact sepConj_elim_left _ _

section ExtractCtx
attribute [local irreducible]
  Kyber1024LoadedCtx CodeAtomLoaded RODataAtomLoaded

private theorem extract_u_ctx (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ uCodeCtx pl ∗ Kyber1024LoadedCtx pl := by
  refine Entails.trans (AtomSep.extract_pers (ctx_encNeon pl)) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.extract_pers (ctx_zeta pl))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.extract_pers (ctx_cst2720 pl)))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.extract_pers (ctx_cst2730 pl))))) ?_
  dsimp only [uCodeCtx]; exact Entails.of_eq (by sep_perm)
end ExtractCtx

private theorem drop_u_ctx (pl : LinkPlacement) (Q : SepProp) : uCodeCtx pl ∗ Q ⊢ Q := by
  dsimp only [uCodeCtx]; exact sepConj_elim_right _ _

theorem polyBounded16_mono {b1 b2 : Int} {p : Poly16} (hle : b1 ≤ b2) (h : PolyBounded16 b1 p) :
    PolyBounded16 b2 p :=
  ⟨h.1, fun i hi => ⟨by have := (h.2 i hi).1; omega, by have := (h.2 i hi).2; omega⟩⟩

private theorem ptsToUninit_7d0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x7d0#64) 0x1d0 =
      (ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7e0#64) 16 ∗
       ptsToUninit (spF + 0x7f0#64) 16 ∗ ptsToUninit (spF + 0x800#64) 16 ∗
       uninitSlots spF 0x810 16 25) := by
  rw [sp_uninit_split spF 0x7d0 16 448, sp_uninit_split spF 0x7e0 16 432,
      sp_uninit_split spF 0x7f0 16 416, sp_uninit_split spF 0x800 16 400]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  have h25 := ptsToUninit_eq_uninitSlots spF 0x810 16 25 (by decide)
  change ptsToUninit (spF + 0x810#64) 400 = uninitSlots spF 0x810 16 25 at h25
  rw [h25]

private theorem forget_ptsToU128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (addr : BitVec 64) (v : BitVec 128) {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit addr 16 ∗ R) post) :
    Reaches onExit pc (ptsToU128 addr .full v ∗ R) post := by
  change Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ R) post
  refine forget_ptsTo_at (addr := addr) (bs := leBytes128 v) ?_
  simpa [AtomSep.length_leBytes128] using h

/-! ## 2. Per-Row Register Invariant & Small Glue Sub-Atoms -/

@[expose] def EncURowRegs (pl : LinkPlacement) (spF : BitVec 64) (row : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧
  rb.x0 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2720Atom.id) ∧
  rb.x1 = 0x4ebf#64 ∧
  rb.x2 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2730Atom.id) ∧
  rb.x9 = spF + BitVec.ofNat 64 (0xa30 + 0x800 * row) ∧
  rb.x10 = spF + BitVec.ofNat 64 (0x70f0 + 0x200 * row) ∧
  rb.x11 = spF + BitVec.ofNat 64 (0x68d0 + 0x200 * row) ∧
  rb.x12 = BitVec.ofNat 64 (0x10 + 0x200 * row) ∧
  rb.x13 = BitVec.ofNat 64 (row + 1) ∧
  rb.x14 = spF + 0x60c0#64 ∧
  rb.x16 = 0xf301#64 ∧
  rb.x17 = 0x0d01#64 ∧
  rb.x18 = spF + 0x3250#64 ∧
  rb.x19 = spF + 0x2a30#64 ∧
  rb.x20 = pl.atomAddr zetaAtom.id ∧
  rb.x21 = spF + 0x70e0#64 ∧
  rb.x22 = 0x5a1#64 ∧
  rb.x23 = 0xd8a1#64 ∧
  rb.x24 = spF + BitVec.ofNat 64 (0x70e0 + 0x200 * row) ∧
  rb.x25 = 0#64 ∧
  rb.x26 = spF + BitVec.ofNat 64 (0xa30 + 0x800 * row) ∧
  rb.x29 = spF + 0x8120#64 ∧
  rb.x30 = pl.atomAddr zetaAtom.id + 134#64 ∧
  rb.simd.v0 = 0#128 ∧
  rb.simd.v11 = dup8x16 1024#16 ∧
  rb.simd.v23 = dup8x16 0xf2ff#16

private theorem encURowRegs_zero {pl : LinkPlacement} {spF : BitVec 64} {rb : MachineRegs}
    (h : EncULoopInitRegs pl spF rb) : EncURowRegs pl spF 0 rb := by
  rcases h with ⟨hsp, h0, h1, h2, _, h9, h10, h11, h12, h13, h14, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h29, h30, hv0, hv11, hv23⟩
  exact ⟨hsp, h0, h1, h2, h9, h10, h11, h12, h13, h14, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h29, h30, hv0, hv11, hv23⟩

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

@[expose] def encUL2PrepAtom : CodeAtom :=
  subAtom 5200 (lit_slice_bytes% kyberEncapsNeonAtom 0x6bb8 0x08)

private theorem step_enc_u_l2_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
       regsOwn { rb with x9 := rb.x10, x15 := 248#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bb8#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ R) post := by
  refine reaches_enter_named_subAtom encUL2PrepAtom rfl (start := 0x6bb8) (len := 0x08)
    kyberEncapsNeonAtom_bytes_len fast_slice_eq fun pl' hlink => ?_
  cases rb; rename_i simd; cases simd
  mlkem_step; mlkem_step
  exact reaches_exit_named_subAtom encUL2PrepAtom rfl hlink (endOff := 0x6bc0) (by decide) hcont

@[expose] def encUL4PrepAtom : CodeAtom :=
  subAtom 5201 (lit_slice_bytes% kyberEncapsNeonAtom 0x6c2c 0x0c)

private theorem step_enc_u_l4_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
       regsOwn { rb with x9 := rb.x10, x15 := 124#64 } ∗
       ptsToU128 (spF + 0x7d0#64) .full rb.simd.v2 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c2c#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsToUninit (spF + 0x7d0#64) 16 ∗ R) post := by
  refine reaches_enter_named_subAtom encUL4PrepAtom rfl (start := 0x6c2c) (len := 0x0c)
    kyberEncapsNeonAtom_bytes_len fast_slice_eq fun pl' hlink => ?_
  have hsp_b : ((spF &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 spF).mpr hsp_al
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp, _, _, simd⟩
  cases simd; dsimp only at hrsp ⊢; subst rsp
  mlkem_step; mlkem_step; mlkem_step
  exact reaches_exit_named_subAtom encUL4PrepAtom rfl hlink (endOff := 0x6c38) (by decide) hcont

@[expose] def encURowEndAtom : CodeAtom :=
  subAtom 5202 (lit_slice_bytes% kyberEncapsNeonAtom 0x82d8 0x18)

private theorem step_enc_u_row_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {spF : BitVec 64} (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
       regsOwn { rb with
         x8 := BitVec.ofNat 64 (0x800 * (row + 1)),
         x10 := rb.x10 + 0x200#64, x11 := rb.x11 + 0x200#64,
         x12 := rb.x12 + 0x200#64, x26 := rb.x26 + 0x800#64,
         pstate := subPState (BitVec.ofNat 64 (0x800 * (row + 1))) 0x2000#64 } ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82d8#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) post := by
  refine reaches_enter_named_subAtom encURowEndAtom rfl (start := 0x82d8) (len := 0x18)
    kyberEncapsNeonAtom_bytes_len fast_slice_eq fun pl' hlink => ?_
  have hsp_b : ((spF &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 spF).mpr hsp_al
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp, _, _, simd⟩
  cases simd; dsimp only at hrsp ⊢; subst rsp
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hcont ⊢
    iterate 6 mlkem_step
    exact reaches_exit_named_subAtom encURowEndAtom rfl hlink (endOff := 0x82f0) (by decide) hcont

private theorem enc_w82f0 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x82f0 = 0x54ff2b21#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; rfl

private theorem enc_rel82f0 : relocSiteAt kyberEncapsNeonAtom.relocs 0x82f0 = none := by
  decide +kernel

private theorem step_enc_u_bne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState (BitVec.ofNat 64 (0x800 * (row + 1))) 0x2000#64)
    (hnext : Reaches onExit
      (if row < 3 then pl.atomAddr kyberEncapsNeonAtom.id + 0x6854#64
       else pl.atomAddr kyberEncapsNeonAtom.id + 0x82f4#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x82f0)
    (inst := .bCond .NE (-0x1a9c#64))
    Entails.rfl (by decide) (kyberEncapsNeonAtom_bytes_len ▸ by decide)
    enc_rel82f0 (by decide) (by rw [enc_w82f0]; rfl) rfl ?_
  rw [hpst]
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  · have hc : Arm64.ConditionHolds .NE (subPState 0x800#64 0x2000#64) = true := rfl
    rw [hc]; simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f0#64) + (-0x1a9c#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x6854#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 0x1000#64 0x2000#64) = true := rfl
    rw [hc]; simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f0#64) + (-0x1a9c#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x6854#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 0x1800#64 0x2000#64) = true := rfl
    rw [hc]; simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f0#64) + (-0x1a9c#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x6854#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 0x2000#64 0x2000#64) = false := rfl
    rw [hc]; simp only [show ¬(3 < 3) by decide, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f0#64) + 4#64 =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x82f4#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext

@[expose] def encURowNextAtom : CodeAtom :=
  subAtom 5203 (lit_slice_bytes% kyberEncapsNeonAtom 0x6854 0x18)

private theorem step_enc_u_row_next {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 3) {spF : BitVec 64} (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hx8 : rb.x8 = BitVec.ofNat 64 (0x800 * (row + 1)))
    (hx13 : rb.x13 = BitVec.ofNat 64 (row + 1))
    (hx21 : rb.x21 = spF + 0x70e0#64)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
       regsOwn { rb with
         x8 := BitVec.ofNat 64 (0x800 * (row + 2)),
         x9 := rb.x26,
         x13 := BitVec.ofNat 64 (row + 2),
         x24 := spF + BitVec.ofNat 64 (0x70e0 + 0x200 * (row + 1)),
         x25 := 0#64 } ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 2)))) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6854#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) post := by
  refine reaches_enter_named_subAtom encURowNextAtom rfl (start := 0x6854) (len := 0x18)
    kyberEncapsNeonAtom_bytes_len fast_slice_eq fun pl' hlink => ?_
  have hsp_b : ((spF &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 spF).mpr hsp_al
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8v, _, _, _, _, x13v, _, _, _, _, _, _, _, x21v, _, _, _, _, _, _, _, _, _, rsp, _, _, simd⟩
  cases simd; dsimp only at hrsp hx8 hx13 hx21 ⊢
  subst rsp; subst x8v; subst x13v; subst x21v
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl
  all_goals
    dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hcont ⊢
    iterate 6 mlkem_step
    exact reaches_exit_named_subAtom encURowNextAtom rfl hlink (endOff := 0x686c) (by decide) hcont

/-! ## 3. Single-Row & 4-Row `u` Composition (`+0x686c .. +0x82f4`) -/

private def rHatSlots (spF : BitVec 64) (dR : Dfrac) (r0 r1 r2 r3 : List (BitVec 8)) : SepProp :=
  ptsTo (spF + 0x60c0#64) dR r0 ∗ ptsTo (spF + 0x62c0#64) dR r1 ∗
  ptsTo (spF + 0x64c0#64) dR r2 ∗ ptsTo (spF + 0x66c0#64) dR r3

private def aRowSlots (base : BitVec 64) (dA : Dfrac) (a0 a1 a2 a3 : List (BitVec 8)) : SepProp :=
  ptsTo base dA a0 ∗ ptsTo (base + 0x200#64) dA a1 ∗
  ptsTo (base + 0x400#64) dA a2 ∗ ptsTo (base + 0x600#64) dA a3

private theorem fold_rHatSlots (spF : BitVec 64) (dR : Dfrac)
    (r0 r1 r2 r3 : List (BitVec 8)) (S : SepProp) :
    (ptsTo (spF + 0x60c0#64) dR r0 ∗ ptsTo (spF + 0x62c0#64) dR r1 ∗
     ptsTo (spF + 0x64c0#64) dR r2 ∗ ptsTo (spF + 0x66c0#64) dR r3 ∗ S) =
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
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom cst16_off2720Atom cst16_off2730Atom
  Kyber1024LoadedCtx polyVecSlots uninitSlots
  uPostPoly16 neonInvNttMontgomery16 neonInvNttStage16
  polyAdd polyInvNtt vecDotNtt bytesToPoly16

private theorem step_enc_u_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {spF : BitVec 64} {dR dA : Dfrac}
    {r0Bs r1Bs r2Bs r3Bs a0Bs a1Bs a2Bs a3Bs : List (BitVec 8)}
    {e1 : Poly16} {aRow rHat : Array Poly} {e1Spec : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hregs : EncURowRegs pl spF row rb)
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
      (if row < 3 then EncURowRegs pl spF (row + 1) rbOut
       else rbOut.sp = spF ∧ rbOut.x19 = spF + 0x2a30#64 ∧
         rbOut.x20 = pl.atomAddr zetaAtom.id ∧ rbOut.x29 = spF + 0x8120#64) →
      PolyBounded16 1664 uOut →
      PolyRepresents uOut (polyAdd (polyInvNtt (vecDotNtt 4 aRow rHat)) e1Spec) →
      Reaches onExit
        (if row < 3 then pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64
         else pl.atomAddr kyberEncapsNeonAtom.id + 0x82f4#64)
        (uCodeCtx pl ∗ regsOwn rbOut ∗
         rHatSlots spF dR r0Bs r1Bs r2Bs r3Bs ∗
         aRowSlots (spF + BitVec.ofNat 64 (0xa30 + 0x800 * row)) dA a0Bs a1Bs a2Bs a3Bs ∗
         polyVecSlots (spF + BitVec.ofNat 64 (0x68c0 + 0x200 * row)) .full e1 ∗
         polyVecSlots (spF + BitVec.ofNat 64 (0x70e0 + 0x200 * row)) .full uOut ∗
         ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗
         ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗
         uninitSlots spF 0x810 16 25 ∗
         ptsTo (spF + 0x9a0#64) .full
           (leBytes64 (BitVec.ofNat 64 (if row < 3 then 0x800 * (row + 2) else 0x2000))) ∗
         ptsToUninit (spF + 0x3250#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64)
      (uCodeCtx pl ∗ regsOwn rb ∗
       rHatSlots spF dR r0Bs r1Bs r2Bs r3Bs ∗
       aRowSlots (spF + BitVec.ofNat 64 (0xa30 + 0x800 * row)) dA a0Bs a1Bs a2Bs a3Bs ∗
       polyVecSlots (spF + BitVec.ofNat 64 (0x68c0 + 0x200 * row)) .full e1 ∗
       ptsTo (spF + BitVec.ofNat 64 (0x70e0 + 0x200 * row)) .full (List.replicate 512 0#8) ∗
       ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16 ∗
       uninitSlots spF 0x810 16 25 ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗
       ptsToUninit (spF + 0x3250#64) 512 ∗ R) post := by
  dsimp only [uCodeCtx, rHatSlots, aRowSlots]
  rcases hregs with ⟨hrsp, hx0, hx1, hx2, hx9, hx10, hx11, hx12, hx13, hx14, hx16, hx17,
    hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx29, hx30, hv0, hv11, hv23⟩
  let uBase := spF + BitVec.ofNat 64 (0x70e0 + 0x200 * row)
  let e1Base := spF + BitVec.ofNat 64 (0x68c0 + 0x200 * row)
  let bBase := spF + BitVec.ofNat 64 (0xa30 + 0x800 * row)
  let rBase := spF + 0x60c0#64
  have hr1_off : rBase + 0x200#64 = spF + 0x62c0#64 := by dsimp [rBase]; rw [BitVec.add_assoc]; rfl
  have hr2_off : rBase + 0x400#64 = spF + 0x64c0#64 := by dsimp [rBase]; rw [BitVec.add_assoc]; rfl
  have hr3_off : rBase + 0x600#64 = spF + 0x66c0#64 := by dsimp [rBase]; rw [BitVec.add_assoc]; rfl
  rw [← hr1_off, ← hr2_off, ← hr3_off]
  let tailDot := RODataAtomLoaded cst16_off2720Atom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
    polyVecSlots e1Base .full e1 ∗
    ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16 ∗
    uninitSlots spF 0x810 16 25 ∗
    ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R
  refine Reaches.mono_pre
    (by dsimp only [tailDot, rBase, bBase, uBase, e1Base]; rw [hrsp]; exact Entails.of_eq (by sep_perm))
    (dot_enc_u_v16_v18_ok (aBase := rBase) (bBase := bBase) (accPtr := uBase)
      (dA := dR) (dB := dA) (fa := rHat) (fb := aRow) (R := tailDot)
      (hrsp ▸ hsp_al) hx9 hx14 hx16 hx17 (hrsp.symm ▸ hx18) hx24 hx25 hx30 hv0
      hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
      hr0_b hr1_b hr2_b hr3_b ha0_b ha1_b ha2_b ha3_b
      hr0_r hr1_r hr2_r hr3_r ha0_r ha1_r ha2_r ha3_r
      fun rb1 outBs hdot hv16_1 hv18_1 hout_len hdot_b hdot_r => ?_)
  have hdotf := hdot; simp only [DotEncUPost] at hdotf
  have hsp1 : rb1.sp = spF := by simp [hdotf, hrsp]
  rw [hsp1, hr1_off, hr2_off, hr3_off]
  let dot := bytesToPoly16 outBs
  have hout_slots : ptsTo uBase .full outBs = polyVecSlots uBase .full dot := by
    rw [← poly16Bytes_bytesToPoly16 hout_len, ptsTo_poly16Bytes_eq_polyVecSlots]
  rw [hout_slots]; dsimp only [tailDot]
  let rHatMem := ptsTo (spF + 0x60c0#64) dR r0Bs ∗ ptsTo (spF + 0x62c0#64) dR r1Bs ∗
    ptsTo (spF + 0x64c0#64) dR r2Bs ∗ ptsTo (spF + 0x66c0#64) dR r3Bs
  let aRowMem := ptsTo bBase dA a0Bs ∗ ptsTo (bBase + 0x200#64) dA a1Bs ∗
    ptsTo (bBase + 0x400#64) dA a2Bs ∗ ptsTo (bBase + 0x600#64) dA a3Bs
  refine Reaches.mono_pre (by dsimp only [rHatMem, aRowMem, rBase]; exact Entails.of_eq (by sep_perm))
    (step_enc_u_l2_prep rb1 (R := RODataAtomLoaded zetaAtom pl ∗
      RODataAtomLoaded cst16_off2720Atom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
      rHatMem ∗ aRowMem ∗ polyVecSlots uBase .full dot ∗ ptsToUninit (spF + 0x3250#64) 512 ∗
      polyVecSlots e1Base .full e1 ∗ ptsToUninit (spF + 0x7d0#64) 16 ∗
      ptsToUninit (spF + 0x7f0#64) 16 ∗ uninitSlots spF 0x810 16 25 ∗
      ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) ?_)
  have huBase16 : spF + BitVec.ofNat 64 (0x70f0 + 0x200 * row) = uBase + 16#64 := by
    dsimp [uBase]; rw [BitVec.add_assoc]
    rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have he1Base16 : spF + BitVec.ofNat 64 (0x68d0 + 0x200 * row) = e1Base + 16#64 := by
    dsimp [e1Base]; rw [BitVec.add_assoc]
    rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hx10_1 : rb1.x10 = spF + BitVec.ofNat 64 (0x70f0 + 0x200 * row) := by simp [hdotf, hx10]
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (encUL2_spec onExit pl uBase dot hdot_b.1
      { rb1 with x9 := rb1.x10, x15 := 248#64 }
      (RODataAtomLoaded cst16_off2730Atom pl ∗ rHatMem ∗ aRowMem ∗
       ptsToUninit (spF + 0x3250#64) 512 ∗ polyVecSlots e1Base .full e1 ∗
       ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16 ∗
       uninitSlots spF 0x810 16 25 ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) post
      (by simp [hdotf, hx0]) (by dsimp only; rw [hdotf.2.1, hx1]; rfl)
      (by dsimp only; exact hx10_1.trans huBase16) rfl
      (by simp [hdotf, hx20]) (by simp [hdotf, hv11]) hv16_1 hv18_1 (by simp [hdotf, hv23])
      fun rb2 hp2 _ _ hv2_2 hv17_2 => ?_)
  have hp2f := hp2; simp only [InvEncUL2RegsPreserved] at hp2f
  have hsp2 : rb2.sp = spF := by simp [hp2f, hsp1]
  have hx10_2 : rb2.x10 = spF + BitVec.ofNat 64 (0x70f0 + 0x200 * row) := by simp [hp2f, hx10_1]
  let p1 := (neonInvNttStage16 2 127 true dot).1
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (step_enc_u_l4_prep rb2 hsp_al hsp2
      (R := RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
        RODataAtomLoaded cst16_off2730Atom pl ∗ polyVecSlots uBase .full p1 ∗
        rHatMem ∗ aRowMem ∗ ptsToUninit (spF + 0x3250#64) 512 ∗ polyVecSlots e1Base .full e1 ∗
        ptsToUninit (spF + 0x7f0#64) 16 ∗ uninitSlots spF 0x810 16 25 ∗
        ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) ?_)
  rw [hv2_2]
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (encUL4_spec onExit pl uBase p1 (neonInvNttStage16_size hdot_b.1 (by decide) (by decide))
      { rb2 with x9 := rb2.x10, x15 := 124#64 }
      (RODataAtomLoaded cst16_off2720Atom pl ∗
       ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗
       rHatMem ∗ aRowMem ∗ ptsToUninit (spF + 0x3250#64) 512 ∗ polyVecSlots e1Base .full e1 ∗
       ptsToUninit (spF + 0x7f0#64) 16 ∗ uninitSlots spF 0x810 16 25 ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) post
      (by simp [hp2f, hdotf, hx2]) (by dsimp only; exact hx10_2.trans huBase16) rfl
      (by simp [hp2f, hdotf, hx20]) (by simp [hp2f, hv16_1]) (by simp [hp2f, hv18_1])
      fun rb3 hp3 _ _ hv2_3 => ?_)
  have hp3f := hp3; simp only [InvEncUL4RegsPreserved] at hp3f
  have hsp3 : rb3.sp = spF := by simp [hp3f, hsp2]
  have hx11_3 : rb3.x11 = spF + BitVec.ofNat 64 (0x68d0 + 0x200 * row) := by simp [hp3f, hp2f, hdotf, hx11]
  have hx12_3 : rb3.x12 = BitVec.ofNat 64 (0x10 + 0x200 * row) := by simp [hp3f, hp2f, hdotf, hx12]
  have hx21_3 : rb3.x21 = spF + 0x70e0#64 := by simp [hp3f, hp2f, hdotf, hx21]
  have hx22_3 : rb3.x22 = 0x5a1#64 := by simp [hp3f, hp2f, hdotf, hx22]
  have hx23_3 : rb3.x23 = 0xd8a1#64 := by simp [hp3f, hp2f, hdotf, hx23]
  have hx24_3 : rb3.x24 = uBase := by dsimp only [uBase]; simp [hp3f, hp2f, hdotf, hx24]
  have hx21_12_3 : rb3.x21 + rb3.x12 = uBase + 16#64 := by
    rw [hx21_3, hx12_3]; dsimp [uBase]; rw [BitVec.add_assoc, BitVec.add_assoc]
    rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  refine Reaches.mono_pre
    (by rw [hsp3]; exact Entails.of_eq (by sep_perm))
    (encUInvNttPost_spec onExit pl uBase e1Base .full dot e1 aRow rHat e1Spec
      hdot_b hdot_r he1_b he1_r rb3
      (RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
       RODataAtomLoaded cst16_off2730Atom pl ∗
       ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗
       rHatMem ∗ aRowMem ∗ ptsToUninit (spF + 0x3250#64) 512 ∗
       ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ R) post
      (hsp3 ▸ hsp_al) (hx11_3.trans he1Base16) hx21_12_3 hx24_3
      (by rw [hx22_3]; rfl) (by rw [hx23_3]; rfl)
      (by simp [hp3f, hp2f, hdotf, hv11]) (by simp [hp3f, hp2f, hv16_1]) (by simp [hp3f, hv17_2])
      fun rb4 hp4 _ _ _ hu_b hu_r => ?_)
  have hsp4 : rb4.sp = spF := by simp [hp4, hsp3]
  rw [hsp3, hv2_3]
  let uOut := uPostPoly16 (neonInvNttMontgomery16 dot) e1
  let midMem := RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
    RODataAtomLoaded cst16_off2730Atom pl ∗ rHatMem ∗ aRowMem ∗
    polyVecSlots e1Base .full e1 ∗ polyVecSlots uBase .full uOut ∗
    ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗
    ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗
    uninitSlots spF 0x810 16 25 ∗ ptsToUninit (spF + 0x3250#64) 512 ∗ R
  refine Reaches.mono_pre
    (by dsimp only [midMem, uOut]; exact Entails.of_eq (by sep_perm))
    (step_enc_u_row_end row hrow rb4 hsp_al hsp4 (R := midMem) ?_)
  let rbEnd : MachineRegs := { rb4 with
    x8 := BitVec.ofNat 64 (0x800 * (row + 1)), x10 := rb4.x10 + 0x200#64,
    x11 := rb4.x11 + 0x200#64, x12 := rb4.x12 + 0x200#64, x26 := rb4.x26 + 0x800#64,
    pstate := subPState (BitVec.ofNat 64 (0x800 * (row + 1))) 0x2000#64 }
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [rbEnd]))
    (step_enc_u_bne row hrow (rb := rbEnd)
      (R := ptsTo (spF + 0x9a0#64) .full (leBytes64 (BitVec.ofNat 64 (0x800 * (row + 1)))) ∗ midMem)
      rfl ?_)
  by_cases hlt3 : row < 3
  · simp only [hlt3, ↓reduceIte]
    have hx13_4 : rb4.x13 = BitVec.ofNat 64 (row + 1) := by simp [hp4, hp3f, hp2f, hdotf, hx13]
    have hx21_4 : rb4.x21 = spF + 0x70e0#64 := by simp [hp4, hx21_3]
    refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
      (step_enc_u_row_next row hlt3 rbEnd hsp_al hsp4 rfl hx13_4 hx21_4 (R := midMem) ?_)
    let rbNext : MachineRegs := { rbEnd with
      x8 := BitVec.ofNat 64 (0x800 * (row + 2)), x9 := rbEnd.x26,
      x13 := BitVec.ofNat 64 (row + 2),
      x24 := spF + BitVec.ofNat 64 (0x70e0 + 0x200 * (row + 1)), x25 := 0#64 }
    have hcont' := hcont rbNext uOut
    simp only [hlt3, ↓reduceIte] at hcont'
    have hx10_4 : rb4.x10 = spF + BitVec.ofNat 64 (0x70f0 + 0x200 * row) := by simp [hp4, hp3f, hx10_2]
    have hx11_4 : rb4.x11 = spF + BitVec.ofNat 64 (0x68d0 + 0x200 * row) := by simp [hp4, hx11_3]
    have hx12_4 : rb4.x12 = BitVec.ofNat 64 (0x10 + 0x200 * row) := by simp [hp4, hx12_3]
    have hx26_4 : rb4.x26 = spF + BitVec.ofNat 64 (0xa30 + 0x800 * row) := by
      simp [hp4, hp3f, hp2f, hdotf, hx26]
    refine Reaches.mono_pre
      (by dsimp only [rbNext, uCodeCtx, rHatSlots, aRowSlots, midMem, rHatMem, aRowMem, uBase, e1Base, bBase, uOut]
          exact Entails.of_eq (by sep_perm))
      (hcont' ?_ hu_b hu_r)
    dsimp only [EncURowRegs, rbNext, rbEnd]
    refine ⟨hsp4, by simp [hp4, hp3f, hp2f, hdotf, hx0], by simp [hp4, hp3f, hp2f, hdotf, hx1],
      by simp [hp4, hp3f, hp2f, hdotf, hx2], ?_, ?_, ?_, ?_, rfl,
      by simp [hp4, hp3f, hp2f, hdotf, hx14], by simp [hp4, hp3f, hp2f, hdotf, hx16],
      by simp [hp4, hp3f, hp2f, hdotf, hx17], by simp [hp4, hp3f, hp2f, hdotf, hx18],
      by simp [hp4, hp3f, hp2f, hdotf, hx19], by simp [hp4, hp3f, hp2f, hdotf, hx20],
      hx21_4, by simp [hp4, hx22_3], by simp [hp4, hx23_3], rfl, rfl, ?_,
      by simp [hp4, hp3f, hp2f, hdotf, hx29], by simp [hp4, hp3f, hp2f, hdotf, hx30],
      by simp [hp4, hp3f, hp2f, hdotf, hv0], by simp [hp4], by simp [hp4]⟩
    · rw [hx26_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx10_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx11_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx12_4]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [hx26_4, BitVec.add_assoc]
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
  · have hr3_eq : row = 3 := by omega
    subst hr3_eq; simp only [hlt3, ↓reduceIte]
    have hcont' := hcont rbEnd uOut
    simp only [hlt3, ↓reduceIte] at hcont'
    refine Reaches.mono_pre
      (by dsimp only [uCodeCtx, rHatSlots, aRowSlots, midMem, rHatMem, aRowMem, uBase, e1Base, bBase, uOut,
            Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat]
          exact Entails.of_eq (by sep_perm))
      (hcont' ?_ hu_b hu_r)
    dsimp only [rbEnd]
    exact ⟨hsp4, by simp [hp4, hp3f, hp2f, hdotf, hx19],
      by simp [hp4, hp3f, hp2f, hdotf, hx20], by simp [hp4, hp3f, hp2f, hdotf, hx29]⟩
end RowOnly

private theorem sp_off_add (spF : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (spF + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = spF + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section LoopOnly
attribute [local irreducible]
  BitVec.add
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom cst16_off2720Atom cst16_off2730Atom
  CodeAtomLoaded RODataAtomLoaded ptsToU128
  rHatSlots aRowSlots List.replicate leBytes64
  uCodeCtx Kyber1024LoadedCtx polyVecSlots uninitSlots poly16Bytes
  uPostPoly16 neonInvNttMontgomery16 neonInvNttStage16
  polyAdd polyInvNtt vecDotNtt bytesToPoly16

/-- Unrolled 4-row `u = NTT⁻¹(Âᵀ ∘ r̂) + e₁` loop (`kyberEncapsNeonAtom +0x686c .. +0x82f4`). -/
theorem step_enc_u_rows {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} {dR dA : Dfrac}
    {r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)}
    {a00Bs a01Bs a02Bs a03Bs a10Bs a11Bs a12Bs a13Bs
     a20Bs a21Bs a22Bs a23Bs a30Bs a31Bs a32Bs a33Bs : List (BitVec 8)}
    {e1_0 e1_1 e1_2 e1_3 : Poly16}
    {aTrans : Array (Array Poly)} {rHat : Array Poly}
    {e1Spec0 e1Spec1 e1Spec2 e1Spec3 : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hinit : EncULoopInitRegs pl spF rb)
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
      rbOut.sp = spF → rbOut.x19 = spF + 0x2a30#64 →
      rbOut.x20 = pl.atomAddr zetaAtom.id → rbOut.x29 = spF + 0x8120#64 →
      PolyBounded16 1664 u0 ∧ PolyBounded16 1664 u1 ∧
        PolyBounded16 1664 u2 ∧ PolyBounded16 1664 u3 →
      PolyRepresents u0 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) rHat)) e1Spec0) ∧
      PolyRepresents u1 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) rHat)) e1Spec1) ∧
      PolyRepresents u2 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) rHat)) e1Spec2) ∧
      PolyRepresents u3 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) rHat)) e1Spec3) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
         ptsTo (spF + 0x60c0#64) dR r0Bs ∗ ptsTo (spF + 0x62c0#64) dR r1Bs ∗
         ptsTo (spF + 0x64c0#64) dR r2Bs ∗ ptsTo (spF + 0x66c0#64) dR r3Bs ∗
         ptsTo (spF + 0xa30#64) dA a00Bs ∗ ptsTo (spF + 0xc30#64) dA a01Bs ∗
         ptsTo (spF + 0xe30#64) dA a02Bs ∗ ptsTo (spF + 0x1030#64) dA a03Bs ∗
         ptsTo (spF + 0x1230#64) dA a10Bs ∗ ptsTo (spF + 0x1430#64) dA a11Bs ∗
         ptsTo (spF + 0x1630#64) dA a12Bs ∗ ptsTo (spF + 0x1830#64) dA a13Bs ∗
         ptsTo (spF + 0x1a30#64) dA a20Bs ∗ ptsTo (spF + 0x1c30#64) dA a21Bs ∗
         ptsTo (spF + 0x1e30#64) dA a22Bs ∗ ptsTo (spF + 0x2030#64) dA a23Bs ∗
         ptsTo (spF + 0x2230#64) dA a30Bs ∗ ptsTo (spF + 0x2430#64) dA a31Bs ∗
         ptsTo (spF + 0x2630#64) dA a32Bs ∗ ptsTo (spF + 0x2830#64) dA a33Bs ∗
         polyVecSlots (spF + 0x68c0#64) .full e1_0 ∗ polyVecSlots (spF + 0x6ac0#64) .full e1_1 ∗
         polyVecSlots (spF + 0x6cc0#64) .full e1_2 ∗ polyVecSlots (spF + 0x6ec0#64) .full e1_3 ∗
         ptsTo (spF + 0x70e0#64) .full (poly16Bytes u0) ∗ ptsTo (spF + 0x72e0#64) .full (poly16Bytes u1) ∗
         ptsTo (spF + 0x74e0#64) .full (poly16Bytes u2) ∗ ptsTo (spF + 0x76e0#64) .full (poly16Bytes u3) ∗
         ptsToU128 (spF + 0x7d0#64) .full 0x01000100050405040302030207060706#128 ∗ ptsToUninit (spF + 0x7e0#64) 16 ∗
         ptsToU128 (spF + 0x7f0#64) .full 0x01000100010001000302030203020302#128 ∗ ptsToUninit (spF + 0x800#64) 16 ∗
         uninitSlots spF 0x810 16 25 ∗ ptsTo (spF + 0x9a0#64) .full (leBytes64 0x2000#64) ∗
         ptsToUninit (spF + 0x3250#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
       ptsTo (spF + 0x60c0#64) dR r0Bs ∗ ptsTo (spF + 0x62c0#64) dR r1Bs ∗
       ptsTo (spF + 0x64c0#64) dR r2Bs ∗ ptsTo (spF + 0x66c0#64) dR r3Bs ∗
       ptsTo (spF + 0xa30#64) dA a00Bs ∗ ptsTo (spF + 0xc30#64) dA a01Bs ∗
       ptsTo (spF + 0xe30#64) dA a02Bs ∗ ptsTo (spF + 0x1030#64) dA a03Bs ∗
       ptsTo (spF + 0x1230#64) dA a10Bs ∗ ptsTo (spF + 0x1430#64) dA a11Bs ∗
       ptsTo (spF + 0x1630#64) dA a12Bs ∗ ptsTo (spF + 0x1830#64) dA a13Bs ∗
       ptsTo (spF + 0x1a30#64) dA a20Bs ∗ ptsTo (spF + 0x1c30#64) dA a21Bs ∗
       ptsTo (spF + 0x1e30#64) dA a22Bs ∗ ptsTo (spF + 0x2030#64) dA a23Bs ∗
       ptsTo (spF + 0x2230#64) dA a30Bs ∗ ptsTo (spF + 0x2430#64) dA a31Bs ∗
       ptsTo (spF + 0x2630#64) dA a32Bs ∗ ptsTo (spF + 0x2830#64) dA a33Bs ∗
       polyVecSlots (spF + 0x68c0#64) .full e1_0 ∗ polyVecSlots (spF + 0x6ac0#64) .full e1_1 ∗
       polyVecSlots (spF + 0x6cc0#64) .full e1_2 ∗ polyVecSlots (spF + 0x6ec0#64) .full e1_3 ∗
       ptsTo (spF + 0x70e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x72e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x74e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x76e0#64) .full (List.replicate 512 0#8) ∗
       ptsToUninit (spF + 0x7d0#64) 0x1d0 ∗ ptsTo (spF + 0x9a0#64) .full (leBytes64 0x800#64) ∗
       ptsToUninit (spF + 0x3250#64) 512 ∗ R) post := by
  rw [ptsToUninit_7d0_split spF]
  have ha01 := sp_off_add spF 0xa30 0x200 0xc30; have ha02 := sp_off_add spF 0xa30 0x400 0xe30
  have ha03 := sp_off_add spF 0xa30 0x600 0x1030; have ha11 := sp_off_add spF 0x1230 0x200 0x1430
  have ha12 := sp_off_add spF 0x1230 0x400 0x1630; have ha13 := sp_off_add spF 0x1230 0x600 0x1830
  have ha21 := sp_off_add spF 0x1a30 0x200 0x1c30; have ha22 := sp_off_add spF 0x1a30 0x400 0x1e30
  have ha23 := sp_off_add spF 0x1a30 0x600 0x2030; have ha31 := sp_off_add spF 0x2230 0x200 0x2430
  have ha32 := sp_off_add spF 0x2230 0x400 0x2630; have ha33 := sp_off_add spF 0x2230 0x600 0x2830
  rw [← ha01, ← ha02, ← ha03, ← ha11, ← ha12, ← ha13, ← ha21, ← ha22, ← ha23, ← ha31, ← ha32, ← ha33,
      fold_rHatSlots, fold_aRowSlots, fold_aRowSlots, fold_aRowSlots, fold_aRowSlots]
  refine Reaches.mono_pre (sepConj_mono_left _ (extract_u_ctx pl)) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_u_row 0 (by decide) hsp_al (encURowRegs_zero hinit)
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha0_len.1 ha0_len.2.1 ha0_len.2.2.1 ha0_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha0_b.1 ha0_b.2.1 ha0_b.2.2.1 ha0_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha0_r.1 ha0_r.2.1 ha0_r.2.2.1 ha0_r.2.2.2
      he1_b.1 he1_r.1 fun rb1 u0 hr1_regs hu0_b hu0_r => ?_)
  simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at hr1_regs ⊢; dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hr1_regs ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (forget_ptsToU128 (spF + 0x7d0#64) 0x01000100050405040302030207060706#128 ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (forget_ptsToU128 (spF + 0x7f0#64) 0x01000100010001000302030203020302#128 ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_u_row 1 (by decide) hsp_al hr1_regs
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha1_len.1 ha1_len.2.1 ha1_len.2.2.1 ha1_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha1_b.1 ha1_b.2.1 ha1_b.2.2.1 ha1_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha1_r.1 ha1_r.2.1 ha1_r.2.2.1 ha1_r.2.2.2
      he1_b.2.1 he1_r.2.1 fun rb2 u1 hr2_regs hu1_b hu1_r => ?_)
  simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at hr2_regs ⊢; dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hr2_regs ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (forget_ptsToU128 (spF + 0x7d0#64) 0x01000100050405040302030207060706#128 ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (forget_ptsToU128 (spF + 0x7f0#64) 0x01000100010001000302030203020302#128 ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_u_row 2 (by decide) hsp_al hr2_regs
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha2_len.1 ha2_len.2.1 ha2_len.2.2.1 ha2_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha2_b.1 ha2_b.2.1 ha2_b.2.2.1 ha2_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha2_r.1 ha2_r.2.1 ha2_r.2.2.1 ha2_r.2.2.2
      he1_b.2.2.1 he1_r.2.2.1 fun rb3 u2 hr3_regs hu2_b hu2_r => ?_)
  simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at hr3_regs ⊢; dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hr3_regs ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (forget_ptsToU128 (spF + 0x7d0#64) 0x01000100050405040302030207060706#128 ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (forget_ptsToU128 (spF + 0x7f0#64) 0x01000100010001000302030203020302#128 ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_u_row 3 (by decide) hsp_al hr3_regs
      hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2 ha3_len.1 ha3_len.2.1 ha3_len.2.2.1 ha3_len.2.2.2
      hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2 ha3_b.1 ha3_b.2.1 ha3_b.2.2.1 ha3_b.2.2.2
      hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2 ha3_r.1 ha3_r.2.1 ha3_r.2.2.1 ha3_r.2.2.2
      he1_b.2.2.2 he1_r.2.2.2 fun rbOut u3 hout_regs hu3_b hu3_r => ?_)
  simp only [show ¬(3 < 3) by decide, ↓reduceIte] at hout_regs ⊢
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hout_regs ⊢
  rcases hout_regs with ⟨hspO, hx19O, hx20O, hx29O⟩
  rw [← fold_rHatSlots, ← fold_aRowSlots, ← fold_aRowSlots, ← fold_aRowSlots, ← fold_aRowSlots,
      ha01, ha02, ha03, ha11, ha12, ha13, ha21, ha22, ha23, ha31, ha32, ha33,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x70e0#64) .full u0,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x72e0#64) .full u1,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x74e0#64) .full u2,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x76e0#64) .full u3]
  refine Reaches.mono_pre (Entails.trans (drop_u_ctx pl _) (Entails.of_eq (by sep_perm)))
    (hcont rbOut u0 u1 u2 u3 hspO hx19O hx20O hx29O
      ⟨hu0_b, hu1_b, hu2_b, hu3_b⟩ ⟨hu0_r, hu1_r, hu2_r, hu3_r⟩)

end LoopOnly

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV0
