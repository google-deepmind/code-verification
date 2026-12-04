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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit

/-!
# Kyber-1024 Binomial Forward NTT Top-Level Proofs (`Ntt1024FwdBinom`)

Proves the `len = 4`, `len = 2`, and unrolled Barrett phases and composes the full binomial NEON
forward NTT kernels:
- `kyber_encaps_fwd_binom_ok` (`neon::kyber_encapsulate` `+0x4748..+0x5714`)
- `kyber_decaps_fwd_binom_ok` (`neon::kyber_decapsulate` `+0x8088..+0x9070`)
connected to `neonPolyNttBinomial16_spec` (`PolyBounded16 1664` and `PolyRepresents · (polyNtt f)`)
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsToUninit subPState
  sepConj_assoc sepConj_comm sepConj_left_comm bv64_aligned16_iff_mod16
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly polyNtt bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 PolyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16 neonPolyNttBinomial16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom zetaAtom
  kyberEncapsNeonAtom_bytes_len kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length bytesToPoly16_poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
  vecStage4 vecStage2 vecBarrett vecPolyNttBinom vecPolyNttBinom_eq simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (zetaTreeNttBytes reaches_with_scratch512)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  reaches_enter_named_subAtom_zetaNtt reaches_exit_named_subAtom_zeta
  ptsTo_poly32_slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  trunc16_bv64_ofNat layer4_pair_step layer2_pair_step zetaNttSlots ptsTo_zetaTreeNtt_slots
  finish_poly32_out_via finish_stage32_out
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 (
  EncBinomConsts EncFwdBinomPost enc_fwd_binom_layers8_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 (
  DecBinomConsts DecFwdBinomPost dec_fwd_binom_layers8_ok
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 (EncBinomConsts EncFwdBinomPost)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 (DecBinomConsts DecFwdBinomPost)

/-! ## 1. Sub-Atoms `3102..3107` -/

@[expose] def encFwdBinomLayer4Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 3102 (slice_atom_bytes% kyberEncapsNeonAtom 0x53b4 0x60)
theorem encFwdBinomLayer4Atom_len : encFwdBinomLayer4Atom.bytes.length = 0x60 := by decide +kernel
theorem encFwdBinomLayer4Atom_norel : encFwdBinomLayer4Atom.relocs = [] := rfl
theorem encFwdBinomLayer4Atom_align : Nat.max encFwdBinomLayer4Atom.align 4 % 4 = 0 := rfl

@[expose] def encFwdBinomLayer2Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 3103 (slice_atom_bytes% kyberEncapsNeonAtom 0x5414 0x64)
theorem encFwdBinomLayer2Atom_len : encFwdBinomLayer2Atom.bytes.length = 0x64 := by decide +kernel
theorem encFwdBinomLayer2Atom_norel : encFwdBinomLayer2Atom.relocs = [] := rfl
theorem encFwdBinomLayer2Atom_align : Nat.max encFwdBinomLayer2Atom.align 4 % 4 = 0 := rfl

@[expose] def encFwdBinomBarrettAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3104 (slice_atom_bytes% kyberEncapsNeonAtom 0x5478 0x29c)
theorem encFwdBinomBarrettAtom_len : encFwdBinomBarrettAtom.bytes.length = 0x29c := by
  decide +kernel
theorem encFwdBinomBarrettAtom_norel : encFwdBinomBarrettAtom.relocs = [] := rfl
theorem encFwdBinomBarrettAtom_align : Nat.max encFwdBinomBarrettAtom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomLayer4Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 3105 (slice_atom_bytes% kyberDecapsNeonAtom 0x8d10 0x60)
theorem decFwdBinomLayer4Atom_len : decFwdBinomLayer4Atom.bytes.length = 0x60 := by decide +kernel
theorem decFwdBinomLayer4Atom_norel : decFwdBinomLayer4Atom.relocs = [] := rfl
theorem decFwdBinomLayer4Atom_align : Nat.max decFwdBinomLayer4Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomLayer2Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 3106 (slice_atom_bytes% kyberDecapsNeonAtom 0x8d70 0x64)
theorem decFwdBinomLayer2Atom_len : decFwdBinomLayer2Atom.bytes.length = 0x64 := by decide +kernel
theorem decFwdBinomLayer2Atom_norel : decFwdBinomLayer2Atom.relocs = [] := rfl
theorem decFwdBinomLayer2Atom_align : Nat.max decFwdBinomLayer2Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomBarrettAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3107 (slice_atom_bytes% kyberDecapsNeonAtom 0x8dd4 0x29c)
theorem decFwdBinomBarrettAtom_len : decFwdBinomBarrettAtom.bytes.length = 0x29c := by
  decide +kernel
theorem decFwdBinomBarrettAtom_norel : decFwdBinomBarrettAtom.relocs = [] := rfl
theorem decFwdBinomBarrettAtom_align : Nat.max decFwdBinomBarrettAtom.align 4 % 4 = 0 := rfl

/-! ## 2. `enc` `len = 4`, `len = 2`, Barrett & `kyber_encaps_fwd_binom_ok` (`+0x4748..+0x5714`) -/

private theorem enc_fwd_binom_layer4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = 0#64) (hx9 : rb.x9 = outPtr + 0x10#64)
    (hx15 : rb.x15 = 0xf301#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv15 : rb.simd.v15 = 0x03020302030203020100010001000100#128)
    (hv19 : rb.simd.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      rb'.simd.v2 = dup8x16 0xf301#16 →
      rb'.simd.v19 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5414#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x53b4#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom_zetaNtt encFwdBinomLayer4Atom rfl (start := 0x53b4)
    (len := 0x60) kyberEncapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded encFwdBinomLayer4Atom pl' ∗ regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       (ptsTo outPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded encFwdBinomLayer4Atom pl' ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hx0 hx9 hx15 hx20 hv15 hv19 ⊢
  subst hx0; subst hx9; subst hx15; subst hx20; subst hv15; subst hv19
  rw [ptsTo_poly32_slots outPtr, ptsTo_zetaTreeNtt_slots]
  dsimp only [zetaNttSlots]
  iterate 15 (
    sym_ntt_seg encFwdBinomLayer4Atom encFwdBinomLayer4Atom_len encFwdBinomLayer4Atom_norel
      encFwdBinomLayer4Atom_align to 0x0
  )
  sym_ntt_seg encFwdBinomLayer4Atom encFwdBinomLayer4Atom_len encFwdBinomLayer4Atom_norel
    encFwdBinomLayer4Atom_align to 0x60
  have htrunc : BitVec.truncate 16 0xf301#64 = 0xf301#16 := rfl
  simp -zeta only [htrunc]
  refine finish_stage32_out (vecStage4 g)
    (layer4_pair_step (b := 0) (by decide) ?_ g) (layer4_pair_step (b := 1) (by decide) ?_ g)
    (layer4_pair_step (b := 2) (by decide) ?_ g) (layer4_pair_step (b := 3) (by decide) ?_ g)
    (layer4_pair_step (b := 4) (by decide) ?_ g) (layer4_pair_step (b := 5) (by decide) ?_ g)
    (layer4_pair_step (b := 6) (by decide) ?_ g) (layer4_pair_step (b := 7) (by decide) ?_ g)
    (layer4_pair_step (b := 8) (by decide) ?_ g) (layer4_pair_step (b := 9) (by decide) ?_ g)
    (layer4_pair_step (b := 10) (by decide) ?_ g) (layer4_pair_step (b := 11) (by decide) ?_ g)
    (layer4_pair_step (b := 12) (by decide) ?_ g) (layer4_pair_step (b := 13) (by decide) ?_ g)
    (layer4_pair_step (b := 14) (by decide) ?_ g) (layer4_pair_step (b := 15) (by decide) ?_ g) ?_
  any_goals decide +kernel
  refine reaches_exit_named_subAtom_zeta encFwdBinomLayer4Atom rfl hlink zetaTreeNttBytes
    (endOff := 0x5414) (by decide) (P' := ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R)
    (hcont _ ?_ rfl rfl) ?_
  · unfold EncFwdBinomPost; dsimp -zeta only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm

private theorem enc_fwd_binom_layer2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC0 : Dfrac} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = outPtr + 0x10#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv2 : rb.simd.v2 = dup8x16 0xf301#16) (hv19 : rb.simd.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5478#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5414#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom_zetaNtt encFwdBinomLayer2Atom rfl (start := 0x5414)
    (len := 0x64) kyberEncapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  rw [show (CodeAtomLoaded encFwdBinomLayer2Atom pl' ∗ regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       (ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo outPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded encFwdBinomLayer2Atom pl' ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hsp hsp_al hx8 hx20 hv2 hv19 ⊢
  subst hx8; subst hx20; subst hv2; subst hv19
  rw [ptsTo_poly32_slots outPtr, ptsTo_zetaTreeNtt_slots]
  dsimp only [zetaNttSlots]
  sym_ntt_seg encFwdBinomLayer2Atom encFwdBinomLayer2Atom_len encFwdBinomLayer2Atom_norel
    encFwdBinomLayer2Atom_align to 0x0c
  iterate 15 (
    sym_ntt_seg encFwdBinomLayer2Atom encFwdBinomLayer2Atom_len encFwdBinomLayer2Atom_norel
      encFwdBinomLayer2Atom_align to 0x0c
  )
  sym_ntt_seg encFwdBinomLayer2Atom encFwdBinomLayer2Atom_len encFwdBinomLayer2Atom_norel
    encFwdBinomLayer2Atom_align to 0x64
  pull_poly32_out encFwdBinomLayer2Atom outPtr
  refine finish_stage32_out (vecStage2 g)
    (layer2_pair_step (b := 0) (by decide) ?_ g) (layer2_pair_step (b := 1) (by decide) ?_ g)
    (layer2_pair_step (b := 2) (by decide) ?_ g) (layer2_pair_step (b := 3) (by decide) ?_ g)
    (layer2_pair_step (b := 4) (by decide) ?_ g) (layer2_pair_step (b := 5) (by decide) ?_ g)
    (layer2_pair_step (b := 6) (by decide) ?_ g) (layer2_pair_step (b := 7) (by decide) ?_ g)
    (layer2_pair_step (b := 8) (by decide) ?_ g) (layer2_pair_step (b := 9) (by decide) ?_ g)
    (layer2_pair_step (b := 10) (by decide) ?_ g) (layer2_pair_step (b := 11) (by decide) ?_ g)
    (layer2_pair_step (b := 12) (by decide) ?_ g) (layer2_pair_step (b := 13) (by decide) ?_ g)
    (layer2_pair_step (b := 14) (by decide) ?_ g) (layer2_pair_step (b := 15) (by decide) ?_ g) ?_
  any_goals decide +kernel
  refine reaches_exit_named_subAtom_zeta encFwdBinomLayer2Atom rfl hlink zetaTreeNttBytes
    (endOff := 0x5478) (by decide)
    (P' := ptsTo (sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
           ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R)
    (hcont _ ?_) ?_
  · unfold EncFwdBinomPost; dsimp -zeta only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm

private theorem enc_fwd_binom_barrett_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64)
    (hx16 : rb.x16 = 0x4ebf#64) (hx17 : rb.x17 = outPtr) (hx18 : rb.x18 = iNext)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5478#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom encFwdBinomBarrettAtom rfl (start := 0x5478) (len := 0x29c)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded encFwdBinomBarrettAtom pl' ∗ regsOwn rb ∗
       CodeAtomLoaded kyberEncapsNeonAtom pl ∗ (ptsTo outPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded encFwdBinomBarrettAtom pl' ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗
       (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i simd; cases simd
  dsimp only at hx1 hx8 hx16 hx17 hx18 ⊢
  cases hx1.symm; cases hx8; cases hx16; cases hx17.symm; cases hx18.symm
  rw [ptsTo_poly32_slots outPtr]
  sym_ntt_seg encFwdBinomBarrettAtom encFwdBinomBarrettAtom_len encFwdBinomBarrettAtom_norel
    encFwdBinomBarrettAtom_align to 0x24
  generalize hpst : Arm64.PState.mk _ _ _ _ = pst
  sym_ntt_seg encFwdBinomBarrettAtom encFwdBinomBarrettAtom_len encFwdBinomBarrettAtom_norel
    encFwdBinomBarrettAtom_align to 0x29c
  subst hpst
  refine finish_poly32_out_via (vecBarrett g) (vecBarrett g) rfl
    (by dsimp only [vecBarrett]
        simp +zetaDelta only [trunc16_bv64_ofNat, Nat.reduceMod, simdBarrett_mla_eq]) ?_
  have hperm_b1 : ∀ (reg : SepProp),
      (CodeAtomLoaded encFwdBinomBarrettAtom pl' ∗ reg ∗
       ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗
       (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ R)) =
      (CodeAtomLoaded encFwdBinomBarrettAtom pl' ∗ reg ∗
       (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
        ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R)) := by
    intro reg; sep_perm
  rw [hperm_b1]
  refine reaches_exit_named_subAtom encFwdBinomBarrettAtom rfl hlink (endOff := 0x5714) (by decide)
    (hcont _ ?_ rfl) rfl
  unfold EncFwdBinomPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Full NEON `ntt_binomially_sampled_ring_element` body in `neon::kyber_encapsulate`
    (`+0x4748..+0x5714`) connected to `neonPolyNttBinomial16_spec`. -/
theorem kyber_encaps_fwd_binom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {dC0 dC1 dIn : Dfrac}
    {inBs : List (BitVec 8)} {f : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcst : EncBinomConsts rb)
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64) (hx18 : rb.x18 = iNext)
    (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hout : (rb.sp + 0x60c0#64) + (rb.x17 <<< 9) = outPtr)
    (hin_len : inBs.length = 512) (hf_sz : f.size = 256)
    (hin_b : PolyBounded16 3 (bytesToPoly16 inBs))
    (hin_r : PolyRepresents (bytesToPoly16 inBs) f)
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      EncFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      outBs.length = 512 →
      bytesToPoly16 outBs = neonPolyNttBinomial16 (bytesToPoly16 inBs) →
      (polyNtt f).size = 256 →
      PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt f) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (rb'.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x3250#64) dIn inBs ∗
         ptsTo outPtr .full outBs ∗
         ptsToUninit (rb'.sp + 0x750#64) 256 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4748#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x3250#64) dIn inBs ∗
       ptsToUninit outPtr 512 ∗
       ptsToUninit (rb.sp + 0x750#64) 256 ∗ R) post := by
  let p := bytesToPoly16 inBs
  have hin_eq := (poly32Bytes_polyVec128_bytesToPoly16 hin_len).symm
  rw [hin_eq, show (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
       ptsToUninit outPtr 512 ∗ ptsToUninit (rb.sp + 0x750#64) 256 ∗ R) =
      (ptsToUninit outPtr 512 ∗
       (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb.sp + 0x750#64) 256 ∗
        RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) by
      sep_perm]
  refine reaches_with_scratch512 fun outInit => ?_
  rw [show (ptsTo outPtr .full (poly32Bytes outInit) ∗
       (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb.sp + 0x750#64) 256 ∗
        RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) =
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
       ptsTo outPtr .full (poly32Bytes outInit) ∗
       ptsToUninit (rb.sp + 0x750#64) 256 ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) by
      sep_perm]
  refine enc_fwd_binom_layers8_ok hsp hcst hx8 hout fun rb1 h1 hx0_1 hx9_1 hv15_1 hv19_1 => ?_
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx15_0 : rb.x15 = 0xf301#64 := hcst.2.2.2.2.2.2.2.2.2.2.1
  have hx16_0 : rb.x16 = 0x4ebf#64 := hcst.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp1]
  let g1 := Ntt1024FwdBase.vecBinomAfter8 (PolyVec128 p)
  let g2 := vecStage4 g1
  let g3 := vecStage2 g2
  let tail1 := ptsTo (rb1.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
    ptsTo (rb1.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
    ptsTo (rb1.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
    ptsToUninit (rb1.sp + 0x750#64) 256 ∗ R
  rw [show (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb1 ∗
       ptsTo (rb1.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb1.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
       ptsTo outPtr .full (poly32Bytes g1) ∗ ptsToUninit (rb1.sp + 0x750#64) 256 ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb1.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) =
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb1 ∗
       ptsTo outPtr .full (poly32Bytes g1) ∗ tail1) by dsimp only [tail1]; sep_perm]
  refine enc_fwd_binom_layer4_ok hx0_1 hx9_1
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx15_0)
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20)
    hv15_1 hv19_1 fun rb2 h2 hv2_2 hv19_2 => ?_
  have h12 := h1.trans h2
  have hsp2 : rb2.sp = rb1.sp := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [tail1]; rw [← hsp2]
  let tail2 := ptsTo (rb2.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
    ptsTo (rb2.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
    ptsToUninit (rb2.sp + 0x750#64) 256 ∗ R
  rw [show (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb2 ∗
       ptsTo outPtr .full (poly32Bytes g2) ∗
       (ptsTo (rb2.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (rb2.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb2.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb2.sp + 0x750#64) 256 ∗ R)) =
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb2 ∗
       ptsTo (rb2.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g2) ∗ tail2) by dsimp only [tail2]; sep_perm]
  refine enc_fwd_binom_layer2_ok ((hsp2.trans hsp1) ▸ hsp)
    (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)
    (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20) hv2_2 hv19_2 fun rb3 h3 => ?_
  have h13 := h12.trans h3
  have hsp3 : rb3.sp = rb2.sp := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [tail2]; rw [← hsp3]
  rw [show (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb3 ∗
       ptsTo (rb3.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g3) ∗
       (ptsTo (rb3.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb3.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb3.sp + 0x750#64) 256 ∗ R)) =
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb3 ∗
       ptsTo outPtr .full (poly32Bytes g3) ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb3.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (rb3.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb3.sp + 0x3250#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb3.sp + 0x750#64) 256 ∗ R)) by sep_perm]
  refine enc_fwd_binom_barrett_ok (h3.1.trans (h2.1.trans (h1.1.trans hx1)))
    (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1))
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_0)
    (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18) fun rb4 h4 hpst4 => ?_
  have h14 := h13.trans h4
  have hsp4 : rb4.sp = rb3.sp := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp4, ← hin_eq]
  let outBs := poly32Bytes (vecPolyNttBinom (PolyVec128 p))
  change Reaches onExit _
    (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb4 ∗ ptsTo outPtr .full outBs ∗ _) post
  rw [show (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb4 ∗ ptsTo outPtr .full outBs ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb4.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (rb4.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb4.sp + 0x3250#64) dIn inBs ∗
        ptsToUninit (rb4.sp + 0x750#64) 256 ∗ R)) =
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
       ptsTo (rb4.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb4.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb4.sp + 0x3250#64) dIn inBs ∗
       ptsTo outPtr .full outBs ∗
       ptsToUninit (rb4.sp + 0x750#64) 256 ∗ R) by sep_perm]
  have hp_sz : p.size = 256 := by simp [p, bytesToPoly16]
  have hout_eq : bytesToPoly16 outBs = neonPolyNttBinomial16 p := by
    dsimp [outBs]; rw [bytesToPoly16_poly32Bytes, vecPolyNttBinom_eq hp_sz]
  rcases neonPolyNttBinomial16_spec hin_b hin_r hf_sz with ⟨hntt_sz, hbnd, hrep⟩
  exact hpost rb4 outBs h14 hpst4 (poly32Bytes_length _) hout_eq hntt_sz
    (hout_eq.symm ▸ hbnd) (hout_eq.symm ▸ hrep)

/-! ## 3. `dec` `len = 4`, `len = 2`, Barrett & `kyber_decaps_fwd_binom_ok` (`+0x8088..+0x9070`) -/

private theorem dec_fwd_binom_layer4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = 0#64) (hx9 : rb.x9 = outPtr + 0x10#64)
    (hx15 : rb.x15 = 0xf301#64) (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      rb'.simd.v0 = dup8x16 0xf301#16 →
      rb'.simd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d70#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d10#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom_zetaNtt decFwdBinomLayer4Atom rfl (start := 0x8d10)
    (len := 0x60) kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded decFwdBinomLayer4Atom pl' ∗ regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       (ptsTo outPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded decFwdBinomLayer4Atom pl' ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i simd; cases simd
  dsimp only at hx0 hx9 hx15 hx23 hv6 hv17 ⊢
  subst hx0; subst hx9; subst hx15; subst hx23; subst hv6; subst hv17
  rw [ptsTo_poly32_slots outPtr, ptsTo_zetaTreeNtt_slots]
  dsimp only [zetaNttSlots]
  iterate 15 (
    sym_ntt_seg decFwdBinomLayer4Atom decFwdBinomLayer4Atom_len decFwdBinomLayer4Atom_norel
      decFwdBinomLayer4Atom_align to 0x0
  )
  sym_ntt_seg decFwdBinomLayer4Atom decFwdBinomLayer4Atom_len decFwdBinomLayer4Atom_norel
    decFwdBinomLayer4Atom_align to 0x60
  have htrunc : BitVec.truncate 16 0xf301#64 = 0xf301#16 := rfl
  simp -zeta only [htrunc]
  refine finish_stage32_out (vecStage4 g)
    (layer4_pair_step (b := 0) (by decide) ?_ g) (layer4_pair_step (b := 1) (by decide) ?_ g)
    (layer4_pair_step (b := 2) (by decide) ?_ g) (layer4_pair_step (b := 3) (by decide) ?_ g)
    (layer4_pair_step (b := 4) (by decide) ?_ g) (layer4_pair_step (b := 5) (by decide) ?_ g)
    (layer4_pair_step (b := 6) (by decide) ?_ g) (layer4_pair_step (b := 7) (by decide) ?_ g)
    (layer4_pair_step (b := 8) (by decide) ?_ g) (layer4_pair_step (b := 9) (by decide) ?_ g)
    (layer4_pair_step (b := 10) (by decide) ?_ g) (layer4_pair_step (b := 11) (by decide) ?_ g)
    (layer4_pair_step (b := 12) (by decide) ?_ g) (layer4_pair_step (b := 13) (by decide) ?_ g)
    (layer4_pair_step (b := 14) (by decide) ?_ g) (layer4_pair_step (b := 15) (by decide) ?_ g) ?_
  any_goals decide +kernel
  refine reaches_exit_named_subAtom_zeta decFwdBinomLayer4Atom rfl hlink zetaTreeNttBytes
    (endOff := 0x8d70) (by decide) (P' := ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R)
    (hcont _ ?_ rfl rfl) ?_
  · unfold DecFwdBinomPost; dsimp -zeta only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm

private theorem dec_fwd_binom_layer2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC0 : Dfrac} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = outPtr + 0x10#64) (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hv0 : rb.simd.v0 = dup8x16 0xf301#16) (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8dd4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d70#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom_zetaNtt decFwdBinomLayer2Atom rfl (start := 0x8d70)
    (len := 0x64) kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  rw [show (CodeAtomLoaded decFwdBinomLayer2Atom pl' ∗ regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       (ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo outPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded decFwdBinomLayer2Atom pl' ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hsp hsp_al hx8 hx23 hv0 hv17 ⊢
  subst hx8; subst hx23; subst hv0; subst hv17
  rw [ptsTo_poly32_slots outPtr, ptsTo_zetaTreeNtt_slots]
  dsimp only [zetaNttSlots]
  sym_ntt_seg decFwdBinomLayer2Atom decFwdBinomLayer2Atom_len decFwdBinomLayer2Atom_norel
    decFwdBinomLayer2Atom_align to 0x0c
  iterate 15 (
    sym_ntt_seg decFwdBinomLayer2Atom decFwdBinomLayer2Atom_len decFwdBinomLayer2Atom_norel
      decFwdBinomLayer2Atom_align to 0x0c
  )
  sym_ntt_seg decFwdBinomLayer2Atom decFwdBinomLayer2Atom_len decFwdBinomLayer2Atom_norel
    decFwdBinomLayer2Atom_align to 0x64
  pull_poly32_out decFwdBinomLayer2Atom outPtr
  refine finish_stage32_out (vecStage2 g)
    (layer2_pair_step (b := 0) (by decide) ?_ g) (layer2_pair_step (b := 1) (by decide) ?_ g)
    (layer2_pair_step (b := 2) (by decide) ?_ g) (layer2_pair_step (b := 3) (by decide) ?_ g)
    (layer2_pair_step (b := 4) (by decide) ?_ g) (layer2_pair_step (b := 5) (by decide) ?_ g)
    (layer2_pair_step (b := 6) (by decide) ?_ g) (layer2_pair_step (b := 7) (by decide) ?_ g)
    (layer2_pair_step (b := 8) (by decide) ?_ g) (layer2_pair_step (b := 9) (by decide) ?_ g)
    (layer2_pair_step (b := 10) (by decide) ?_ g) (layer2_pair_step (b := 11) (by decide) ?_ g)
    (layer2_pair_step (b := 12) (by decide) ?_ g) (layer2_pair_step (b := 13) (by decide) ?_ g)
    (layer2_pair_step (b := 14) (by decide) ?_ g) (layer2_pair_step (b := 15) (by decide) ?_ g) ?_
  any_goals decide +kernel
  refine reaches_exit_named_subAtom_zeta decFwdBinomLayer2Atom rfl hlink zetaTreeNttBytes
    (endOff := 0x8dd4) (by decide)
    (P' := ptsTo (sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
           ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R)
    (hcont _ ?_) ?_
  · unfold DecFwdBinomPost; dsimp -zeta only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm

private theorem dec_fwd_binom_barrett_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64)
    (hx16 : rb.x16 = 0x4ebf#64) (hx17 : rb.x17 = outPtr) (hx18 : rb.x18 = iNext)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8dd4#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom decFwdBinomBarrettAtom rfl (start := 0x8dd4) (len := 0x29c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded decFwdBinomBarrettAtom pl' ∗ regsOwn rb ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ (ptsTo outPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded decFwdBinomBarrettAtom pl' ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i simd; cases simd
  dsimp only at hx1 hx8 hx16 hx17 hx18 ⊢
  cases hx1.symm; cases hx8; cases hx16; cases hx17.symm; cases hx18.symm
  rw [ptsTo_poly32_slots outPtr]
  sym_ntt_seg decFwdBinomBarrettAtom decFwdBinomBarrettAtom_len decFwdBinomBarrettAtom_norel
    decFwdBinomBarrettAtom_align to 0x24
  generalize hpst : Arm64.PState.mk _ _ _ _ = pst
  sym_ntt_seg decFwdBinomBarrettAtom decFwdBinomBarrettAtom_len decFwdBinomBarrettAtom_norel
    decFwdBinomBarrettAtom_align to 0x29c
  subst hpst
  refine finish_poly32_out_via (vecBarrett g) (vecBarrett g) rfl
    (by dsimp only [vecBarrett]
        simp +zetaDelta only [trunc16_bv64_ofNat, Nat.reduceMod, simdBarrett_mla_eq]) ?_
  have hperm_b2 : ∀ (reg : SepProp),
      (CodeAtomLoaded decFwdBinomBarrettAtom pl' ∗ reg ∗
       ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) =
      (CodeAtomLoaded decFwdBinomBarrettAtom pl' ∗ reg ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R)) := by
    intro reg; sep_perm
  rw [hperm_b2]
  refine reaches_exit_named_subAtom decFwdBinomBarrettAtom rfl hlink (endOff := 0x9070) (by decide)
    (hcont _ ?_ rfl) rfl
  unfold DecFwdBinomPost; dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Full NEON `ntt_binomially_sampled_ring_element` body in `neon::kyber_decapsulate`
    (`+0x8088..+0x9070`) connected to `neonPolyNttBinomial16_spec`. -/
theorem kyber_decaps_fwd_binom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {dC0 dC1 dIn : Dfrac}
    {inBs : List (BitVec 8)} {f : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcst : DecBinomConsts rb)
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64) (hx18 : rb.x18 = iNext)
    (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hout : (rb.sp + 0x6750#64) + (rb.x17 <<< 9) = outPtr)
    (hin_len : inBs.length = 512) (hf_sz : f.size = 256)
    (hin_b : PolyBounded16 3 (bytesToPoly16 inBs))
    (hin_r : PolyRepresents (bytesToPoly16 inBs) f)
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DecFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      outBs.length = 512 →
      bytesToPoly16 outBs = neonPolyNttBinomial16 (bytesToPoly16 inBs) →
      (polyNtt f).size = 256 →
      PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt f) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (rb'.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x38e0#64) dIn inBs ∗
         ptsTo outPtr .full outBs ∗
         ptsToUninit (rb'.sp + 0x780#64) 288 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8088#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn inBs ∗
       ptsToUninit outPtr 512 ∗
       ptsToUninit (rb.sp + 0x780#64) 288 ∗ R) post := by
  let p := bytesToPoly16 inBs
  have hin_eq := (poly32Bytes_polyVec128_bytesToPoly16 hin_len).symm
  rw [hin_eq, show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
       ptsToUninit outPtr 512 ∗ ptsToUninit (rb.sp + 0x780#64) 288 ∗ R) =
      (ptsToUninit outPtr 512 ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb.sp + 0x780#64) 288 ∗
        RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) by
      sep_perm]
  refine reaches_with_scratch512 fun outInit => ?_
  rw [show (ptsTo outPtr .full (poly32Bytes outInit) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb.sp + 0x780#64) 288 ∗
        RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
       ptsTo outPtr .full (poly32Bytes outInit) ∗
       ptsToUninit (rb.sp + 0x780#64) 288 ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) by
      sep_perm]
  refine dec_fwd_binom_layers8_ok hsp hcst hx8 hout fun rb1 h1 hx0_1 hx9_1 hv6_1 hv17_1 => ?_
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx15_0 : rb.x15 = 0xf301#64 := hcst.2.2.2.2.2.2.2.2.2.2.1
  have hx16_0 : rb.x16 = 0x4ebf#64 := hcst.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp1]
  let g1 := Ntt1024FwdBase.vecBinomAfter8 (PolyVec128 p)
  let g2 := vecStage4 g1
  let g3 := vecStage2 g2
  let tail1 := ptsTo (rb1.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
    ptsTo (rb1.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
    ptsTo (rb1.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
    ptsToUninit (rb1.sp + 0x780#64) 288 ∗ R
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb1 ∗
       ptsTo (rb1.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb1.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
       ptsTo outPtr .full (poly32Bytes g1) ∗ ptsToUninit (rb1.sp + 0x780#64) 288 ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb1.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb1 ∗
       ptsTo outPtr .full (poly32Bytes g1) ∗ tail1) by dsimp only [tail1]; sep_perm]
  refine dec_fwd_binom_layer4_ok hx0_1 hx9_1
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx15_0)
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23)
    hv6_1 hv17_1 fun rb2 h2 hv0_2 hv17_2 => ?_
  have h12 := h1.trans h2
  have hsp2 : rb2.sp = rb1.sp := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [tail1]; rw [← hsp2]
  let tail2 := ptsTo (rb2.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
    ptsTo (rb2.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
    ptsToUninit (rb2.sp + 0x780#64) 288 ∗ R
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb2 ∗
       ptsTo outPtr .full (poly32Bytes g2) ∗
       (ptsTo (rb2.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (rb2.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb2.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb2.sp + 0x780#64) 288 ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb2 ∗
       ptsTo (rb2.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g2) ∗ tail2) by dsimp only [tail2]; sep_perm]
  refine dec_fwd_binom_layer2_ok ((hsp2.trans hsp1) ▸ hsp)
    (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)
    (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23) hv0_2 hv17_2 fun rb3 h3 => ?_
  have h13 := h12.trans h3
  have hsp3 : rb3.sp = rb2.sp := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [tail2]; rw [← hsp3]
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb3 ∗
       ptsTo (rb3.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g3) ∗
       (ptsTo (rb3.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb3.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb3.sp + 0x780#64) 288 ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb3 ∗
       ptsTo outPtr .full (poly32Bytes g3) ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb3.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (rb3.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb3.sp + 0x38e0#64) dIn (poly32Bytes (PolyVec128 p)) ∗
        ptsToUninit (rb3.sp + 0x780#64) 288 ∗ R)) by sep_perm]
  refine dec_fwd_binom_barrett_ok (h3.1.trans (h2.1.trans (h1.1.trans hx1)))
    (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1))
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_0)
    (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18) fun rb4 h4 hpst4 => ?_
  have h14 := h13.trans h4
  have hsp4 : rb4.sp = rb3.sp := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp4, ← hin_eq]
  let outBs := poly32Bytes (vecPolyNttBinom (PolyVec128 p))
  change Reaches onExit _
    (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb4 ∗ ptsTo outPtr .full outBs ∗ _) post
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb4 ∗ ptsTo outPtr .full outBs ∗
       (RODataAtomLoaded zetaAtom pl ∗
        ptsTo (rb4.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (rb4.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb4.sp + 0x38e0#64) dIn inBs ∗
        ptsToUninit (rb4.sp + 0x780#64) 288 ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
       ptsTo (rb4.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb4.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb4.sp + 0x38e0#64) dIn inBs ∗
       ptsTo outPtr .full outBs ∗
       ptsToUninit (rb4.sp + 0x780#64) 288 ∗ R) by sep_perm]
  have hp_sz : p.size = 256 := by simp [p, bytesToPoly16]
  have hout_eq : bytesToPoly16 outBs = neonPolyNttBinomial16 p := by
    dsimp [outBs]; rw [bytesToPoly16_poly32Bytes, vecPolyNttBinom_eq hp_sz]
  rcases neonPolyNttBinomial16_spec hin_b hin_r hf_sz with ⟨hntt_sz, hbnd, hrep⟩
  exact hpost rb4 outBs h14 hpst4 (poly32Bytes_length _) hout_eq hntt_sz
    (hout_eq.symm ▸ hbnd) (hout_eq.symm ▸ hrep)

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom
