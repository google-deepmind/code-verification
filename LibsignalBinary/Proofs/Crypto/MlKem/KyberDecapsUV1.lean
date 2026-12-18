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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV1
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser5
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base

/-!
# Re-Encrypt `v'` Inner Product, `InvNTT`, Post-Loop, & `c2'` `ser5` (`+0xc5a8 .. +0xe544`) (`KyberDecapsUV1`)

Verifies `kyberDecapsNeonAtom` `+0xc5a8 .. +0xe544` (`step_decaps_v_and_c2`):
1. `+0xc5a8 .. +0xe2d4` (`step_decaps_v_invntt`): `kyber_decaps_dot_v_ok` (`t̂ᵀ ∘ r̂'`),
   `decVL2_spec`, `decVL4_spec`, and `decVUnrolled_spec` (`neonInvNttMontgomery16`).
2. `+0xe2d4 .. +0xe544`: `memcpy` (`512` B to `0x7f70`), `decVPost_spec`
   (`v' = NTT⁻¹(t̂ᵀ ∘ r̂') + e₂ + Decompress_1(m')`), and `dec_ser5_loop_e3e4`
   writing `c2' = compressAndEncode 5 v'` (`160` B at `spF + 0x6680`) while preserving
   `sp = spF`, `x22 = ctPtr`, and `x29 = spF + 0x8830` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow pers_dup ptsTo ptsToU128 ptsToUninit
  regsOwn sepConj_assoc sepConj_elim_right sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyInvNtt vecDotNtt bytesToPoly16 compressAndEncode
  neonInvNttStage16 neonInvNttMontgomery16
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom cst8_off130Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom zetaAtom dup4x32 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx cst8_off130_word64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes poly16Bytes_length bytesToPoly16_poly16Bytes poly16Bytes_bytesToPoly16
  polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots neonInvNttStage16_size
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (HybridZeroRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot (DotDecVPost kyber_decaps_dot_v_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  InvVL2RegsPreserved InvVL4RegsPreserved decVL2_spec decVL4_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV1 (DecVUnrolledRegsPreserved decVUnrolled_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV (VEncPostRegsPreserved decVPost_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser5 (dec_ser5_loop_e3e4)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx kyberCtx_memcpy_uninit_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  roDataAtomLoaded_shiftAtomPl_eq checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b (
  ctx_decNeon spF_off_bnd bind_regs_head enter_dec_subAtom exit_dec_subAtom
  merge_uninit_sp ptsTo_merge4_512
)

/-! ## 1. Context, Size, & Address Helpers -/

private def vCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl

private theorem ctx_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl := by
  have hro : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  exact hro.trans (by dsimp only [KyberDecapsRodataCtx]; sep_cancel)

section ExtractCtx
attribute [local irreducible] Kyber1024LoadedCtx CodeAtomLoaded RODataAtomLoaded

private theorem extract_v_ctx (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ vCodeCtx pl ∗ Kyber1024LoadedCtx pl := by
  refine Entails.trans (AtomSep.extract_pers (ctx_decNeon pl)) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.extract_pers (ctx_zeta pl))) ?_
  dsimp only [vCodeCtx]; exact Entails.of_eq (by sep_perm)
end ExtractCtx

private theorem drop_v_ctx (pl : LinkPlacement) (Q : SepProp) : vCodeCtx pl ∗ Q ⊢ Q := by
  dsimp only [vCodeCtx]; exact sepConj_elim_right _ _

private theorem polyAdd_size (a b : Poly) : (polyAdd a b).size = 256 := by
  unfold polyAdd; exact Array.size_ofFn

private theorem sp_off_add (spF : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (spF + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = spF + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_u128_eq_le (a : BitVec 64) (v : BitVec 128) :
    ptsToU128 a .full v = ptsTo a .full (leBytes128 v) := rfl

/-! ## 2. Four Straight-Line Glue Steppers (`+0xc958`, `+0xc9f4`, `+0xe2d8`, `+0xe39c`) -/

private def decVL2PrepAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5670 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xc958 0x2c
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xc958 0x2c }

private theorem decVL2PrepAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decVL2PrepAtom 0xc958 = true := by decide +kernel

private def decVL4PrepAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5671 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xc9f4 0x28
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xc9f4 0x28 }

private theorem decVL4PrepAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decVL4PrepAtom 0xc9f4 = true := by decide +kernel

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

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off kyberDecapsNeonAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private def decVPostPrepBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xe2d8 0x38

private def decSer5PrepAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5673 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xe39c 0x48
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xe39c 0x48 }

private theorem decSer5PrepAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decSer5PrepAtom 0xe39c = true := by decide +kernel

private theorem ctx_ser5Prep (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decSer5PrepAtom.id 0xe39c
    Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded decSer5PrepAtom plSub ∗ RODataAtomLoaded cst8_off130Atom plSub := by
  intro plSub
  have hc : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded decSer5PrepAtom plSub :=
    (ctx_decNeon pl).trans (codeAtomLoaded_subAtom decSer5PrepAtom_ok)
  have hro0 : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hro : KyberDecapsRodataCtx pl ⊢ RODataAtomLoaded cst8_off130Atom plSub := by
    dsimp only [KyberDecapsRodataCtx, plSub]
    rw [roDataAtomLoaded_shiftAtomPl_eq]
    sep_cancel
  conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
  exact sepConj_mono hc (hro0.trans hro)

private theorem drop_ro_anywhere {A P Q : SepProp} (heq : P = A ∗ Q) : P ⊢ Q :=
  heq ▸ sepConj_elim_right A Q

section GlueSteps
attribute [local irreducible] Kyber1024LoadedCtx

private theorem step_dec_v_l2_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x22 = rb.x22 → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9 = pl.atomAddr zetaAtom.id + 248#64 → rb'.x10 = spF + 0x6f50#64 →
      rb'.x11.truncate 16 = 20159#16 → rb'.x12.truncate 16 = 62209#16 → rb'.x13.truncate 16 = 3329#16 →
      rb'.simd.v0 = dup8x16 1024#16 → rb'.simd.v1 = dup8x16 0xf2ff#16 →
      rb'.simd.v16 = 0x01000100050405040302030207060706#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc984#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc958#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decVL2PrepAtom.id 0xc958
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0xc958#64 = plSub.atomAddr decVL2PrepAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in, show rb = { rb with sp := spF } by cases rb; dsimp only at hrsp; subst hrsp; rfl]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl).trans
      (codeAtomLoaded_subAtom decVL2PrepAtom_ok))) ?_
  ntt768_chunk_steps to 0x2c
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_code fun rb' hrb' => ?_
  have hpc_out : plSub.atomAddr decVL2PrepAtom.id + 0x2c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0xc984#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  have hx9_out : rb'.x9 = pl.atomAddr zetaAtom.id + 248#64 := by
    have hres : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
      shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id decVL2PrepAtom.id zetaAtom.id 0xc958
    dsimp only [zetaAtom, lanon_20fd3809e27370e8d94213001821c248_0Atom] at hres
    subst hrb'; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [BitVec.add_zero, hres]; rfl
  rw [hpc_out]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded decVL2PrepAtom plSub) _) ?_
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) hx9_out (by subst hrb'; rfl)
      (by subst hrb'; dsimp only; decide) (by subst hrb'; dsimp only; decide)
      (by subst hrb'; dsimp only; decide) (by subst hrb'; dsimp only; decide)
      (by subst hrb'; dsimp only; decide) (by subst hrb'; rfl))

private theorem step_dec_v_l4_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x22 = rb.x22 → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9 = pl.atomAddr zetaAtom.id + 124#64 → rb'.x10 = spF + 0x6f50#64 →
      rb'.simd.v0 = dup8x16 62209#16 → rb'.simd.v1 = dup8x16 3329#16 →
      rb'.simd.v7 = 0x01000100010001000302030203020302#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xca1c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc9f4#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decVL4PrepAtom.id 0xc9f4
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0xc9f4#64 = plSub.atomAddr decVL4PrepAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in, show rb = { rb with sp := spF } by cases rb; dsimp only at hrsp; subst hrsp; rfl]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl).trans
      (codeAtomLoaded_subAtom decVL4PrepAtom_ok))) ?_
  ntt768_chunk_steps to 0x28
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_code fun rb' hrb' => ?_
  have hpc_out : plSub.atomAddr decVL4PrepAtom.id + 0x28#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0xca1c#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  have hx9_out : rb'.x9 = pl.atomAddr zetaAtom.id + 124#64 := by
    have hres : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
      shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id decVL4PrepAtom.id zetaAtom.id 0xc9f4
    dsimp only [zetaAtom, lanon_20fd3809e27370e8d94213001821c248_0Atom] at hres
    subst hrb'; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [BitVec.add_zero, hres]; rfl
  rw [hpc_out]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded decVL4PrepAtom plSub) _) ?_
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) hx9_out (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))

private theorem step_dec_v_post_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x7f70#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x22 = rb.x22 → rb'.x29 = rb.x29 →
      rb'.x8 = (spF + 0x7f70#64) + 16#64 →
      rb'.x9 = (spF + 0x6750#64) + 16#64 →
      rb'.x10 = (spF + 0x8170#64) + 16#64 →
      rb'.x11 = 16#64 →
      rb'.x12.truncate 16 = 1441#16 → rb'.x13.truncate 16 = 55457#16 →
      rb'.simd.v16 = dup8x16 3329#16 → rb'.simd.v17 = dup8x16 20159#16 →
      rb'.simd.v18 = dup8x16 1024#16 → rb'.simd.v19 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe310#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (spF + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsTo (spF + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe2d8#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗
        ptsTo (spF + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rw [show rb = { rb with sp := spF, x19 := spF + 0x7f70#64 }
      by cases rb; dsimp only at hrsp hx19; subst hrsp hx19; rfl]
  refine enter_dec_subAtom 5672 0xe2d8 0x38 decVPostPrepBytes (hbs := fast_slice_eq) ?_
  ntt768_chunk_steps to 0x38
  refine exit_dec_subAtom 5672 0xe2d8 0x38 0xe310 decVPostPrepBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb' hrb' => ?_
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; dsimp only; rw [BitVec.add_assoc]; rfl)
      (by subst hrb'; dsimp only; rw [BitVec.add_assoc]; rfl)
      (by subst hrb'; dsimp only; rw [BitVec.add_assoc]; rfl)
      (by subst hrb'; rfl) (by subst hrb'; dsimp only; decide) (by subst hrb'; dsimp only; decide)
      (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; dsimp only; decide) (by subst hrb'; dsimp only; decide))

private theorem step_dec_ser5_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrsp : rb.sp = spF)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x22 = rb.x22 → rb'.x29 = rb.x29 →
      rb'.x8 = 0#64 → rb'.x9 = (spF + 0x7f70#64) + 16#64 → rb'.x10 = spF + 0x6100#64 →
      rb'.simd.v0 = dup8x16 3329#16 → rb'.simd.v1 = dup4x32 0x001fffe0#32 →
      rb'.simd.v2 = dup8x16 0x001f#16 → rb'.simd.v3 = dup4x32 1664#32 →
      rb'.simd.v4 = dup4x32 10321340#32 →
      rb'.simd.v5 = 0x00000000000000000005000300010004#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe3e4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe39c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decSer5PrepAtom.id 0xe39c
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0xe39c#64 =
      plSub.atomAddr decSer5PrepAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in, show rb = { rb with sp := spF } by cases rb; dsimp only at hrsp; subst hrsp; rfl]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ Kyber1024LoadedCtx pl).trans (ctx_ser5Prep pl))) ?_
  ntt768_chunk_steps to 0x48
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd, cst8_off130_word64]
  refine bind_regs_code fun rb' hrb' => ?_
  have hpc_out : plSub.atomAddr decSer5PrepAtom.id + 0x48#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0xe3e4#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_out]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded decSer5PrepAtom plSub) _) ?_
  refine Reaches.mono_pre (drop_ro_anywhere (A := RODataAtomLoaded cst8_off130Atom plSub) (by sep_perm))
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; dsimp only; rw [BitVec.add_assoc]; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))

end GlueSteps

/-! ## 3. Stage 1 (`+0xc5a8 .. +0xe2d4`): `dot_dec_v` + `decVL2` + `decVL4` + `decVUnrolled` -/

section StageInvNtt
attribute [local irreducible]
  BitVec.add
  Kyber1024LoadedCtx CodeAtomLoaded RODataAtomLoaded polyVecSlots uninitSlots
  neonInvNttMontgomery16 neonInvNttStage16 vecDotNtt bytesToPoly16 leBytes128

private theorem step_decaps_v_invntt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF ctPtr : BitVec 64} {dT : Dfrac}
    {t0Bs t1Bs t2Bs t3Bs r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)}
    {tHat rHat : Array Poly} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrsp : rb.sp = spF) (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64) (hx12 : rb.x12 = spF + 0x7770#64)
    (hx19 : rb.x19 = spF + 0x30c0#64) (hx20 : rb.x20 = spF + 0x38e0#64)
    (hx22 : rb.x22 = ctPtr) (hx29 : rb.x29 = spF + 0x8830#64)
    (hv0 : rb.simd.v0 = 0#128) (hzRegs : HybridZeroRegs rb)
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (hr_b : PolyBounded16 4095 (bytesToPoly16 r0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 r2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r3Bs))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) (tHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t1Bs) (tHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t2Bs) (tHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t3Bs) (tHat.getD 3 zeroPoly))
    (hr_r : PolyRepresents (bytesToPoly16 r0Bs) (rHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r1Bs) (rHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r2Bs) (rHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r3Bs) (rHat.getD 3 zeroPoly))
    (hcont : ∀ (rbU : MachineRegs) (dot : Poly16),
      PolyBounded16 8704 dot →
      PolyRepresentsMontInv dot (vecDotNtt 4 tHat rHat) →
      rbU.sp = spF → rbU.x0 = spF + 0x7f70#64 → rbU.x1 = spF + 0x6f50#64 →
      rbU.x2 = 0x200#64 → rbU.x19 = spF + 0x7f70#64 →
      rbU.x22 = ctPtr → rbU.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe2d4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbU ∗
          ptsToUninit (spF + 0x90#64) 32 ∗ ptsToUninit (spF + 0x930#64) 96 ∗
          ptsTo (spF + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗ ptsToUninit (spF + 0x9a0#64) 64 ∗
          ptsTo (spF + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗ ptsToUninit (spF + 0x9f0#64) 16 ∗
          ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
          ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
          ptsToUninit (spF + 0x38e0#64) 0x800 ∗
          polyVecSlots (spF + 0x6f50#64) .full (neonInvNttMontgomery16 dot) ∗
          ptsToUninit (spF + 0x7770#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗
        ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
        ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
        ptsTo (spF + 0x38e0#64) .full r0Bs ∗ ptsTo (spF + 0x3ae0#64) .full r1Bs ∗
        ptsTo (spF + 0x3ce0#64) .full r2Bs ∗ ptsTo (spF + 0x3ee0#64) .full r3Bs ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗ R) post := by
  have ht1_off := sp_off_add spF 0x30c0 0x200 0x32c0; have ht2_off := sp_off_add spF 0x30c0 0x400 0x34c0
  have ht3_off := sp_off_add spF 0x30c0 0x600 0x36c0; have hr1_off := sp_off_add spF 0x38e0 0x200 0x3ae0
  have hr2_off := sp_off_add spF 0x38e0 0x400 0x3ce0; have hr3_off := sp_off_add spF 0x38e0 0x600 0x3ee0
  rw [← ht1_off, ← ht2_off, ← ht3_off, ← hr1_off, ← hr2_off, ← hr3_off]
  refine Reaches.mono_pre (sepConj_mono_left _ (extract_v_ctx pl)) ?_
  dsimp only [vCodeCtx]
  let dotTail : SepProp :=
    Kyber1024LoadedCtx pl ∗
    ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
    ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗ R
  refine Reaches.mono_pre
    (by dsimp only [dotTail]; rw [hrsp]; exact Entails.of_eq (by sep_perm))
    (kyber_decaps_dot_v_ok (aBase := spF + 0x30c0#64) (bBase := spF + 0x38e0#64)
      (dA := dT) (dB := .full) (fa := tHat) (fb := rHat) (R := dotTail)
      (hrsp ▸ hsp_al) hx8 hx9 hx10 hx11 (hrsp.symm ▸ hx12) hx19 hx20 hv0 hzRegs
      ht_len.1 ht_len.2.1 ht_len.2.2.1 ht_len.2.2.2 hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2
      ht_b.1 ht_b.2.1 ht_b.2.2.1 ht_b.2.2.2 hr_b.1 hr_b.2.1 hr_b.2.2.1 hr_b.2.2.2
      ht_r.1 ht_r.2.1 ht_r.2.2.1 ht_r.2.2.2 hr_r.1 hr_r.2.1 hr_r.2.2.1 hr_r.2.2.2
      fun rb1 outBs hdot hout_len _ hdot_b hdot_r => ?_)
  have hdotf := hdot; simp only [DotDecVPost] at hdotf
  have hsp1 : rb1.sp = spF := by simp [hdotf, hrsp]
  have hx22_1 : rb1.x22 = ctPtr := by simp [hdotf, hx22]
  have hx29_1 : rb1.x29 = spF + 0x8830#64 := by simp [hdotf, hx29]
  rw [hsp1, ht1_off, ht2_off, ht3_off, hr1_off, hr2_off, hr3_off]
  let dot := bytesToPoly16 outBs
  have hout_slots : ptsTo (spF + 0x6f50#64) .full outBs = polyVecSlots (spF + 0x6f50#64) .full dot := by
    rw [← poly16Bytes_bytesToPoly16 hout_len, ptsTo_poly16Bytes_eq_polyVecSlots]
  -- Merge and demote `r0Bs..r3Bs` at `spF + 0x38e0..0x40e0` (`2048` B) right after `dot_dec_v`
  have hrMerge := (ptsTo_merge4_512 spF 0x38e0 hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2).symm
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hrMerge
  rw [hout_slots]; dsimp only [dotTail]
  refine Reaches.mono_pre
    (P' := (ptsTo (spF + 0x38e0#64) .full r0Bs ∗ ptsTo (spF + 0x3ae0#64) .full r1Bs ∗
            ptsTo (spF + 0x3ce0#64) .full r2Bs ∗ ptsTo (spF + 0x3ee0#64) .full r3Bs) ∗
           (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb1 ∗
            ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
            ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
            ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
            ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
            polyVecSlots (spF + 0x6f50#64) .full dot ∗
            ptsToUninit (spF + 0x930#64) 208 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗
            Kyber1024LoadedCtx pl ∗ R))
    (Entails.of_eq (by sep_perm)) ?_
  rw [hrMerge]
  refine forget_ptsTo_at (addr := spF + 0x38e0#64) (bs := r0Bs ++ r1Bs ++ r2Bs ++ r3Bs) ?_
  rw [show (r0Bs ++ r1Bs ++ r2Bs ++ r3Bs).length = 0x800 by
    simp [hr_len.1, hr_len.2.1, hr_len.2.2.1, hr_len.2.2.2]]
  let midRest : SepProp :=
    ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
    ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
    ptsToUninit (spF + 0x38e0#64) 0x800 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗
    Kyber1024LoadedCtx pl ∗ R
  -- `+0xc958 .. +0xc984` (`decVL2PrepAtom`) + `+0xc984 .. +0xc9f4` (`decVL2_spec`)
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [midRest]; sep_perm))
    (step_dec_v_l2_prep rb1 hsp_al hsp1
      (R := RODataAtomLoaded zetaAtom pl ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
        polyVecSlots (spF + 0x6f50#64) .full dot ∗ ptsToUninit (spF + 0x930#64) 208 ∗ midRest)
      fun rb2 hsp2 hx22_2 hx29_2 hx8_2 hx9_2 hx10_2 hw11_2 hw12_2 hw13_2 hv0_2 hv1_2 hv16_2 => ?_)
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (decVL2_spec onExit pl (spF + 0x6f50#64) dot hdot_b.1 rb2
      (ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
       ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
       ptsToUninit (spF + 0x930#64) 208 ∗ midRest) post
      hx8_2 hx9_2 hx10_2 hw11_2 hw12_2 hw13_2 hv0_2 hv1_2 hv16_2
      fun rb3 hp3 _ _ _ => ?_)
  have hp3f := hp3; simp only [InvVL2RegsPreserved] at hp3f
  have hsp3 : rb3.sp = spF := by simp [hp3f, hsp2]
  have hx22_3 : rb3.x22 = ctPtr := by simp [hp3f, hx22_2, hx22_1]
  have hx29_3 : rb3.x29 = spF + 0x8830#64 := by simp [hp3f, hx29_2, hx29_1]
  let p1 := (neonInvNttStage16 2 127 true dot).1
  -- `+0xc9f4 .. +0xca1c` (`decVL4PrepAtom`) + `+0xca1c .. +0xca74` (`decVL4_spec`)
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [p1]; sep_perm))
    (step_dec_v_l4_prep rb3 hsp_al hsp3
      (R := RODataAtomLoaded zetaAtom pl ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        polyVecSlots (spF + 0x6f50#64) .full p1 ∗ ptsToUninit (spF + 0x930#64) 208 ∗ midRest)
      fun rb4 hsp4 hx22_4 hx29_4 hx8_4 hx9_4 hx10_4 hv0_4 hv1_4 hv7_4 => ?_)
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (decVL4_spec onExit pl (spF + 0x6f50#64) p1
      (neonInvNttStage16_size hdot_b.1 (by decide) (by decide)) rb4
      (ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
       ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
       ptsToUninit (spF + 0x930#64) 208 ∗ midRest) post
      hx8_4 hx9_4 hx10_4 hv0_4 hv1_4 hv7_4
      fun rb5 hp5 _ _ _ => ?_)
  have hp5f := hp5; simp only [InvVL4RegsPreserved] at hp5f
  have hsp5 : rb5.sp = spF := by simp [hp5f, hsp4]
  have hx22_5 : rb5.x22 = ctPtr := by simp [hp5f, hx22_4, hx22_3]
  have hx29_5 : rb5.x29 = spF + 0x8830#64 := by simp [hp5f, hx29_4, hx29_3]
  -- Demote `0x90` & `0xa0` (`32` B) and split `0x930` (`208 = 96 + 112` B) for `decVUnrolled_spec`
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
           ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
           (vCodeCtx pl ∗ regsOwn rb5 ∗
            polyVecSlots (spF + 0x6f50#64) .full (neonInvNttStage16 4 63 false p1).1 ∗
            ptsToUninit (spF + 0x930#64) 208 ∗ midRest))
    (Entails.of_eq (by dsimp only [vCodeCtx]; sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF + 0x90#64)
    (bs := leBytes128 0x01000100010001000302030203020302#128) ?_
  refine forget_ptsTo_at (addr := spF + 0xa0#64)
    (bs := leBytes128 0x01000100050405040302030207060706#128) ?_
  rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]
  refine merge_uninit_sp spF 0x90 16 16 0xa0 32 rfl rfl (by decide) ?_
  have h930_split : ptsToUninit (spF + 0x930#64) 208 =
      (ptsToUninit (spF + 0x930#64) 96 ∗ uninitSlots spF 0x990 16 7) := by
    rw [sp_uninit_split spF 0x930 96 112, ptsToUninit_eq_uninitSlots spF 0x990 16 7 (by decide)]
  rw [h930_split]
  dsimp only [vCodeCtx]
  refine Reaches.mono_pre
    (by rw [hsp5]; exact Entails.of_eq (by sep_perm))
    (decVUnrolled_spec onExit pl dot hdot_b.1 rb5
      (RODataAtomLoaded zetaAtom pl ∗ ptsToUninit (spF + 0x90#64) 32 ∗
       ptsToUninit (spF + 0x930#64) 96 ∗ midRest) post
      (hsp5 ▸ hsp_al) fun rbU hpU hx0U hx1U hx2U hx19U => ?_)
  have hpUf := hpU; simp only [DecVUnrolledRegsPreserved] at hpUf
  have hspU : rbU.sp = spF := by simp [hpUf, hsp5]
  have hx22U : rbU.x22 = ctPtr := by simp [hpUf, hx22_5]
  have hx29U : rbU.x29 = spF + 0x8830#64 := by simp [hpUf, hx29_5]
  rw [hsp5, ptsTo_u128_eq_le (spF + 0x990#64), ptsTo_u128_eq_le (spF + 0x9e0#64),
      ← ptsToUninit_eq_uninitSlots spF 0x9a0 16 4 (by decide)]
  refine Reaches.mono_pre
    (P' := vCodeCtx pl ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbU ∗
        ptsToUninit (spF + 0x90#64) 32 ∗ ptsToUninit (spF + 0x930#64) 96 ∗
        ptsTo (spF + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗
        ptsToUninit (spF + 0x9a0#64) 64 ∗
        ptsTo (spF + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
        ptsToUninit (spF + 0x9f0#64) 16 ∗
        ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
        ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
        ptsToUninit (spF + 0x38e0#64) 0x800 ∗
        polyVecSlots (spF + 0x6f50#64) .full (neonInvNttMontgomery16 dot) ∗
        ptsToUninit (spF + 0x7770#64) 512 ∗ R))
    (Entails.of_eq (by dsimp only [vCodeCtx, midRest]; sep_perm)) ?_
  exact Reaches.mono_pre (drop_v_ctx pl _)
    (hcont rbU dot hdot_b hdot_r hspU (hsp5 ▸ hx0U) (hsp5 ▸ hx1U) hx2U (hsp5 ▸ hx19U) hx22U hx29U)

end StageInvNtt

/-! ## 4. Full `step_decaps_v_and_c2` (`+0xc5a8 .. +0xe544`) -/

section StageFull
attribute [local irreducible]
  BitVec.add
  Kyber1024LoadedCtx polyVecSlots poly16Bytes neonInvNttMontgomery16
  polyAdd polyInvNtt vecDotNtt bytesToPoly16 compressAndEncode leBytes128

/-- Steps `kyberDecapsNeonAtom` `+0xc5a8 .. +0xe544`: computes `v' = NTT⁻¹(t̂ᵀ ∘ r̂') + e₂ + mPoly`
    and serializes `c2' = compressAndEncode 5 v'` (`160` B at `spF + 0x6680`), demoting all
    temporary `v'` scratch buffers and preserving `sp = spF`, `x22 = ctPtr`, `x29 = spF + 0x8830`. -/
theorem step_decaps_v_and_c2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (rb : MachineRegs) {spF ctPtr : BitVec 64} {dT : Dfrac}
    {t0Bs t1Bs t2Bs t3Bs r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)}
    {e2Poly mPoly16 : Poly16} {tHat rHat : Array Poly} {e2Spec mSpec : Poly}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hrsp : rb.sp = spF) (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64) (hx12 : rb.x12 = spF + 0x7770#64)
    (hx19 : rb.x19 = spF + 0x30c0#64) (hx20 : rb.x20 = spF + 0x38e0#64)
    (hx22 : rb.x22 = ctPtr) (hx29 : rb.x29 = spF + 0x8830#64)
    (hv0 : rb.simd.v0 = 0#128) (hzRegs : HybridZeroRegs rb)
    (ht_len : t0Bs.length = 512 ∧ t1Bs.length = 512 ∧ t2Bs.length = 512 ∧ t3Bs.length = 512)
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (ht_b : PolyBounded16 4095 (bytesToPoly16 t0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 t2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 t3Bs))
    (hr_b : PolyBounded16 4095 (bytesToPoly16 r0Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r1Bs) ∧
            PolyBounded16 4095 (bytesToPoly16 r2Bs) ∧ PolyBounded16 4095 (bytesToPoly16 r3Bs))
    (ht_r : PolyRepresents (bytesToPoly16 t0Bs) (tHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t1Bs) (tHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t2Bs) (tHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 t3Bs) (tHat.getD 3 zeroPoly))
    (hr_r : PolyRepresents (bytesToPoly16 r0Bs) (rHat.getD 0 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r1Bs) (rHat.getD 1 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r2Bs) (rHat.getD 2 zeroPoly) ∧
            PolyRepresents (bytesToPoly16 r3Bs) (rHat.getD 3 zeroPoly))
    (he2_b : PolyBounded16 2 e2Poly) (he2_r : PolyRepresents e2Poly e2Spec)
    (hm_b : PolyBounded16 1665 mPoly16) (hm_r : PolyRepresents mPoly16 mSpec)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x22 = ctPtr → rbOut.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x90#64) 32 ∗ ptsToUninit (spF + 0x930#64) 208 ∗
          ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
          ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
          ptsToUninit (spF + 0x38e0#64) 0x800 ∗
          ptsTo (spF + 0x6680#64) .full
            (compressAndEncode 5 (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mSpec)) ∗
          ptsToUninit (spF + 0x6750#64) 512 ∗ ptsToUninit (spF + 0x6f50#64) 512 ∗
          ptsToUninit (spF + 0x7770#64) 512 ∗ ptsToUninit (spF + 0x7f70#64) 0x400 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x90#64) .full (leBytes128 0x01000100010001000302030203020302#128) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗
        ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
        ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
        ptsTo (spF + 0x38e0#64) .full r0Bs ∗ ptsTo (spF + 0x3ae0#64) .full r1Bs ∗
        ptsTo (spF + 0x3ce0#64) .full r2Bs ∗ ptsTo (spF + 0x3ee0#64) .full r3Bs ∗
        ptsToUninit (spF + 0x6680#64) 160 ∗ polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗
        ptsToUninit (spF + 0x7f70#64) 512 ∗ polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ R) post := by
  let postFrame : SepProp :=
    StackBelow spF 1136 ∗ ptsToUninit (spF + 0x6680#64) 160 ∗
    polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗
    ptsToUninit (spF + 0x7f70#64) 512 ∗ polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ R
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [postFrame]; sep_perm))
    (step_decaps_v_invntt rb (dT := dT) (R := postFrame) hsp_al
      hrsp hx8 hx9 hx10 hx11 hx12 hx19 hx20 hx22 hx29 hv0 hzRegs
      ht_len hr_len ht_b hr_b ht_r hr_r
      fun rbU dot hdot_b hdot_r hspU hx0U hx1U hx2U hx19U hx22U hx29U => ?_)
  dsimp only [postFrame]
  -- 1. `+0xe2d4 .. +0xe2d8`: `bl memcpy(spF + 0x7f70, spF + 0x6f50, 512)`
  let invBs := poly16Bytes (neonInvNttMontgomery16 dot)
  have hinv_len : invBs.length = 512 := poly16Bytes_length _
  rw [← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x6f50#64) .full (neonInvNttMontgomery16 dot)]
  let mcFrame : SepProp :=
    ptsToUninit (spF + 0x90#64) 32 ∗ ptsToUninit (spF + 0x930#64) 96 ∗
    ptsTo (spF + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗
    ptsToUninit (spF + 0x9a0#64) 64 ∗
    ptsTo (spF + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
    ptsToUninit (spF + 0x9f0#64) 16 ∗
    ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
    ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
    ptsToUninit (spF + 0x38e0#64) 0x800 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗
    ptsToUninit (spF + 0x6680#64) 160 ∗ polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗
    polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbU ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7f70#64) 512 ∗
        ptsTo (spF + 0x6f50#64) .full invBs ∗ mcFrame))
    (Entails.of_eq (by dsimp only [mcFrame, invBs]; sep_perm)) ?_
  refine step_call26_kyber (cap := 1136) (Frame := mcFrame)
    (r := { offset := 0xe2d4, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 .full invBs)
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xe2d4) rfl
    (kyberCtx_memcpy_uninit_ok hpl .full invBs)
    (hndef := rfl) (hw0 := fast_call26_word) (hsp := by rw [hspU]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      rw [hspU, hx0U, hx1U, hx2U, show (0x200#64 : BitVec 64).toNat = 512 from rfl]
      have hφ : invBs.length = 512 ∧
          (spF + 0x7f70#64).toNat + 512 ≤ 2 ^ 64 ∧ (spF + 0x6f50#64).toNat + 512 ≤ 2 ^ 64 :=
        ⟨hinv_len, spF_off_bnd hsp_va 0x7f70 512, spF_off_bnd hsp_va 0x6f50 512⟩
      sep_frame)
    (hcont := fun rbM hcsM => ?_)
  dsimp only [memcpyUninitSpec, mcFrame]
  apply Reaches.assert_pure (φ := rbM.x0 = rbU.x0) (by sep_cancel); intro _
  refine Reaches.mono_pre
    (P' := ptsTo rbU.x1 .full invBs ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM ∗ StackBelow rbU.sp 1136 ∗ ptsTo rbU.x0 .full invBs ∗
        ptsToUninit (spF + 0x90#64) 32 ∗ ptsToUninit (spF + 0x930#64) 96 ∗
        ptsTo (spF + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗ ptsToUninit (spF + 0x9a0#64) 64 ∗
        ptsTo (spF + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗ ptsToUninit (spF + 0x9f0#64) 16 ∗
        ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
        ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
        ptsToUninit (spF + 0x38e0#64) 0x800 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗
        ptsToUninit (spF + 0x6680#64) 160 ∗ polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗
        polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ R))
    (by sep_cancel) ?_
  rw [hspU, hx0U, hx1U]
  refine forget_ptsTo_at (addr := spF + 0x6f50#64) (bs := invBs) ?_
  rw [hinv_len]; dsimp only [invBs, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7f70#64) .full (neonInvNttMontgomery16 dot)]
  have hspM : rbM.sp = spF := hcsM.sp_eq.trans hspU
  have hx19M : rbM.x19 = spF + 0x7f70#64 := hcsM.x19_eq.trans hx19U
  have hx22M : rbM.x22 = ctPtr := hcsM.x22_eq.trans hx22U
  have hx29M : rbM.x29 = spF + 0x8830#64 := hcsM.x29_eq.trans hx29U
  -- 2. `+0xe2d8 .. +0xe310` (`step_dec_v_post_prep`) & demote `[0x930..0xa00)` (`208` B)
  let postTail : SepProp :=
    StackBelow spF 1136 ∗ ptsToUninit (spF + 0x90#64) 32 ∗
    ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
    ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
    ptsToUninit (spF + 0x38e0#64) 0x800 ∗ ptsToUninit (spF + 0x6f50#64) 512 ∗
    ptsToUninit (spF + 0x7770#64) 512 ∗ ptsToUninit (spF + 0x6680#64) 160 ∗ R
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [postTail]; sep_perm))
    (step_dec_v_post_prep rbM hsp_al hspM hx19M
      (R := ptsToUninit (spF + 0x930#64) 96 ∗ ptsToUninit (spF + 0x9a0#64) 64 ∗ ptsToUninit (spF + 0x9f0#64) 16 ∗
        polyVecSlots (spF + 0x7f70#64) .full (neonInvNttMontgomery16 dot) ∗
        polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗ postTail)
      fun rbP0 hspP0 hx22P0 hx29P0 hx8P0 hx9P0 hx10P0 hx11P0 hw12P0 hw13P0 hv16P0 hv17P0 hv18P0 hv19P0 => ?_)
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x990#64) .full (leBytes128 (dup8x16 20159#16)) ∗
      ptsTo (spF + 0x9e0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
      (ptsToUninit (spF + 0x930#64) 96 ∗ ptsToUninit (spF + 0x9a0#64) 64 ∗ ptsToUninit (spF + 0x9f0#64) 16 ∗
        Kyber1024LoadedCtx pl ∗ regsOwn rbP0 ∗ polyVecSlots (spF + 0x7f70#64) .full (neonInvNttMontgomery16 dot) ∗
        polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗ postTail))
    (Entails.of_eq (by sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF + 0x990#64) (bs := leBytes128 (dup8x16 20159#16)) ?_
  refine forget_ptsTo_at (addr := spF + 0x9e0#64) (bs := leBytes128 (dup8x16 3329#16)) ?_
  rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]
  refine merge_uninit_sp spF 0x9e0 16 16 0x9f0 32 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x9a0 64 32 0x9e0 96 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x990 16 96 0x9a0 112 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x930 96 112 0x990 208 rfl rfl (by decide) ?_
  -- 3. `+0xe310 .. +0xe39c` (`decVPost_spec`)
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl ∗ Kyber1024LoadedCtx pl :=
    AtomSep.extract_pers (ctx_decNeon pl)
  refine Reaches.mono_pre (Entails.trans (Entails.of_eq (by sep_perm)) (sepConj_mono_left _ hcode)) ?_
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (decVPost_spec onExit pl (spF + 0x7f70#64) (spF + 0x8170#64) (spF + 0x6750#64) .full .full
      dot e2Poly mPoly16 tHat rHat e2Spec mSpec hdot_b hdot_r he2_b he2_r hm_b hm_r rbP0
      (Kyber1024LoadedCtx pl ∗ ptsToUninit (spF + 0x930#64) 208 ∗ postTail) post
      hx8P0 hx9P0 hx10P0 hx11P0 hw12P0 hw13P0 hv16P0 hv17P0 hv18P0 hv19P0
      fun rbP1 hpP1 _ _ _ _ hvOut_b hvOut_r => ?_)
  have hpP1f := hpP1; simp only [VEncPostRegsPreserved] at hpP1f
  have hspP1 : rbP1.sp = spF := by simp [hpP1f, hspP0]
  have hx22P1 : rbP1.x22 = ctPtr := by simp [hpP1f, hx22P0, hx22M]
  have hx29P1 : rbP1.x29 = spF + 0x8830#64 := by simp [hpP1f, hx29P0, hx29M]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded kyberDecapsNeonAtom pl) _) ?_
  generalize hvOut_eq : Ntt1024InvBase.vEncPostPoly16 (neonInvNttMontgomery16 dot) e2Poly mPoly16 = vOut
    at hvOut_b hvOut_r ⊢
  rw [← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x7f70#64) .full vOut,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x8170#64) .full e2Poly,
      ← ptsTo_poly16Bytes_eq_polyVecSlots (spF + 0x6750#64) .full mPoly16]
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x8170#64) .full (poly16Bytes e2Poly) ∗ ptsTo (spF + 0x6750#64) .full (poly16Bytes mPoly16) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbP1 ∗ ptsTo (spF + 0x7f70#64) .full (poly16Bytes vOut) ∗
        ptsToUninit (spF + 0x930#64) 208 ∗ postTail))
    (Entails.of_eq (by sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF + 0x8170#64) (bs := poly16Bytes e2Poly) ?_
  refine forget_ptsTo_at (addr := spF + 0x6750#64) (bs := poly16Bytes mPoly16) ?_
  rw [poly16Bytes_length, poly16Bytes_length]
  -- 4. `+0xe39c .. +0xe3e4` (`step_dec_ser5_prep`) + `+0xe3e4 .. +0xe544` (`dec_ser5_loop_e3e4`)
  dsimp only [postTail]
  let ser5Tail : SepProp :=
    ptsToUninit (spF + 0x8170#64) 512 ∗ ptsToUninit (spF + 0x6750#64) 512 ∗ ptsToUninit (spF + 0x930#64) 208 ∗
    StackBelow spF 1136 ∗ ptsToUninit (spF + 0x90#64) 32 ∗
    ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
    ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
    ptsToUninit (spF + 0x38e0#64) 0x800 ∗ ptsToUninit (spF + 0x6f50#64) 512 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗ R
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [ser5Tail]; sep_perm))
    (step_dec_ser5_prep rbP1 hspP1
      (R := ptsTo (spF + 0x7f70#64) .full (poly16Bytes vOut) ∗ ptsToUninit (spF + 0x6680#64) 160 ∗ ser5Tail)
      fun rbS0 hspS0 hx22S0 hx29S0 hx8S0 hx9S0 hx10S0 hv0S0 hv1S0 hv2S0 hv3S0 hv4S0 hv5S0 => ?_)
  let vSpec := polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mSpec
  have hv_poly : bytesToPoly16 (poly16Bytes vOut) = vOut := bytesToPoly16_poly16Bytes hvOut_b.1
  have h1664 : (1664 : Int) < 3329 := by decide
  have h6680 := sp_off_add spF 0x6100 0x580 0x6680
  rw [← h6680]
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (dec_ser5_loop_e3e4 (ctx := Kyber1024LoadedCtx pl) (R := ser5Tail) (ctx_decNeon pl)
      (rb := rbS0) (inPtr := spF + 0x7f70#64) (outBase := spF + 0x6100#64) (dq := .full)
      (bs := poly16Bytes vOut) (f := vSpec) (B := 1664)
      (poly16Bytes_length vOut) (polyAdd_size _ _) h1664
      (hv_poly.symm ▸ hvOut_b) (hv_poly.symm ▸ hvOut_r)
      hx8S0 hx9S0 hx10S0 hv0S0 hv1S0 hv2S0 hv3S0 hv4S0 hv5S0
      fun rbOut hclob => ?_)
  rcases hclob with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrbOut⟩
  have hspOut : rbOut.sp = spF := by rw [hrbOut]; exact hspS0
  have hx22Out : rbOut.x22 = ctPtr := by rw [hrbOut]; exact hx22S0.trans hx22P1
  have hx29Out : rbOut.x29 = spF + 0x8830#64 := by rw [hrbOut]; exact hx29S0.trans hx29P1
  rw [h6680]; dsimp only [ser5Tail]
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x7f70#64) .full (poly16Bytes vOut) ∗
      (ptsToUninit (spF + 0x8170#64) 512 ∗
        Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x90#64) 32 ∗ ptsToUninit (spF + 0x930#64) 208 ∗
        ptsTo (spF + 0x30c0#64) dT t0Bs ∗ ptsTo (spF + 0x32c0#64) dT t1Bs ∗
        ptsTo (spF + 0x34c0#64) dT t2Bs ∗ ptsTo (spF + 0x36c0#64) dT t3Bs ∗
        ptsToUninit (spF + 0x38e0#64) 0x800 ∗
        ptsTo (spF + 0x6680#64) .full (compressAndEncode 5 vSpec) ∗
        ptsToUninit (spF + 0x6750#64) 512 ∗ ptsToUninit (spF + 0x6f50#64) 512 ∗
        ptsToUninit (spF + 0x7770#64) 512 ∗ R))
    (Entails.of_eq (by sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF + 0x7f70#64) (bs := poly16Bytes vOut) ?_
  rw [poly16Bytes_length]
  refine merge_uninit_sp spF 0x7f70 512 512 0x8170 0x400 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (Entails.of_eq (by dsimp only [vSpec]; sep_perm))
    (hcont rbOut hspOut hx22Out hx29Out)

end StageFull

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1
