/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw

/-!
# `skPke` 3-Polynomial Raw `deserialize_12` Segment (`+0x00e8 .. +0x040c`) (`Decaps768DecodeSk`)

Verifies `[0x00e8 .. 0x040c]` on `decapsulateNeonAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeSk

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow
  emp ptsTo ptsToUninit ptsToUninit_add ptsTo_append regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement relocSiteAt step_atom_call26_frameX30)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX30)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off3c0Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 byteDecodeMod bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
  (subRelId subAtomRel shiftPlSub)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom decapsulateNeonAtom_len Decaps768Placement Decaps768LoadedCtx
   decapsCtx_memset_uninit_ok decapsCtx_memcpy_uninit_ok reaches_with_subCtx reaches_forget_ptsTo
   poly16ToBytes poly16ToBytes_bytesToPoly16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
  (DecodeSubCtx decapsCtx_neonCode decapsCtx_decodeSubCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
  (reaches_of_cur_regs reaches_frame sp_off_bnd subslice_rel_ok segSkPre0 segSkZeroEnd)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
  (subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots ptsToUninit_eq_uninitSlots dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (slots16 reaches_restore_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
  (deser12RawPairAt polyPairPrefixBytes polyPairPrefixBytes_length deser12RawPoly_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
  (ptsTo_focus_slice24_4 slice24_sublengths uninitSlots_step32
   ptsTo_polyPairPrefixBytes_snoc32 ptsToUninit512_init_pairs
   cmp512_bne_lt15 cmp512_bne_eq15 atomsep_tbl1_eq atomsep_ushl8h_eq mask_0x0fff_128_eq)

/-! ## 3. `skPke` 3-Polynomial Raw `deserialize_12` (`+0x00e8 .. +0x040c`) -/

private def segZero2ed0 : CodeAtom := subAtom 536 (kyber_slice_bytes% decapsulateNeonAtom 0x010c 0x0080)
private theorem segZero2ed0_len : segZero2ed0.bytes.length = 0x80 := rfl
private theorem segZero2ed0_norel : segZero2ed0.relocs = [] := rfl
private theorem segZero2ed0_al : Nat.max segZero2ed0.align 4 % 4 = 0 := rfl

private def raw12Loop0Atom : CodeAtom := subAtom 537 (kyber_slice_bytes% decapsulateNeonAtom 0x018c 0x0048)
private theorem raw12Loop0_len : raw12Loop0Atom.bytes.length = 0x48 := rfl
private theorem raw12Loop0_norel : raw12Loop0Atom.relocs = [] := rfl
private theorem raw12Loop0_al : Nat.max raw12Loop0Atom.align 4 % 4 = 0 := rfl

private def segSkPre1 : CodeAtom := subAtom 539 (kyber_slice_bytes% decapsulateNeonAtom 0x01f8 0x0010)

private def raw12Loop1Atom : CodeAtom := subAtom 540 (kyber_slice_bytes% decapsulateNeonAtom 0x0288 0x0048)
private theorem raw12Loop1_len : raw12Loop1Atom.bytes.length = 0x48 := rfl
private theorem raw12Loop1_norel : raw12Loop1Atom.relocs = [] := rfl
private theorem raw12Loop1_al : Nat.max raw12Loop1Atom.align 4 % 4 = 0 := rfl

private def segSkPre2 : CodeAtom := subAtom 542 (kyber_slice_bytes% decapsulateNeonAtom 0x02f4 0x0018)

private def raw12Loop2Atom : CodeAtom := subAtom 543 (kyber_slice_bytes% decapsulateNeonAtom 0x038c 0x0048)
private theorem raw12Loop2_len : raw12Loop2Atom.bytes.length = 0x48 := rfl
private theorem raw12Loop2_norel : raw12Loop2Atom.relocs = [] := rfl
private theorem raw12Loop2_al : Nat.max raw12Loop2Atom.align 4 % 4 = 0 := rfl

attribute [local irreducible] Decaps768LoadedCtx

private theorem step_zero_2ed0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (start endOff : Nat)
    (hbs : segZero2ed0.bytes = (decapsulateNeonAtom.bytes.drop start).take 0x80 := by decide)
    (hrel : decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + 0x80 ≤ r.offset)) = true := by decide)
    (hstart4 : start % 4 = 0 := by decide) (hbnd : start + 0x80 ≤ 56724 := by decide)
    (hend : start + 0x80 = endOff := by decide)
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp : rb.sp = sp) (hv1 : rb.simd.v1 = 0#128)
    (hcont : Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗ R) post := by
  let plSub := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
  have hSub : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segZero2ed0 plSub :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := start) (len := 0x80)
        hbs (by decide) hstart4 (by decide) hbnd hrel)
  refine reaches_with_subCtx hSub ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start = plSub.atomAddr segZero2ed0.id from rfl]
  subst hsp
  have hsplit := ptsToUninit_eq_uninitSlots rb.sp 0x2ed0 16 32 (by decide)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segZero2ed0 plSub ∗ regsOwn rb ∗ uninitSlots rb.sp 0x2ed0 16 32 ∗ (Decaps768LoadedCtx pl ∗ R))
    (by rw [← hsplit]; sep_cancel) ?_
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn _ => rw [show rb = { rb with simd := { rb.simd with v1 := 0#128 } } by
    cases rb; rename_i simd; cases simd; dsimp only at hv1 ⊢; subst hv1; rfl]
  sym_kyber_seg segZero2ed0 segZero2ed0_len segZero2ed0_norel segZero2ed0_al to 0x80
  have hrb_restore : { rb with simd := { rb.simd with v1 := 0#128 } } = rb := by
    cases rb; rename_i simd; cases simd; dsimp only at hv1 ⊢; subst hv1; rfl
  rw [hrb_restore, show plSub.atomAddr segZero2ed0.id + 0x80#64 =
      pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff by
    dsimp [plSub, shiftPl]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]]
  refine Reaches.mono_pre
    (P' := slots16 rb.sp 0x2ed0 (List.replicate 32 0#128) ∗ (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R))
    (by dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_cancel) ?_
  refine reaches_restore_slots16 0x2ed0 (List.replicate 32 0#128) (by decide) ?_
  exact Reaches.mono_pre (by sep_cancel) hcont

private theorem raw12Loop0_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v1 v2,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x9 := dstPtr,
        x10 := srcPtr + BitVec.ofNat 64 (24 * c), x11 := t0, x12 := t1, pstate := nz,
        simd := { rb0.simd with v1 := v1, v2 := v2 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x9 := dstPtr,
          x10 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)), x11 := t0, x12 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr raw12Loop0Atom.id + 0#64)
        (CodeAtomLoaded raw12Loop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := 0x200#64, x9 := dstPtr, x10 := srcPtr + 384#64,
          x11 := t0, x12 := t1, pstate := nz, simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr raw12Loop0Atom.id + 0x48#64)
        (CodeAtomLoaded raw12Loop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr raw12Loop0Atom.id + 0#64)
      (CodeAtomLoaded raw12Loop0Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v1, v2, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv3]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg raw12Loop0Atom raw12Loop0_len raw12Loop0_norel raw12Loop0_al to 0x44
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12RawPairAt bs) c hc
  dsimp only [deser12RawPairAt, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; let_goal_rb rbNext
    exact Reaches.mono_pre (by sep_perm) (htaken hc15 rbNext ⟨rbNext.x11, rbNext.x12, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by
        dsimp +zetaDelta only [rbNext]
        rw [hv0, hv3, ← BitVec.ofNat_add (32 * c) 32, show 32 * c + 32 = 32 * (c + 1) by omega,
            show 24 * c + 24 = 24 * (c + 1) by omega]⟩)
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = emp from rfl]
    let_goal_rb rbNext
    exact Reaches.mono_pre (by sep_perm) (hdone rfl rbNext ⟨rbNext.x11, rbNext.x12, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv3]; rfl⟩)

private theorem raw12Loop1_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v1 v2,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x9 := t0, x10 := t1,
        x19 := srcPtr + BitVec.ofNat 64 (24 * c), x20 := dstPtr, pstate := nz,
        simd := { rb0.simd with v1 := v1, v2 := v2 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x9 := t0, x10 := t1,
          x19 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)), x20 := dstPtr, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr raw12Loop1Atom.id + 0#64)
        (CodeAtomLoaded raw12Loop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := 0x200#64, x9 := t0, x10 := t1,
          x19 := srcPtr + 384#64, x20 := dstPtr, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr raw12Loop1Atom.id + 0x48#64)
        (CodeAtomLoaded raw12Loop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr raw12Loop1Atom.id + 0#64)
      (CodeAtomLoaded raw12Loop1Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v1, v2, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv3]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg raw12Loop1Atom raw12Loop1_len raw12Loop1_norel raw12Loop1_al to 0x44
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12RawPairAt bs) c hc
  dsimp only [deser12RawPairAt, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; let_goal_rb rbNext
    exact Reaches.mono_pre (by sep_perm) (htaken hc15 rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by
        dsimp +zetaDelta only [rbNext]
        rw [hv0, hv3, ← BitVec.ofNat_add (32 * c) 32, show 32 * c + 32 = 32 * (c + 1) by omega,
            show 24 * c + 24 = 24 * (c + 1) by omega]⟩)
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = emp from rfl]
    let_goal_rb rbNext
    exact Reaches.mono_pre (by sep_perm) (hdone rfl rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv3]; rfl⟩)

private theorem raw12Loop2_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v1 v2,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c),
        x9 := srcPtr + BitVec.ofNat 64 (24 * c), x10 := t0, x11 := t1,
        x19 := dstPtr, pstate := nz, simd := { rb0.simd with v1 := v1, v2 := v2 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)),
          x9 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)), x10 := t0, x11 := t1,
          x19 := dstPtr, pstate := nz, simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr raw12Loop2Atom.id + 0#64)
        (CodeAtomLoaded raw12Loop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := 0x200#64, x9 := srcPtr + 384#64, x10 := t0, x11 := t1,
          x19 := dstPtr, pstate := nz, simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr raw12Loop2Atom.id + 0x48#64)
        (CodeAtomLoaded raw12Loop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr raw12Loop2Atom.id + 0#64)
      (CodeAtomLoaded raw12Loop2Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v1, v2, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv3]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg raw12Loop2Atom raw12Loop2_len raw12Loop2_norel raw12Loop2_al to 0x44
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12RawPairAt bs) c hc
  dsimp only [deser12RawPairAt, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; let_goal_rb rbNext
    exact Reaches.mono_pre (by sep_perm) (htaken hc15 rbNext ⟨rbNext.x10, rbNext.x11, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by
        dsimp +zetaDelta only [rbNext]
        rw [hv0, hv3, ← BitVec.ofNat_add (32 * c) 32, show 32 * c + 32 = 32 * (c + 1) by omega,
            show 24 * c + 24 = 24 * (c + 1) by omega]⟩)
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = emp from rfl]
    let_goal_rb rbNext
    exact Reaches.mono_pre (by sep_perm) (hdone rfl rbNext ⟨rbNext.x10, rbNext.x11, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv3]; rfl⟩)

private theorem raw12Loop0_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 → rb0.simd.v0 = dup4x32 0xfffc0000#32 →
      rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v1 v2, rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x9 := dstPtr,
          x10 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)), x11 := t0, x12 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      (∀ rb' : MachineRegs, (∃ t0 t1 nz v1 v2, rb' = { rb0 with
            x8 := 0x200#64, x9 := dstPtr,
            x10 := srcPtr + 384#64, x11 := t0, x12 := t1, pstate := nz,
            simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
        Reaches onExit (plSub.atomAddr raw12Loop0Atom.id + 0x48#64)
          (CodeAtomLoaded raw12Loop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr raw12Loop0Atom.id + 0#64)
        (CodeAtomLoaded raw12Loop0Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hbs hv0 hv3 hrb hcont; exact raw12Loop0_step 15 (by decide) hbs hv0 hv3 hrb (fun h => absurd h (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro _ _ _ _ _ _ _ _ _ _ hm hbs hv0 hv3 hrb hcont
    exact raw12Loop0_step (15 - (m' + 1)) (by omega) hbs hv0 hv3 hrb
      (fun _ rb' hrb' => by rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢; exact ih (by omega) hbs hv0 hv3 hrb' hcont)
      (fun heq => by omega)

private theorem raw12Loop1_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 → rb0.simd.v0 = dup4x32 0xfffc0000#32 →
      rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v1 v2, rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x9 := t0, x10 := t1,
          x19 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)), x20 := dstPtr, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      (∀ rb' : MachineRegs, (∃ t0 t1 nz v1 v2, rb' = { rb0 with
            x8 := 0x200#64, x9 := t0, x10 := t1,
            x19 := srcPtr + 384#64, x20 := dstPtr, pstate := nz,
            simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
        Reaches onExit (plSub.atomAddr raw12Loop1Atom.id + 0x48#64)
          (CodeAtomLoaded raw12Loop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr raw12Loop1Atom.id + 0#64)
        (CodeAtomLoaded raw12Loop1Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hbs hv0 hv3 hrb hcont; exact raw12Loop1_step 15 (by decide) hbs hv0 hv3 hrb (fun h => absurd h (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro _ _ _ _ _ _ _ _ _ _ hm hbs hv0 hv3 hrb hcont
    exact raw12Loop1_step (15 - (m' + 1)) (by omega) hbs hv0 hv3 hrb
      (fun _ rb' hrb' => by rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢; exact ih (by omega) hbs hv0 hv3 hrb' hcont)
      (fun heq => by omega)

private theorem raw12Loop2_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 → rb0.simd.v0 = dup4x32 0xfffc0000#32 →
      rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v1 v2, rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)),
          x9 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)), x10 := t0, x11 := t1,
          x19 := dstPtr, pstate := nz, simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      (∀ rb' : MachineRegs, (∃ t0 t1 nz v1 v2, rb' = { rb0 with
            x8 := 0x200#64,
            x9 := srcPtr + 384#64, x10 := t0, x11 := t1, x19 := dstPtr, pstate := nz,
            simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
        Reaches onExit (plSub.atomAddr raw12Loop2Atom.id + 0x48#64)
          (CodeAtomLoaded raw12Loop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr raw12Loop2Atom.id + 0#64)
        (CodeAtomLoaded raw12Loop2Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hbs hv0 hv3 hrb hcont; exact raw12Loop2_step 15 (by decide) hbs hv0 hv3 hrb (fun h => absurd h (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro _ _ _ _ _ _ _ _ _ _ hm hbs hv0 hv3 hrb hcont
    exact raw12Loop2_step (15 - (m' + 1)) (by omega) hbs hv0 hv3 hrb
      (fun _ rb' hrb' => by rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢; exact ih (by omega) hbs hv0 hv3 hrb' hcont)
      (fun heq => by omega)

private theorem step_sk_post_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (idx start callNeonOff endOff dstOff : Nat)
    {seg : CodeAtom} (hseg : seg = subAtomRel idx ((decapsulateNeonAtom.bytes.drop start).take 0x24)
      (Decaps768SubReloc.shiftRelocs decapsulateNeonAtom.relocs start 0x24))
    (hSub : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded seg (shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start))
    (hven : pl.veneerAt decapsulateNeonAtom.id callNeonOff = none)
    (hcall : start + 0x20 = callNeonOff := by decide) (hend : callNeonOff + 4 = endOff := by decide)
    (hdst_le : dstOff + 512 ≤ 0x6560 := by decide)
    {rb : MachineRegs} {sp : BitVec 64} {outBs : List (BitVec 8)} {P : SepProp} {post : BitVec 64 → SepProp}
    (hout : outBs.length = 512) (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hStep : let plS := shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start
      (∀ {Post : SepProp} (rbC : MachineRegs),
        rbC.sp = sp → rbC.x0 = sp + BitVec.ofNat 64 dstOff → rbC.x1 = sp + 0x2ed0#64 → rbC.x2 = 512#64 →
        (∀ rb' : MachineRegs, CalleeSavedPreserved rbC rb' →
          Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
            (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗
              ptsTo (sp + BitVec.ofNat 64 dstOff) .full outBs ∗ Post) post) →
        Reaches onExit (plS.atomAddr seg.id + 0x20#64)
          (CodeAtomLoaded seg plS ∗ Decaps768LoadedCtx pl ∗ regsOwn rbC ∗
            ptsTo (sp + 0x2ed0#64) .full outBs ∗ ptsToUninit (sp + BitVec.ofNat 64 dstOff) 512 ∗ Post) post) →
      Reaches onExit (plS.atomAddr seg.id) (CodeAtomLoaded seg plS ∗ Decaps768LoadedCtx pl ∗ regsOwn rb ∗ P) post)
    (hCheck : relocSiteAt seg.relocs 0x20 =
        some { offset := 0x20, kind := .call26, target := .sym "memcpy" false, addend := 0 } ∧
      (Arm64.word32OfBytesLE seg.bytes 0x20) &&& 0xfc000000#32 = 0x94000000#32 ∧
      Nat.max seg.align 4 % 4 = 0 := by decide) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ P) post := by
  let plS := shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start
  refine reaches_with_subCtx hSub ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start = plS.atomAddr seg.id by
    subst hseg; simp [plS, subAtomRel, shiftPlSub]]
  refine hStep fun {Post} rbC hcSp hc0 hc1 hc2 hAfter => ?_
  have hDstB := sp_off_bnd hsp_bnd dstOff 512 hdst_le
  have hSrcB := sp_off_bnd hsp_bnd 0x2ed0 512
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded seg plS ∗ Decaps768LoadedCtx pl) ∗ regsOwn rbC ∗
      StackBelow rbC.sp 0 ∗ (memcpyUninitSpec .full outBs).pre rbC ∗ Post)
    (by
      dsimp only [memcpyUninitSpec]
      rw [hcSp, hc0, hc1, hc2, show (512#64 : BitVec 64).toNat = 512 from rfl, AtomSep.stackBelow_zero]
      simp only [hout, hDstB, hSrcB, and_self, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel) ?_
  refine step_atom_call26_frameX30 (atom := seg) (pl := plS) (off := 0x20)
    (r := { offset := 0x20, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (cap := 0) (memcpyUninitSpec_frameX30 .full outBs)
    (AtomSep.sepConj_elim_left _ _) hCheck.1 rfl rfl rfl hCheck.2.1 hCheck.2.2
    (hcSp ▸ hsp_align) (Nat.le_refl 0)
    (by
      have hv : plS.veneerAt seg.id 0x20 = none := by
        subst hseg; dsimp [plS, subAtomRel, shiftPlSub]; simp only [beq_self_eq_true, ↓reduceIte, hcall]; exact hven
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hv]
      exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right (CodeAtomLoaded seg plS) (Decaps768LoadedCtx pl))
        (decapsCtx_memcpy_uninit_ok hpl .full outBs))
    fun rb' hcs => ?_
  dsimp only [memcpyUninitSpec]
  have hEnd : (plS.atomAddr seg.id + 0x20#64) + 4#64 = pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff := by
    subst hseg; simp only [plS, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show start + (32 + 4) = endOff by omega]
  rw [AtomSep.stackBelow_zero, hc0, hc1, hEnd]
  refine reaches_forget_ptsTo (addr := sp + 0x2ed0#64) (bs := outBs) (by sep_frame; exact Entails.rfl) ?_
  rw [hout]
  exact Reaches.mono_pre (by sep_cancel) (hAfter rb' hcs)

theorem step_decode_skPke {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs}
    {sp dkPtr : BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hdk : dkBs.length = 2400) (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx19 : rb.x19 = dkPtr + 0x180#64)
    (hx22 : rb.x22 = dkPtr) (hx23 : rb.x23 = dkPtr + 0x180#64)
    (hNext : ∀ (s0 s1 s2 : Poly16) (rb1 : MachineRegs),
      PolyBounded16 4095 s0 → PolyRepresents s0 (byteDecodeMod 12 ((dkBs.drop 0).take 384)) →
      PolyBounded16 4095 s1 → PolyRepresents s1 (byteDecodeMod 12 ((dkBs.drop 384).take 384)) →
      PolyBounded16 4095 s2 → PolyRepresents s2 (byteDecodeMod 12 ((dkBs.drop 768).take 384)) →
      rb1.sp = sp → rb1.x19 = sp + 0x2ed0#64 →
      rb1.x25 = rb.x25 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x040c#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗ ptsTo dkPtr dqDk dkBs ∗
          ptsTo (sp + 0x810#64) .full (leBytes64 (dkPtr + 0x180#64)) ∗
          ptsTo (sp + 0x820#64) .full (leBytes64 dkPtr) ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
          ptsToUninit (sp + 0x2ed0#64) 0x600 ∗
          ptsTo (sp + 0x5800#64) .full (poly16ToBytes s0) ∗
          ptsTo (sp + 0x5a00#64) .full (poly16ToBytes s1) ∗
          ptsTo (sp + 0x5c00#64) .full (poly16ToBytes s2) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x00e8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ ptsTo dkPtr dqDk dkBs ∗
        ptsToUninit (sp + 0x810#64) 8 ∗ ptsToUninit (sp + 0x820#64) 8 ∗ ptsToUninit (sp + 0x830#64) 16 ∗
        ptsToUninit (sp + 0x2ed0#64) 0x600 ∗
        ptsToUninit (sp + 0x5800#64) 0x200 ∗ ptsToUninit (sp + 0x5a00#64) 0x400 ∗ R) post := by
  have hd0_len : ((dkBs.drop 0).take 384).length = 384 := by simp [hdk]
  have hd1_len : ((dkBs.drop 384).take 384).length = 384 := by simp [List.length_take, List.length_drop, hdk]
  have hd2_len : ((dkBs.drop 768).take 384).length = 384 := by simp [List.length_take, List.length_drop, hdk]
  have hdk_split : ptsTo dkPtr dqDk dkBs =
      (ptsTo dkPtr dqDk ((dkBs.drop 0).take 384) ∗
       ptsTo (dkPtr + 0x180#64) dqDk ((dkBs.drop 384).take 384) ∗
       ptsTo (dkPtr + 0x300#64) dqDk ((dkBs.drop 768).take 384) ∗
       ptsTo (dkPtr + 0x480#64) dqDk (dkBs.drop 1152)) := by
    have h1 := (List.take_append_drop 384 dkBs).symm
    have h2 := (List.take_append_drop 384 (dkBs.drop 384)).symm
    have h3 := (List.take_append_drop 384 (dkBs.drop 768)).symm
    rw [List.drop_drop] at h2 h3
    conv_lhs => rw [h1, h2, h3]
    simp only [List.drop_zero] at hd0_len ⊢
    rw [ptsTo_append (by simp [List.length_append, List.length_take, List.length_drop, hdk]),
        ptsTo_append (by simp [List.length_append, List.length_take, List.length_drop, hdk]),
        ptsTo_append (by simp [List.length_take, List.length_drop, hdk]), hd0_len, hd1_len, hd2_len]
    simp only [BitVec.add_assoc]; rfl
  rw [hdk_split,
      show ptsToUninit (sp + 0x2ed0#64) 0x600 = (ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsToUninit (sp + 0x30d0#64) 1024) by
        rw [show (0x600 : Nat) = 512 + 1024 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl,
      show ptsToUninit (sp + 0x5a00#64) 0x400 = (ptsToUninit (sp + 0x5a00#64) 512 ∗ ptsToUninit (sp + 0x5c00#64) 512) by
        rw [show (0x400 : Nat) = 512 + 512 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl]
  -- 3a (`+0x00e8 .. +0x010c`): load `cst16_off3c0` into `q3`, spill `dkPtr` to `sp + 0x820`
  let plP0 := shiftPlSub pl (subRelId 535) decapsulateNeonAtom.id 0x00e8
  have hSubP0 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segSkPre0 plP0 := subslice_rel_ok 535 0x00e8 0x0024 rfl rfl
  have hRo3c0 : Decaps768LoadedCtx pl ⊢ ptsTo (plP0.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes := by
    refine Entails.trans (decapsCtx_decodeSubCtx pl) ?_
    dsimp only [DecodeSubCtx, plP0, shiftPlSub]; sep_cancel
  have ⟨h3c0_al, h3c0_bd⟩ : (plP0.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id).toNat % 16 = 0 ∧
      (plP0.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id).toNat + 16 ≤ 2 ^ 64 :=
    of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok libcrux_ml_kem_cst16_off3c0Atom.id (by decide))
  refine reaches_with_subCtx hRo3c0 ?_
  refine reaches_frame (reaches_with_subCtx hSubP0 ?_) (by sep_frame; exact Entails.rfl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x00e8#64 = plP0.atomAddr segSkPre0.id by
    simp [plP0, segSkPre0, subAtomRel, shiftPlSub]]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, rx19, x20, x21, rx22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hsp hx19 hx22 hx23 hNext; subst hsp; subst rx19 rx22 rx23
  ntt768_chunk_steps (chunk := 12, maxChunks := 2, latch := false) to 0x0024
  have hEndP0 : plP0.atomAddr segSkPre0.id + 0x0024#64 = pl.atomAddr decapsulateNeonAtom.id + 0x010c#64 := by
    simp only [plP0, segSkPre0, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
  rw [hEndP0]
  refine reaches_of_cur_regs ?_; intro rbP0
  -- 3b (`+0x010c .. +0x018c` + Loop 0 `+0x018c .. +0x01d4` + Post 0 `+0x01d4 .. +0x01f8`)
  refine Reaches.mono_pre (P' := Decaps768LoadedCtx pl ∗ regsOwn rbP0 ∗ ptsToUninit (rsp + 0x2ed0#64) 512 ∗
      (ptsTo dkPtr dqDk ((dkBs.drop 0).take 384) ∗ ptsTo (dkPtr + 0x180#64) dqDk ((dkBs.drop 384).take 384) ∗
        ptsTo (dkPtr + 0x300#64) dqDk ((dkBs.drop 768).take 384) ∗ ptsTo (dkPtr + 0x480#64) dqDk (dkBs.drop 1152) ∗
        ptsToUninit (rsp + 0x810#64) 8 ∗ ptsTo (rsp + 0x820#64) .full (leBytes64 dkPtr) ∗
        ptsToUninit (rsp + 0x830#64) 16 ∗ ptsToUninit (rsp + 0x30d0#64) 1024 ∗
        ptsToUninit (rsp + 0x5800#64) 512 ∗ ptsToUninit (rsp + 0x5a00#64) 512 ∗
        ptsToUninit (rsp + 0x5c00#64) 512 ∗ R))
    (by sep_cancel) ?_
  refine step_zero_2ed0 0x010c 0x018c (hbs := rfl) (rb := rbP0) (hsp_align := hsp_align) (hsp := rfl) (hv1 := rfl) (hcont := ?_)
  let plL0 := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x018c#64)
  have hSubL0 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded raw12Loop0Atom plL0 :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x018c) (len := 0x0048)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSubL0 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x018c#64 = plL0.atomAddr raw12Loop0Atom.id + 0#64 by
    dsimp [plL0, shiftPl]; rw [BitVec.add_zero]]
  sep_rw [ptsToUninit512_init_pairs (rsp + 0x2ed0#64) (deser12RawPairAt ((dkBs.drop 0).take 384))]
  refine reaches_frame
    (raw12Loop0_from 15 (plSub := plL0) (rb0 := rbP0) (rb := rbP0)
      (srcPtr := dkPtr) (dstPtr := rsp + 0x2ed0#64) (dq := dqDk) (bs := (dkBs.drop 0).take 384)
      (by decide) hd0_len (by dsimp only [rbP0]; decide) (by dsimp only [rbP0]; decide)
      ⟨rbP0.x11, rbP0.x12, rbP0.pstate, rbP0.simd.v1, rbP0.simd.v2, by
        dsimp only [rbP0]
        rw [BitVec.add_zero, show Add.add (rsp + 0x2000#64) 0xed0#64 = rsp + 0x2ed0#64 by
          change (rsp + 0x2000#64) + 0xed0#64 = _; rw [BitVec.add_assoc]; rfl]⟩
      fun rbL0 ⟨_, _, _, _, _, hrbL0⟩ => ?_)
    (by sep_frame; exact Entails.rfl)
  rw [show plL0.atomAddr raw12Loop0Atom.id + 0x48#64 = pl.atomAddr decapsulateNeonAtom.id + 0x01d4#64 by
    dsimp [plL0, shiftPl]; rw [BitVec.add_assoc]; rfl]
  set out0 := polyPairPrefixBytes (deser12RawPairAt ((dkBs.drop 0).take 384)) 16
  have hout0_len : out0.length = 512 := polyPairPrefixBytes_length _ _
  refine Reaches.mono_pre (P' := Decaps768LoadedCtx pl ∗ regsOwn rbL0 ∗
      (ptsToUninit (rsp + 0x830#64) 16 ∗ ptsTo (rsp + 0x2ed0#64) .full out0 ∗ ptsToUninit (rsp + 0x5800#64) 512 ∗
        (ptsTo dkPtr dqDk ((dkBs.drop 0).take 384) ∗ ptsTo (dkPtr + 0x180#64) dqDk ((dkBs.drop 384).take 384) ∗
          ptsTo (dkPtr + 0x300#64) dqDk ((dkBs.drop 768).take 384) ∗ ptsTo (dkPtr + 0x480#64) dqDk (dkBs.drop 1152) ∗
          ptsToUninit (rsp + 0x810#64) 8 ∗ ptsTo (rsp + 0x820#64) .full (leBytes64 dkPtr) ∗
          ptsToUninit (rsp + 0x30d0#64) 1024 ∗ ptsToUninit (rsp + 0x5a00#64) 512 ∗
          ptsToUninit (rsp + 0x5c00#64) 512 ∗ R)))
    (by sep_cancel) ?_
  refine step_sk_post_memcpy hpl 538 0x01d4 0x01f4 0x01f8 0x5800 rfl
    (subslice_rel_ok 538 0x01d4 0x0024 rfl rfl) (hpl.veneer_neon 0x01f4) rfl rfl (by decide)
    hout0_len hsp_align hsp_bnd (fun kCall => ?_)
  subst hrbL0; dsimp only [rbP0]
  sym_chunk_steps (chunk := 12, maxChunks := 2, latch := false) to 0x0020
  refine reaches_of_cur_regs ?_; intro rbC_0
  refine reaches_frame
    (kCall rbC_0 rfl rfl rfl rfl fun rbM0 hcsM0 => ?_)
    (by
      rw [show word128OfBytesLE libcrux_ml_kem_cst16_off3c0Atom.bytes 0 = 0x0b0a0a09080707060504040302010100#128 by decide]
      sep_frame; exact Entails.rfl)
  -- 3c (`+0x01f8 .. +0x0208` + Zero + Loop 1 `+0x0288 .. +0x02d0` + Post 1 `+0x02d0 .. +0x02f4`)
  let plP1 := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x01f8#64)
  have hSubP1 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segSkPre1 plP1 :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x01f8) (len := 0x0010)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  have hm0Sp : rbM0.sp = rsp := hcsM0.sp_eq
  have hm0_19 : rbM0.x19 = dkPtr + 0x180#64 := hcsM0.x19_eq
  have hm0_20 : rbM0.x20 = rsp + 0x2ed0#64 := hcsM0.x20_eq
  have hm0_23 : rbM0.x23 = dkPtr + 0x180#64 := hcsM0.x23_eq
  have hm0_25 : rbM0.x25 = x25 := hcsM0.x25_eq
  have hm0_28 : rbM0.x28 = x28 := hcsM0.x28_eq
  have hm0_29 : rbM0.x29 = x29 := hcsM0.x29_eq
  refine reaches_with_subCtx hSubP1 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x01f8#64 = plP1.atomAddr segSkPre1.id from rfl]
  rcases rbM0 with ⟨m0x0, m0x1, m0x2, m0x3, m0x4, m0x5, m0x6, m0x7, m0x8, m0x9, m0x10, m0x11, m0x12, m0x13, m0x14, m0x15,
    m0x16, m0x17, m0x18, m0x19, m0x20, m0x21, m0x22, m0x23, m0x24, m0x25, m0x26, m0x27, m0x28, m0x29, m0x30, m0rsp, m0pst, m0fpsr, m0sr⟩
  dsimp only at hm0Sp hm0_19 hm0_20 hm0_23 hm0_25 hm0_28 hm0_29
  subst m0rsp m0x19 m0x20 m0x23 m0x25 m0x28 m0x29
  ntt768_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x0010
  rw [show plP1.atomAddr segSkPre1.id + 0x0010#64 = pl.atomAddr decapsulateNeonAtom.id + 0x0208#64 by
    dsimp [plP1, shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine reaches_of_cur_regs ?_; intro rbP1
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbP1 ∗ ptsToUninit (rsp + 0x2ed0#64) 512 ∗
      (ptsTo (dkPtr + 0x180#64) dqDk ((dkBs.drop 384).take 384) ∗
        ptsTo (rsp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (rsp + 0x5a00#64) 512 ∗
        ptsTo dkPtr dqDk ((dkBs.drop 0).take 384) ∗ ptsTo (dkPtr + 0x300#64) dqDk ((dkBs.drop 768).take 384) ∗
        ptsTo (dkPtr + 0x480#64) dqDk (dkBs.drop 1152) ∗ ptsToUninit (rsp + 0x810#64) 8 ∗
        ptsTo (rsp + 0x820#64) .full (leBytes64 dkPtr) ∗ ptsToUninit (rsp + 0x30d0#64) 1024 ∗
        ptsTo (rsp + 0x5800#64) .full out0 ∗ ptsToUninit (rsp + 0x5c00#64) 512 ∗ R))
    (by sep_cancel) ?_
  refine step_zero_2ed0 0x0208 0x0288 (hbs := by decide) (rb := rbP1) (hsp_align := hsp_align) (hsp := rfl) (hv1 := rfl) (hcont := ?_)
  let plL1 := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x0288#64)
  have hSubL1 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded raw12Loop1Atom plL1 :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x0288) (len := 0x0048)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSubL1 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x0288#64 = plL1.atomAddr raw12Loop1Atom.id + 0#64 by
    dsimp [plL1, shiftPl]; rw [BitVec.add_zero]]
  sep_rw [ptsToUninit512_init_pairs (rsp + 0x2ed0#64) (deser12RawPairAt ((dkBs.drop 384).take 384))]
  refine reaches_frame
    (raw12Loop1_from 15 (plSub := plL1) (rb0 := rbP1) (rb := rbP1)
      (srcPtr := dkPtr + 0x180#64) (dstPtr := rsp + 0x2ed0#64) (dq := dqDk) (bs := (dkBs.drop 384).take 384)
      (by decide) hd1_len (by dsimp only [rbP1]; decide) rfl
      ⟨rbP1.x9, rbP1.x10, rbP1.pstate, rbP1.simd.v1, rbP1.simd.v2, by dsimp only [rbP1]; rw [BitVec.add_zero]⟩
      fun rbL1 ⟨_, _, _, _, _, hrbL1⟩ => ?_)
    (by sep_frame; exact Entails.rfl)
  rw [show plL1.atomAddr raw12Loop1Atom.id + 0x48#64 = pl.atomAddr decapsulateNeonAtom.id + 0x02d0#64 by
    dsimp [plL1, shiftPl]; rw [BitVec.add_assoc]; rfl]
  set out1 := polyPairPrefixBytes (deser12RawPairAt ((dkBs.drop 384).take 384)) 16
  have hout1_len : out1.length = 512 := polyPairPrefixBytes_length _ _
  refine Reaches.mono_pre (P' := Decaps768LoadedCtx pl ∗ regsOwn rbL1 ∗
      (ptsTo (rsp + 0x2ed0#64) .full out1 ∗ ptsToUninit (rsp + 0x5a00#64) 512 ∗
        (ptsTo dkPtr dqDk ((dkBs.drop 0).take 384) ∗ ptsTo (dkPtr + 0x180#64) dqDk ((dkBs.drop 384).take 384) ∗
          ptsTo (dkPtr + 0x300#64) dqDk ((dkBs.drop 768).take 384) ∗ ptsTo (dkPtr + 0x480#64) dqDk (dkBs.drop 1152) ∗
          ptsToUninit (rsp + 0x810#64) 8 ∗ ptsTo (rsp + 0x820#64) .full (leBytes64 dkPtr) ∗
          ptsTo (rsp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
          ptsToUninit (rsp + 0x30d0#64) 1024 ∗ ptsTo (rsp + 0x5800#64) .full out0 ∗
          ptsToUninit (rsp + 0x5c00#64) 512 ∗ R)))
    (by sep_cancel) ?_
  refine step_sk_post_memcpy hpl 541 0x02d0 0x02f0 0x02f4 0x5a00 rfl
    (subslice_rel_ok 541 0x02d0 0x0024 rfl rfl) (hpl.veneer_neon 0x02f0) rfl rfl (by decide)
    hout1_len hsp_align hsp_bnd (fun kCall => ?_)
  subst hrbL1; dsimp only [rbP1]
  sym_chunk_steps (chunk := 12, maxChunks := 2, latch := false) to 0x0020
  refine reaches_of_cur_regs ?_; intro rbC_1
  refine reaches_frame
    (kCall rbC_1 rfl rfl rfl rfl fun rbM1 hcsM1 => ?_)
    (by sep_frame; exact Entails.rfl)
  -- 3d (`+0x02f4 .. +0x030c` + Zero + Loop 2 `+0x038c .. +0x03d4` + Post 2 `+0x03d4 .. +0x03f8` + `memset` `+0x03f8 .. +0x040c`)
  let plP2 := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x02f4#64)
  have hSubP2 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segSkPre2 plP2 :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x02f4) (len := 0x0018)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  have hm1Sp : rbM1.sp = rsp := hcsM1.sp_eq
  have hm1_19 : rbM1.x19 = rsp + 0x2ed0#64 := hcsM1.x19_eq
  have hm1_23 : rbM1.x23 = dkPtr + 0x180#64 := hcsM1.x23_eq
  have hm1_25 : rbM1.x25 = x25 := hcsM1.x25_eq
  have hm1_28 : rbM1.x28 = x28 := hcsM1.x28_eq
  have hm1_29 : rbM1.x29 = x29 := hcsM1.x29_eq
  refine reaches_with_subCtx hSubP2 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x02f4#64 = plP2.atomAddr segSkPre2.id from rfl]
  rcases rbM1 with ⟨m1x0, m1x1, m1x2, m1x3, m1x4, m1x5, m1x6, m1x7, m1x8, m1x9, m1x10, m1x11, m1x12, m1x13, m1x14, m1x15,
    m1x16, m1x17, m1x18, m1x19, m1x20, m1x21, m1x22, m1x23, m1x24, m1x25, m1x26, m1x27, m1x28, m1x29, m1x30, m1rsp, m1pst, m1fpsr, m1sr⟩
  dsimp only at hm1Sp hm1_19 hm1_23 hm1_25 hm1_28 hm1_29
  subst m1rsp m1x19 m1x23 m1x25 m1x28 m1x29
  ntt768_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x0018
  rw [show plP2.atomAddr segSkPre2.id + 0x0018#64 = pl.atomAddr decapsulateNeonAtom.id + 0x030c#64 by
    dsimp [plP2, shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine reaches_of_cur_regs ?_; intro rbP2
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbP2 ∗ ptsToUninit (rsp + 0x2ed0#64) 512 ∗
      (ptsTo (dkPtr + 0x300#64) dqDk ((dkBs.drop 768).take 384) ∗
        ptsTo (rsp + 0x810#64) .full (leBytes64 (dkPtr + 0x180#64)) ∗
        ptsTo (rsp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (rsp + 0x5c00#64) 512 ∗
        ptsTo dkPtr dqDk ((dkBs.drop 0).take 384) ∗ ptsTo (dkPtr + 0x180#64) dqDk ((dkBs.drop 384).take 384) ∗
        ptsTo (dkPtr + 0x480#64) dqDk (dkBs.drop 1152) ∗
        ptsTo (rsp + 0x820#64) .full (leBytes64 dkPtr) ∗ ptsToUninit (rsp + 0x30d0#64) 1024 ∗
        ptsTo (rsp + 0x5800#64) .full out0 ∗ ptsTo (rsp + 0x5a00#64) .full out1 ∗ R))
    (by sep_cancel) ?_
  refine step_zero_2ed0 0x030c 0x038c (hbs := by decide) (rb := rbP2) (hsp_align := hsp_align) (hsp := rfl) (hv1 := rfl) (hcont := ?_)
  let plL2 := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x038c#64)
  have hSubL2 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded raw12Loop2Atom plL2 :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x038c) (len := 0x0048)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSubL2 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x038c#64 = plL2.atomAddr raw12Loop2Atom.id + 0#64 by
    dsimp [plL2, shiftPl]; rw [BitVec.add_zero]]
  sep_rw [ptsToUninit512_init_pairs (rsp + 0x2ed0#64) (deser12RawPairAt ((dkBs.drop 768).take 384))]
  refine reaches_frame
    (raw12Loop2_from 15 (plSub := plL2) (rb0 := rbP2) (rb := rbP2)
      (srcPtr := dkPtr + 0x300#64) (dstPtr := rsp + 0x2ed0#64) (dq := dqDk) (bs := (dkBs.drop 768).take 384)
      (by decide) hd2_len (by dsimp only [rbP2]; decide) rfl
      ⟨rbP2.x10, rbP2.x11, rbP2.pstate, rbP2.simd.v1, rbP2.simd.v2, by
        dsimp only [rbP2]; rw [BitVec.add_zero, show Add.add (dkPtr + 0x180#64) 0x180#64 = dkPtr + 0x300#64 by
          change (dkPtr + 0x180#64) + 0x180#64 = _; rw [BitVec.add_assoc]; rfl]⟩
      fun rbL2 ⟨_, _, _, _, _, hrbL2⟩ => ?_)
    (by sep_frame; exact Entails.rfl)
  rw [show plL2.atomAddr raw12Loop2Atom.id + 0x48#64 = pl.atomAddr decapsulateNeonAtom.id + 0x03d4#64 by
    dsimp [plL2, shiftPl]; rw [BitVec.add_assoc]; rfl]
  set out2 := polyPairPrefixBytes (deser12RawPairAt ((dkBs.drop 768).take 384)) 16
  have hout2_len : out2.length = 512 := polyPairPrefixBytes_length _ _
  refine Reaches.mono_pre (P' := Decaps768LoadedCtx pl ∗ regsOwn rbL2 ∗
      (ptsTo (rsp + 0x2ed0#64) .full out2 ∗ ptsToUninit (rsp + 0x5c00#64) 512 ∗
        (ptsTo dkPtr dqDk ((dkBs.drop 0).take 384) ∗ ptsTo (dkPtr + 0x180#64) dqDk ((dkBs.drop 384).take 384) ∗
          ptsTo (dkPtr + 0x300#64) dqDk ((dkBs.drop 768).take 384) ∗ ptsTo (dkPtr + 0x480#64) dqDk (dkBs.drop 1152) ∗
          ptsTo (rsp + 0x810#64) .full (leBytes64 (dkPtr + 0x180#64)) ∗
          ptsTo (rsp + 0x820#64) .full (leBytes64 dkPtr) ∗
          ptsTo (rsp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
          ptsToUninit (rsp + 0x30d0#64) 1024 ∗
          ptsTo (rsp + 0x5800#64) .full out0 ∗ ptsTo (rsp + 0x5a00#64) .full out1 ∗ R)))
    (by sep_cancel) ?_
  refine step_sk_post_memcpy hpl 544 0x03d4 0x03f4 0x03f8 0x5c00 rfl
    (subslice_rel_ok 544 0x03d4 0x0024 rfl rfl) (hpl.veneer_neon 0x03f4) rfl rfl (by decide)
    hout2_len hsp_align hsp_bnd (fun kCall => ?_)
  subst hrbL2; dsimp only [rbP2]
  sym_chunk_steps (chunk := 12, maxChunks := 2, latch := false) to 0x0020
  refine reaches_of_cur_regs ?_; intro rbC_2
  refine reaches_frame
    (kCall rbC_2 rfl rfl rfl rfl fun rbM2 hcsM2 => ?_)
    (by sep_frame; exact Entails.rfl)
  -- Final `memset(sp + 0x2ed0, 0, 1536)` (`+0x03f8 .. +0x040c`)
  let plZ := shiftPlSub pl (subRelId 545) decapsulateNeonAtom.id 0x03f8
  have hSubZ : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segSkZeroEnd plZ := subslice_rel_ok 545 0x03f8 0x0014 rfl rfl
  have hm2Sp : rbM2.sp = rsp := hcsM2.sp_eq
  have hm2_19 : rbM2.x19 = rsp + 0x2ed0#64 := hcsM2.x19_eq
  have hm2_25 : rbM2.x25 = x25 := hcsM2.x25_eq
  have hm2_28 : rbM2.x28 = x28 := hcsM2.x28_eq
  have hm2_29 : rbM2.x29 = x29 := hcsM2.x29_eq
  refine reaches_with_subCtx hSubZ ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x03f8#64 = plZ.atomAddr segSkZeroEnd.id by
    simp [plZ, segSkZeroEnd, subAtomRel, shiftPlSub]]
  rcases rbM2 with ⟨m2x0, m2x1, m2x2, m2x3, m2x4, m2x5, m2x6, m2x7, m2x8, m2x9, m2x10, m2x11, m2x12, m2x13, m2x14, m2x15,
    m2x16, m2x17, m2x18, m2x19, m2x20, m2x21, m2x22, m2x23, m2x24, m2x25, m2x26, m2x27, m2x28, m2x29, m2x30, m2rsp, m2pst, m2fpsr, m2sr⟩
  dsimp only at hm2Sp hm2_19 hm2_25 hm2_28 hm2_29; subst m2rsp m2x19 m2x25 m2x28 m2x29
  sym_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x0010
  have h2ed0_bnd : (rsp + 0x2ed0#64).toNat + 1536 ≤ 2 ^ 64 := sp_off_bnd hsp_bnd 0x2ed0 1536
  have h2ed0_m : (ptsToUninit (rsp + 0x2ed0#64) 512 ∗ ptsToUninit (rsp + 0x30d0#64) 1024) =
      ptsToUninit (rsp + 0x2ed0#64) 1536 := by
    rw [show (1536 : Nat) = 512 + 1024 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  refine reaches_of_cur_regs ?_; intro rbCZ
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded segSkZeroEnd plZ ∗ Decaps768LoadedCtx pl) ∗ regsOwn rbCZ ∗
      StackBelow rbCZ.sp 0 ∗ memsetUninitSpec.pre rbCZ ∗
      (ptsTo dkPtr dqDk dkBs ∗ ptsTo (rsp + 0x810#64) .full (leBytes64 (dkPtr + 0x180#64)) ∗
        ptsTo (rsp + 0x820#64) .full (leBytes64 dkPtr) ∗
        ptsTo (rsp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsTo (rsp + 0x5800#64) .full out0 ∗ ptsTo (rsp + 0x5a00#64) .full out1 ∗
        ptsTo (rsp + 0x5c00#64) .full out2 ∗ R))
    (by
      dsimp only [memsetUninitSpec, rbCZ]
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 1536#64)).toNat = 1536 by decide,
          AtomSep.stackBelow_zero, ← h2ed0_m, hdk_split, eq_true h2ed0_bnd, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel) ?_
  refine step_atom_call26_frameX30 (atom := segSkZeroEnd) (pl := plZ) (off := 0x0010)
    (r := { offset := 0x0010, kind := .call26, target := .sym "memset" false, addend := 0 })
    (cap := 0) memsetUninitSpec_frameX30
    (AtomSep.sepConj_elim_left _ _) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hsp_align (Nat.le_refl 0)
    (by
      have hv : plZ.veneerAt segSkZeroEnd.id 0x0010 = none := hpl.veneer_neon 0x0408
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hv]
      exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right (CodeAtomLoaded segSkZeroEnd plZ) (Decaps768LoadedCtx pl))
        (decapsCtx_memset_uninit_ok hpl))
    fun rbEnd hcsEnd => ?_
  dsimp only [memsetUninitSpec, rbCZ]
  have hEndZ : (plZ.atomAddr segSkZeroEnd.id + 0x0010#64) + 4#64 = pl.atomAddr decapsulateNeonAtom.id + 0x040c#64 := by
    simp only [plZ, segSkZeroEnd, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [AtomSep.stackBelow_zero,
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 1536#64)).toNat = 1536 by decide, hEndZ]
  refine reaches_forget_ptsTo (addr := rsp + 0x2ed0#64) (bs := List.replicate 1536 (rbCZ.x1.truncate 8))
    (by sep_frame; exact Entails.rfl) ?_
  rw [List.length_replicate]
  obtain ⟨_, hs0B, hs0R⟩ := deser12RawPoly_spec (bs := (dkBs.drop 0).take 384) (by omega)
  obtain ⟨_, hs1B, hs1R⟩ := deser12RawPoly_spec (bs := (dkBs.drop 384).take 384) (by omega)
  obtain ⟨_, hs2B, hs2R⟩ := deser12RawPoly_spec (bs := (dkBs.drop 768).take 384) (by omega)
  rw [← poly16ToBytes_bytesToPoly16 hout0_len, ← poly16ToBytes_bytesToPoly16 hout1_len,
      ← poly16ToBytes_bytesToPoly16 hout2_len]
  exact Reaches.mono_pre (by sep_cancel)
    (hNext (bytesToPoly16 out0) (bytesToPoly16 out1) (bytesToPoly16 out2) rbEnd
      hs0B hs0R hs1B hs1R hs2B hs2R hcsEnd.sp_eq hcsEnd.x19_eq hcsEnd.x25_eq hcsEnd.x28_eq hcsEnd.x29_eq)


end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeSk
