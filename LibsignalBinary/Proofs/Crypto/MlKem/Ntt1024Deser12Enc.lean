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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.AutoDeser12Engine
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoDeser12Engine
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import GeneratedLean.CryptoAtoms
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# Kyber-1024 `kyber_encapsulate` / `kyber_decapsulate` Mod-`3329` `deserialize_12` Loops (`Ntt1024Deser12Enc`)

Proves the 8 `16`-iteration NEON mod-`3329` `deserialize_12` loops (`pk` unpacking with conditional
subtraction of `3329`) in `kyber_encapsulate` (`+0x0364`, `+0x0478`, `+0x0594`, `+0x06ac`) and
`kyber_decapsulate` (`+0x3ca8`, `+0x3dc0`, `+0x3ee4`, `+0x4004`), connecting each `512`-byte output
buffer to `(byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)`, `PolyBounded16 3328`, and
`PolyRepresents · (byteDecodeMod 12 bs)` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails Reaches SepPersistent regsOwn MachineRegs SimdRegs
  ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (byteDecodeMod bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 dup8x16 ext_lane16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdCmhs8h simdAdd8h lane16_simdCmhs8h lane16_simdAdd8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoDeser12Engine (step_deser12_loop16 deser12_preoff12_0 deser12_preoff12_8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
  polyPairPrefixBytes deser12RawPairAt deser12ModPairAt deser12ModPoly_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw (
  ptsTo_focus_slice24_4 slice24_sublengths uninitSlots_step32
  ptsTo_polyPairPrefixBytes_snoc32 ptsToUninit512_init_pairs
  cmp512_bne_lt15 cmp512_bne_eq15
  atomsep_tbl1_eq atomsep_ushl8h_eq mask_0x0fff_128_eq
)

theorem atomsep_cmhs8h_eq (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm
      (fun a b => if BitVec.ule b a then 65535#128 else 0#128) = simdCmhs8h vn vm := by
  apply ext_lane16; intro i
  rw [Ntt1024Base.lane16_zipSimdLanes, lane16_simdCmhs8h]
  have hm := (lane16 vm i).isLt; have hn := (lane16 vn i).isLt
  have hule : BitVec.ule ((lane16 vm i).zeroExtend 128) ((lane16 vn i).zeroExtend 128) =
      decide ((lane16 vm i).toNat ≤ (lane16 vn i).toNat) := by
    simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : (lane16 vm i).toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : (lane16 vn i).toNat < 2 ^ 128)]
  rw [hule]
  by_cases hle : (lane16 vm i).toNat ≤ (lane16 vn i).toNat <;> simp [hle]

theorem atomsep_add8h_eq (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm (fun a b => a + b) = simdAdd8h vn vm := by
  apply ext_lane16; intro i
  rw [Ntt1024Base.lane16_zipSimdLanes, lane16_simdAdd8h]
  apply BitVec.eq_of_toNat_eq
  have := (lane16 vn i).isLt; have := (lane16 vm i).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega

theorem mask_0xf2ff_128_eq :
    (0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 : BitVec 128) = dup8x16 0xf2ff#16 := by decide

/-! ## 1. Sub-Atoms (`2004..2011`) & Shared Loop Proof Macro -/

@[expose] def encPkLoop0Atom : AtomSep.ObjLink.CodeAtom := subAtom 2004 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0364 0x60)
theorem encPkLoop0Atom_len : encPkLoop0Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop0Atom_norel : encPkLoop0Atom.relocs = [] := rfl
theorem encPkLoop0Atom_align : Nat.max encPkLoop0Atom.align 4 % 4 = 0 := rfl

@[expose] def encPkLoop1Atom : AtomSep.ObjLink.CodeAtom := subAtom 2005 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0478 0x60)
theorem encPkLoop1Atom_len : encPkLoop1Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop1Atom_norel : encPkLoop1Atom.relocs = [] := rfl
theorem encPkLoop1Atom_align : Nat.max encPkLoop1Atom.align 4 % 4 = 0 := rfl

@[expose] def encPkLoop2Atom : AtomSep.ObjLink.CodeAtom := subAtom 2006 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0594 0x60)
theorem encPkLoop2Atom_len : encPkLoop2Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop2Atom_norel : encPkLoop2Atom.relocs = [] := rfl
theorem encPkLoop2Atom_align : Nat.max encPkLoop2Atom.align 4 % 4 = 0 := rfl

@[expose] def encPkLoop3Atom : AtomSep.ObjLink.CodeAtom := subAtom 2007 (kyber_slice_bytes% kyberEncapsNeonAtom 0x06ac 0x60)
theorem encPkLoop3Atom_len : encPkLoop3Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop3Atom_norel : encPkLoop3Atom.relocs = [] := rfl
theorem encPkLoop3Atom_align : Nat.max encPkLoop3Atom.align 4 % 4 = 0 := rfl

@[expose] def decPkLoop0Atom : AtomSep.ObjLink.CodeAtom := subAtom 2008 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3ca8 0x60)
theorem decPkLoop0Atom_len : decPkLoop0Atom.bytes.length = 0x60 := by decide +kernel
theorem decPkLoop0Atom_norel : decPkLoop0Atom.relocs = [] := rfl
theorem decPkLoop0Atom_align : Nat.max decPkLoop0Atom.align 4 % 4 = 0 := rfl

@[expose] def decPkLoop1Atom : AtomSep.ObjLink.CodeAtom := subAtom 2009 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3dc0 0x60)
theorem decPkLoop1Atom_len : decPkLoop1Atom.bytes.length = 0x60 := by decide +kernel
theorem decPkLoop1Atom_norel : decPkLoop1Atom.relocs = [] := rfl
theorem decPkLoop1Atom_align : Nat.max decPkLoop1Atom.align 4 % 4 = 0 := rfl

@[expose] def decPkLoop2Atom : AtomSep.ObjLink.CodeAtom := subAtom 2010 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3ee4 0x60)
theorem decPkLoop2Atom_len : decPkLoop2Atom.bytes.length = 0x60 := by decide +kernel
theorem decPkLoop2Atom_norel : decPkLoop2Atom.relocs = [] := rfl
theorem decPkLoop2Atom_align : Nat.max decPkLoop2Atom.align 4 % 4 = 0 := rfl

@[expose] def decPkLoop3Atom : AtomSep.ObjLink.CodeAtom := subAtom 2011 (kyber_slice_bytes% kyberDecapsNeonAtom 0x4004 0x60)
theorem decPkLoop3Atom_len : decPkLoop3Atom.bytes.length = 0x60 := by decide +kernel
theorem decPkLoop3Atom_norel : decPkLoop3Atom.relocs = [] := rfl
theorem decPkLoop3Atom_align : Nat.max decPkLoop3Atom.align 4 % 4 = 0 := rfl

private theorem deser12_lt15_of_bne {c : Nat} (hc : c < 16)
    (hbr : (!(BitVec.ofNat 64 (32 * c) + 32#64 == 512#64)) = true) : c < 15 := by
  by_contra hge; have h15 : c = 15 := by omega
  subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)

private theorem deser12_eq15_of_bne {c : Nat} (hc : c < 16)
    (hbr : (!(BitVec.ofNat 64 (32 * c) + 32#64 == 512#64)) = false) : c = 15 := by
  by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))

local macro "prove_pk_mod_loop" parentAtom:ident parentLen:ident
    sub:ident subLen:ident subNoRel:ident subAlign:ident startOff:num endOff:num
    t0F:ident t1F:ident mkRb:term:max
    hcode:ident hbs:ident hx8:ident hdst:ident hsrc:ident hv0:term:max hv1:term:max hv6:term:max
    hcont:ident rb:ident srcPtr:ident dstPtr:ident dq:ident bs:ident : tactic =>
  `(tactic| (
    refine step_deser12_loop16 (parentAtom := $parentAtom) (sub := $sub)
      $startOff 0x60 $endOff (deser12ModPairAt $bs)
      (fun c rbC => ∃ t0 t1 nz v2 v3 v4 v5, rbC = $mkRb c t0 t1 nz v2 v3 v4 v5)
      (ptsToUninit512_init_pairs $dstPtr (deser12ModPairAt $bs))
      (($hcode).trans (codeAtomLoaded_subslice_noRelocs (len := 0x60) $parentLen (by decide +kernel)))
      rfl
      ⟨($rb).$t0F, ($rb).$t1F, ($rb).pstate, ($rb).simd.v2, ($rb).simd.v3, ($rb).simd.v4, ($rb).simd.v5,
        by dsimp only; rw [BitVec.add_zero, ← $hx8, ← $hdst, ← $hsrc]⟩
      (fun c hc _rbC hrb htaken hdone => by
        rcases hrb with ⟨t0, t1, nz, v2, v3, v4, v5, hrb_eq⟩
        subst hrb_eq
        rcases slice24_sublengths $hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
        have hfocus4 := ptsTo_focus_slice24_4 $srcPtr $dq $bs $hbs c hc
        have huninit := uninitSlots_step32 $dstPtr c hc
        conv in regsOwn _ => dsimp only; rw [($hv0), ($hv1), ($hv6)]
        conv in ptsTo $srcPtr $dq $bs => rw [hfocus4]
        conv in uninitSlots _ _ _ _ => rw [huninit]
        sym_kyber_seg $sub $subLen $subNoRel $subAlign to 0x5c
        have hmerge_in := hfocus4.symm
        have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 $dstPtr (deser12ModPairAt $bs) c hc
        dsimp only [deser12ModPairAt, deser12RawPairAt, Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
        sym_branch hbr
        · have hc15 : c < 15 := deser12_lt15_of_bne hc hbr
          conv in ptsTo ($dstPtr + _) .full _ =>
            simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq,
              mask_0x0fff_128_eq, atomsep_cmhs8h_eq, mask_0xf2ff_128_eq, atomsep_add8h_eq]
          sep_rw [hmerge_in]; sep_rw [hmerge_out]
          deser12_let_goal_rb rbNext
          exact AtomSep.Reaches.mono_pre (by sep_perm)
            (htaken hc15 rbNext ⟨rbNext.$t0F, rbNext.$t1F, rbNext.pstate,
              rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5,
              by dsimp +zetaDelta only [rbNext]; rw [($hv0), ($hv1), ($hv6), ← BitVec.ofNat_add (32 * c) 32,
                show 32 * c + 32 = 32 * (c + 1) by omega, show 24 * c + 24 = 24 * (c + 1) by omega]⟩)
        · have hc15 : c = 15 := deser12_eq15_of_bne hc hbr
          conv in ptsTo ($dstPtr + _) .full _ =>
            simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq,
              mask_0x0fff_128_eq, atomsep_cmhs8h_eq, mask_0xf2ff_128_eq, atomsep_add8h_eq]
          sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
          sep_rw [show uninitSlots $dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = AtomSep.emp from rfl]
          deser12_let_goal_rb rbNext
          exact AtomSep.Reaches.mono_pre (by sep_perm)
            (hdone rfl rbNext ⟨rbNext.$t0F, rbNext.$t1F, rbNext.pstate,
              rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5,
              by dsimp +zetaDelta only [rbNext]; rw [($hv0), ($hv1), ($hv6)]; rfl⟩))
      (fun rb' hrb' hlen_out => by
        obtain ⟨hp_eq, hbnd, hrep⟩ := deser12ModPoly_spec (bs := $bs) (by omega)
        exact $hcont rb' _ hrb' hlen_out hp_eq hbnd hrep)))

/-! ## 2. `kyber_encapsulate` Loops (`+0x0364`, `+0x0478`, `+0x0594`, `+0x06ac`) -/

theorem enc_pk_mod_loop0_0364 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx23 : rb.x23 = dstPtr) (hx9 : rb.x9 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x23 := dstPtr, x9 := srcPtr + 384#64, x10 := t0, x11 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x03c4#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0364#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  prove_pk_mod_loop kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    encPkLoop0Atom encPkLoop0Atom_len encPkLoop0Atom_norel encPkLoop0Atom_align 0x0364 0x03c4 x10 x11
    (fun c t0 t1 nz v2 v3 v4 v5 => { rb with
      x8 := BitVec.ofNat 64 (32 * c), x23 := dstPtr, x9 := srcPtr + BitVec.ofNat 64 (24 * c),
      x10 := t0, x11 := t1, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    hcode hbs hx8 hx23 hx9 hv0 hv1 hv6 hcont rb srcPtr dstPtr dq bs

theorem enc_pk_mod_loop1_0478 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx26 : rb.x26 = dstPtr) (hx21 : rb.x21 = srcPtr)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x26 := dstPtr, x21 := srcPtr + 384#64, x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x04d8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0478#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  prove_pk_mod_loop kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    encPkLoop1Atom encPkLoop1Atom_len encPkLoop1Atom_norel encPkLoop1Atom_align 0x0478 0x04d8 x9 x10
    (fun c t0 t1 nz v2 v3 v4 v5 => { rb with
      x8 := BitVec.ofNat 64 (32 * c), x26 := dstPtr, x21 := srcPtr + BitVec.ofNat 64 (24 * c),
      x9 := t0, x10 := t1, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    hcode hbs hx8 hx26 hx21 hv0 hv1 hv6 hcont rb srcPtr dstPtr dq bs

theorem enc_pk_mod_loop2_0594 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx21 : rb.x21 = dstPtr) (hx23 : rb.x23 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x21 := dstPtr, x23 := srcPtr + 384#64, x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x05f4#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0594#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  prove_pk_mod_loop kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    encPkLoop2Atom encPkLoop2Atom_len encPkLoop2Atom_norel encPkLoop2Atom_align 0x0594 0x05f4 x9 x10
    (fun c t0 t1 nz v2 v3 v4 v5 => { rb with
      x8 := BitVec.ofNat 64 (32 * c), x21 := dstPtr, x23 := srcPtr + BitVec.ofNat 64 (24 * c),
      x9 := t0, x10 := t1, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    hcode hbs hx8 hx21 hx23 hv0 hv1 hv6 hcont rb srcPtr dstPtr dq bs

theorem enc_pk_mod_loop3_06ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx21 : rb.x21 = dstPtr) (hx19 : rb.x19 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x21 := dstPtr, x19 := srcPtr + 384#64, x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x070c#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x06ac#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  prove_pk_mod_loop kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    encPkLoop3Atom encPkLoop3Atom_len encPkLoop3Atom_norel encPkLoop3Atom_align 0x06ac 0x070c x9 x10
    (fun c t0 t1 nz v2 v3 v4 v5 => { rb with
      x8 := BitVec.ofNat 64 (32 * c), x21 := dstPtr, x19 := srcPtr + BitVec.ofNat 64 (24 * c),
      x9 := t0, x10 := t1, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    hcode hbs hx8 hx21 hx19 hv0 hv1 hv6 hcont rb srcPtr dstPtr dq bs

/-! ## 3. `kyber_decapsulate` Loops (`+0x3ca8`, `+0x3dc0`, `+0x3ee4`, `+0x4004`) -/

theorem dec_pk_mod_loop0_3ca8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx19 : rb.x19 = dstPtr) (hx9 : rb.x9 = srcPtr + 12#64)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x19 := dstPtr, x9 := srcPtr + 396#64, x10 := t0, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d08#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3ca8#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  refine step_deser12_loop16 (parentAtom := kyberDecapsNeonAtom) (sub := decPkLoop0Atom)
    0x3ca8 0x60 0x3d08 (deser12ModPairAt bs)
    (fun c rbC => ∃ t0 nz v2 v3 v4 v5, rbC = { rb with x8 := BitVec.ofNat 64 (32 * c), x19 := dstPtr, x9 := srcPtr + BitVec.ofNat 64 (24 * c + 12), x10 := t0, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    (ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs))
    (hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x60) kyberDecapsNeonAtom_bytes_len (by decide +kernel)))
    rfl
    ⟨rb.x10, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by dsimp only; rw [← hx8, ← hx19, ← hx9]⟩
    (fun c hc _rbC hrb htaken hdone => by
      rcases hrb with ⟨t0, nz, v2, v3, v4, v5, rfl⟩
      rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
      have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
      rw [deser12_preoff12_0 srcPtr hc, deser12_preoff12_8 srcPtr hc] at hfocus4
      have huninit := uninitSlots_step32 dstPtr c hc
      conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
      conv in ptsTo srcPtr dq bs => rw [hfocus4]
      conv in uninitSlots _ _ _ _ => rw [huninit]
      sym_kyber_seg decPkLoop0Atom decPkLoop0Atom_len decPkLoop0Atom_norel decPkLoop0Atom_align to 0x5c
      have hmerge_in := hfocus4.symm
      have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
      dsimp only [deser12ModPairAt, deser12RawPairAt, Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
      sym_branch hbr
      · have hc15 : c < 15 := deser12_lt15_of_bne hc hbr
        conv in ptsTo (dstPtr + _) .full _ =>
          simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq,
            mask_0x0fff_128_eq, atomsep_cmhs8h_eq, mask_0xf2ff_128_eq, atomsep_add8h_eq]
        sep_rw [hmerge_in]; sep_rw [hmerge_out]
        deser12_let_goal_rb rbNext
        exact AtomSep.Reaches.mono_pre (by sep_perm) (htaken hc15 rbNext ⟨rbNext.x10, rbNext.pstate, rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32, show 32 * c + 32 = 32 * (c + 1) by omega, show 24 * c + 12 + 24 = 24 * (c + 1) + 12 by omega]⟩)
      · have hc15 : c = 15 := deser12_eq15_of_bne hc hbr
        conv in ptsTo (dstPtr + _) .full _ =>
          simp (config := { zetaDelta := true }) only [atomsep_tbl1_eq, atomsep_ushl8h_eq,
            mask_0x0fff_128_eq, atomsep_cmhs8h_eq, mask_0xf2ff_128_eq, atomsep_add8h_eq]
        sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
        sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = AtomSep.emp from rfl]
        deser12_let_goal_rb rbNext
        exact AtomSep.Reaches.mono_pre (by sep_perm) (hdone rfl rbNext ⟨rbNext.x10, rbNext.pstate, rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv1, hv6]; rfl⟩))
    (fun rb' hrb' hlen_out => by
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      exact hcont rb' _ hrb' hlen_out hp_eq hbnd hrep)

theorem dec_pk_mod_loop1_3dc0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx22 : rb.x22 = dstPtr) (hx21 : rb.x21 = srcPtr)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x22 := dstPtr, x21 := srcPtr + 384#64, x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e20#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3dc0#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  prove_pk_mod_loop kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    decPkLoop1Atom decPkLoop1Atom_len decPkLoop1Atom_norel decPkLoop1Atom_align 0x3dc0 0x3e20 x9 x10
    (fun c t0 t1 nz v2 v3 v4 v5 => { rb with
      x8 := BitVec.ofNat 64 (32 * c), x22 := dstPtr, x21 := srcPtr + BitVec.ofNat 64 (24 * c),
      x9 := t0, x10 := t1, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    hcode hbs hx8 hx22 hx21 hv0 hv1 hv6 hcont rb srcPtr dstPtr dq bs

theorem dec_pk_mod_loop2_3ee4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx22 : rb.x22 = dstPtr) (hx19 : rb.x19 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x22 := dstPtr, x19 := srcPtr + 384#64, x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f44#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3ee4#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  prove_pk_mod_loop kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    decPkLoop2Atom decPkLoop2Atom_len decPkLoop2Atom_norel decPkLoop2Atom_align 0x3ee4 0x3f44 x9 x10
    (fun c t0 t1 nz v2 v3 v4 v5 => { rb with
      x8 := BitVec.ofNat 64 (32 * c), x22 := dstPtr, x19 := srcPtr + BitVec.ofNat 64 (24 * c),
      x9 := t0, x10 := t1, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    hcode hbs hx8 hx22 hx19 hv0 hv1 hv6 hcont rb srcPtr dstPtr dq bs

theorem dec_pk_mod_loop3_4004 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx19 : rb.x19 = dstPtr) (hx21 : rb.x21 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x19 := dstPtr, x21 := srcPtr + 384#64, x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4064#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4004#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  prove_pk_mod_loop kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    decPkLoop3Atom decPkLoop3Atom_len decPkLoop3Atom_norel decPkLoop3Atom_align 0x4004 0x4064 x9 x10
    (fun c t0 t1 nz v2 v3 v4 v5 => { rb with
      x8 := BitVec.ofNat 64 (32 * c), x19 := dstPtr, x21 := srcPtr + BitVec.ofNat 64 (24 * c),
      x9 := t0, x10 := t1, pstate := nz, simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    hcode hbs hx8 hx19 hx21 hv0 hv1 hv6 hcont rb srcPtr dstPtr dq bs

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc
