/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Encaps `SampleNTT` Per-Row Shift & `4 × 3` `memcpy` Dispatch (`KyberSampleEncapsa`)

Proves `enc_row_copy_ok` (`kyberEncapsNeonAtom` `+0x3780 -> +0x07cc`), shifting the four `512`-byte
sampled polynomials in `sp + 0x0a30..0x12b0`, executing the four `memcpy` bounce triples into
`sp + 0x3250 + 0x800 * i + 0x200 * j` (`j = 0..3`), restoring scratch buffers to `ptsToUninit`,
and discharging `PolyBounded16 3328` and `PolyRepresents` via `sampleMatrixPoly_of_clamped256`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa

open Arm64 (word32OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement relocSiteAt CodeAtomLoaded)
open CryptoGames.MLKEM (bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap slotWordsFrom slot34WordsAt poly32WordsAt
  unfold_slot544_to_words34 fold_words32_to_take512
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memcpy_uninit step_sample_memcpy_overwrite
  RowClampedInv enter_seg_block exit_seg_block exit_seg_block_back
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (sampleMatrixPoly_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  KyberSampleEncapsPlacement EncapsSampleCtx encRowConsts
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a (
  EncPostSqueezeRegsLocal cnts4_60c0_eq slots4_0a30_eq
)

/-! ## 1. Output Polynomial Bundle & Shared Shift/Copy Combinators -/

/-- Functional and range guarantees for the `(i, j)` sampled matrix polynomial (`512` B). -/
@[expose] def EncSamplePolyOk (rho : List (BitVec 8)) (i j : Nat) (pBs : List (BitVec 8)) : Prop :=
  let matPoly := ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly
  pBs.length = 512 ∧
  bytesToPoly16 pBs = matPoly.map (BitVec.ofNat 16 ·) ∧
  PolyBounded16 3328 (bytesToPoly16 pBs) ∧
  PolyRepresents (bytesToPoly16 pBs) matPoly

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {addr : BitVec 64} {len : Nat}
    {post : BitVec 64 → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full bs ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsToUninit addr len ∗ rAfter))) post := by
  rw [AtomSep.Reaches.iff_execAt]
  have hperm1 :
      ((ctx ∗ (regsAtom ∗ (ptsToUninit addr len ∗ rAfter))) ∗
        (∀ₛ pc', post pc' -∗ AtomSep.ExecAt onExit pc')) =
      (ptsToUninit addr len ∗
        ((ctx ∗ (regsAtom ∗ rAfter)) ∗ (∀ₛ pc', post pc' -∗ AtomSep.ExecAt onExit pc'))) := by
    apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hperm1]
  refine AtomSep.ExecAt.materialize_uninit addr len fun bs hbs => ?_
  exact AtomSep.Entails.trans (by sep_perm) (AtomSep.Reaches.iff_execAt.mp (h bs hbs))

theorem split_hdr128_0_4_at (sp : BitVec 64) (off off8 : Nat) (h8 : off + 8 = off8 := by decide) :
    ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0x00000000000000040000000000000000#128) =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
        ptsTo (sp + BitVec.ofNat 64 off8) .full (leBytes64 4#64)) := by
  subst h8
  rw [show leBytes128 0x00000000000000040000000000000000#128 = leBytes64 0#64 ++ leBytes64 4#64 by decide,
      AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
      AtomSep.length_leBytes64, AtomSep.atomAddr_add_off_add sp off 8]

theorem merge_8_512 {sp : BitVec 64} (off off8 : Nat) (hoff8 : off + 8 = off8)
    {hdr p : List (BitVec 8)} (hhdr : hdr.length = 8) (hp : p.length = 512) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full hdr ∗ ptsTo (sp + BitVec.ofNat 64 off8) .full p) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (hdr ++ p) := by
  subst hoff8
  rw [AtomSep.ptsTo_append (by rw [hhdr, hp]; decide), hhdr, AtomSep.atomAddr_add_off_add sp off 8]

theorem rowPtr_eq_at {sp : BitVec 64} (base : Nat) {i : Nat} (hi : i < 4) :
    (sp + BitVec.ofNat 64 base) + (BitVec.ofNat 64 i <<< 11) =
      sp + BitVec.ofNat 64 (base + 0x800 * i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [BitVec.add_assoc, show (0#64 <<< 11 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]; rfl
  · rw [BitVec.add_assoc, show (1#64 <<< 11 : BitVec 64) = 2048#64 from rfl, ← BitVec.ofNat_add]
  · rw [BitVec.add_assoc, show (2#64 <<< 11 : BitVec 64) = 4096#64 from rfl, ← BitVec.ofNat_add]
  · rw [BitVec.add_assoc, show (3#64 <<< 11 : BitVec 64) = 6144#64 from rfl, ← BitVec.ofNat_add]

theorem uninit_split2 (sp : BitVec 64) (off offA lenA lenB lenT : Nat)
    (h1 : off + lenA = offA := by decide) (h2 : lenA + lenB = lenT := by decide)
    (hb : lenA + lenB ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 off) lenT =
      (ptsToUninit (sp + BitVec.ofNat 64 off) lenA ∗ ptsToUninit (sp + BitVec.ofNat 64 offA) lenB) := by
  subst h1 h2; rw [AtomSep.ptsToUninit_add hb, AtomSep.atomAddr_add_off_add sp off lenA]

theorem uninit_merge_4x8 (sp : BitVec 64) (o0 o1 o2 o3 : Nat)
    (h1 : o0 + 8 = o1 := by decide) (h2 : o1 + 8 = o2 := by decide)
    (h3 : o2 + 8 = o3 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 8 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o1) 8 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o2) 8 ∗ ptsToUninit (sp + BitVec.ofNat 64 o3) 8))) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 32 := by
  subst h1 h2 h3; symm
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem uninit_merge_104 (sp : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 : Nat)
    (h1 : o0 + 8 = o1 := by decide) (h2 : o1 + 16 = o2 := by decide)
    (h3 : o2 + 16 = o3 := by decide) (h4 : o3 + 16 = o4 := by decide)
    (h5 : o4 + 16 = o5 := by decide) (h6 : o5 + 16 = o6 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 8 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o1) 16 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o2) 16 ∗
        (ptsToUninit (sp + BitVec.ofNat 64 o3) 16 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o4) 16 ∗
          (ptsToUninit (sp + BitVec.ofNat 64 o5) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 o6) 16)))))) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 104 := by
  subst h1 h2 h3 h4 h5 h6; symm
  rw [show (104 : Nat) = 8 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem uninit_merge_2176 (sp : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 : Nat)
    (h1 : o0 + 16 = o1 := by decide) (h2 : o1 + 512 = o2 := by decide)
    (h3 : o2 + 512 = o3 := by decide) (h4 : o3 + 512 = o4 := by decide)
    (h5 : o4 + 512 = o5 := by decide) (h6 : o5 + 8 = o6 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 16 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o1) 512 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o2) 512 ∗
        (ptsToUninit (sp + BitVec.ofNat 64 o3) 512 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o4) 512 ∗
          (ptsToUninit (sp + BitVec.ofNat 64 o5) 8 ∗ ptsToUninit (sp + BitVec.ofNat 64 o6) 104)))))) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 2176 := by
  subst h1 h2 h3 h4 h5 h6; symm
  rw [show (2176 : Nat) = 16 + (512 + (512 + (512 + (512 + (8 + 104))))) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem uninit_merge_2016 (sp : BitVec 64) (o0 o1 o2 : Nat)
    (h1 : o0 + 8 = o1 := by decide) (h2 : o1 + 512 = o2 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 8 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o1) 512 ∗ ptsToUninit (sp + BitVec.ofNat 64 o2) 1496)) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 2016 := by
  subst h1 h2; symm
  rw [show (2016 : Nat) = 8 + (512 + 1496) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem step_col_bounce_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {atom : CodeAtom} {ctx R : SepProp} [SepPersistent ctx]
    {sp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hsym : pl.symAddr "memcpy" = pl.atomAddr VerifiedLibraries.MuslRust.memcpyAtom.id) (halign : Nat.max atom.align 4 % 4 = 0)
    (bufA bufA8 bufB bufB8 : Nat)
    (hA8 : bufA + 8 = bufA8) (hB8 : bufB + 8 = bufB8)
    (hABnd : bufA + 520 ≤ 0x8000) (hBBnd : bufB + 520 ≤ 0x8000)
    {Keep : MachineRegs → Prop} (hKeepSp : ∀ rb, Keep rb → rb.sp = sp)
    (hKeepCS : ∀ rb rb', Keep rb → CalleeSavedPreserved rb rb' → Keep rb')
    {hdr8 pBs : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp : pBs.length = 512)
    (off1 off2 off3 srcOff dstOff : Nat) (hsrcOff : srcOff + 512 ≤ 0x8000) (hdstOff : dstOff + 512 ≤ 0x800)
    (hven1 : pl.veneerAt atom.id off1 = none)
    (hrel1 : relocSiteAt atom.relocs off1 = some ⟨off1, .call26, .sym "memcpy" false, 0⟩)
    (hw1 : (word32OfBytesLE atom.bytes off1) &&& 0xfc000000#32 = 0x94000000#32)
    (hven2 : pl.veneerAt atom.id off2 = none)
    (hrel2 : relocSiteAt atom.relocs off2 = some ⟨off2, .call26, .sym "memcpy" false, 0⟩)
    (hw2 : (word32OfBytesLE atom.bytes off2) &&& 0xfc000000#32 = 0x94000000#32)
    (hven3 : pl.veneerAt atom.id off3 = none)
    (hrel3 : relocSiteAt atom.relocs off3 = some ⟨off3, .call26, .sym "memcpy" false, 0⟩)
    (hw3 : (word32OfBytesLE atom.bytes off3) &&& 0xfc000000#32 = 0x94000000#32)
    (hmid_step : ∀ (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp), Keep rb1 →
      (∀ rb2 : MachineRegs, Keep rb2 →
        rb2.x0 = sp + BitVec.ofNat 64 bufB → rb2.x1 = sp + BitVec.ofNat 64 bufA → rb2.x2.toNat = 520 →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off2) (ctx ∗ (regsOwn rb2 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off1 + 4)) (ctx ∗ (regsOwn rb1 ∗ rT)) pst)
    (hfin_step : ∀ (rb3 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp), Keep rb3 →
      (∀ rb4 : MachineRegs, Keep rb4 →
        rb4.x0 = rowPtr + BitVec.ofNat 64 dstOff → rb4.x1 = sp + BitVec.ofNat 64 bufB8 → rb4.x2.toNat = 512 →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off3) (ctx ∗ (regsOwn rb4 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off2 + 4)) (ctx ∗ (regsOwn rb3 ∗ rT)) pst)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hkeep : Keep rb)
    (hx0 : rb.x0 = sp + BitVec.ofNat 64 bufA8) (hx1 : rb.x1 = sp + BitVec.ofNat 64 srcOff) (hx2 : rb.x2.toNat = 512)
    (hcont : ∀ rb' : MachineRegs, Keep rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off3 + 4))
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗
           ptsToUninit (sp + BitVec.ofNat 64 bufB) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off1)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufB) 520 ∗
         ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R))) post := by
  have h520 : (hdr8 ++ pBs).length = 520 := by rw [List.length_append, hhdr, hp]
  have hd_bnd : (rowPtr + BitVec.ofNat 64 dstOff).toNat + 512 ≤ 2 ^ 64 := by
    by_cases h0 : dstOff = 0
    · subst h0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine step_sample_memcpy_uninit hcode hmemcpy hsym hven1 hrel1 hw1 halign
    (by rw [hKeepSp rb hkeep]; exact hsp16) hx0 hx1 hx2 hp
    (sp_off_no_wrap hspBnd (by omega)) (sp_off_no_wrap hspBnd hsrcOff) fun rb1 hcs1 _ => ?_
  refine hmid_step rb1 _ post (hKeepCS rb rb1 hkeep hcs1) fun rb2 hk2 hx0_2 hx1_2 hx2_2 => ?_
  refine AtomSep.Reaches.mono_pre
    (by rw [← merge_8_512 bufA bufA8 hA8 hhdr hp]; sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb2 ∗
        (ptsToUninit (sp + BitVec.ofNat 64 bufB) 520 ∗
          ptsTo (sp + BitVec.ofNat 64 bufA) .full (hdr8 ++ pBs) ∗
          ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
          ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R))) ?_
  refine step_sample_memcpy_uninit hcode hmemcpy hsym hven2 hrel2 hw2 halign
    (by rw [hKeepSp rb2 hk2]; exact hsp16) hx0_2 hx1_2 hx2_2 h520
    (sp_off_no_wrap hspBnd hBBnd) (sp_off_no_wrap hspBnd hABnd) fun rb3 hcs3 _ => ?_
  refine hfin_step rb3 _ post (hKeepCS rb2 rb3 hk2 hcs3) fun rb4 hk4 hx0_4 hx1_4 hx2_4 => ?_
  rw [← merge_8_512 bufB bufB8 hB8 hhdr hp, ← merge_8_512 bufA bufA8 hA8 hhdr hp]
  refine AtomSep.Reaches.mono_pre (by sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb4 ∗ (ptsTo (sp + BitVec.ofNat 64 bufA8) .full pBs ∗
        (ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsTo (sp + BitVec.ofNat 64 bufB) .full hdr8 ∗
         ptsTo (sp + BitVec.ofNat 64 bufB8) .full pBs ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R)))) ?_
  refine bupd_uninit_at_tail hp rfl ?_
  refine AtomSep.Reaches.mono_pre (by sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb4 ∗
        (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 bufB8) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufB) .full hdr8 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗ R))) ?_
  refine step_sample_memcpy_overwrite hcode hmemcpy hsym hven3 hrel3 hw3 halign
    (by rw [hKeepSp rb4 hk4]; exact hsp16) hx0_4 hx1_4 hx2_4
    List.length_replicate hp hd_bnd (sp_off_no_wrap hspBnd (by omega)) fun rb5 hcs5 _ => ?_
  have hk5 := hKeepCS rb4 rb5 hk4 hcs5
  refine AtomSep.Reaches.mono_pre
    (by rw [← merge_8_512 bufB bufB8 hB8 hhdr hp]; sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb5 ∗ (ptsTo (sp + BitVec.ofNat 64 bufB) .full (hdr8 ++ pBs) ∗
        (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full pBs ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗ R)))) ?_
  refine bupd_uninit_at_tail h520 rfl ?_
  exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb5 hk5)

/-! ## 2. Encaps Sub-Atoms & NEON Slot-Shift Phase (`+0x3780 -> +0x3b9c`) -/

local macro "def_enc_sub" nm:ident id:num off:num len:num : command => do
  let lenNm := Lean.mkIdent (nm.getId.appendAfter "_len")
  let nrNm := Lean.mkIdent (nm.getId.appendAfter "_norel")
  let alNm := Lean.mkIdent (nm.getId.appendAfter "_align")
  let subNm := Lean.mkIdent (nm.getId.appendAfter "_sub")
  `(@[expose] def $nm : CodeAtom := subAtom $id (slice_atom_bytes% kyberEncapsNeonAtom $off $len)
    theorem $lenNm : ($nm).bytes.length = $len := by decide +kernel
    theorem $nrNm : ($nm).relocs = [] := rfl
    theorem $alNm : Nat.max ($nm).align 4 % 4 = 0 := rfl
    set_option maxRecDepth 2000 in
    theorem $subNm (pl : LinkPlacement) :
        CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
          CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 $off)) := by
      rw [show $nm = subAtom $id ($nm).bytes from rfl]
      exact codeAtomLoaded_subslice_noRelocs (start := $off) (len := $len)
        kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rfl (by decide +kernel) rfl)

def_enc_sub encShift1Atom 1140 0x3780 0x1ec
def_enc_sub encShift2Atom 1141 0x396c 0x228
def_enc_sub encShift3Atom 1155 0x3b94 0x08
def_enc_sub encCol0PreAtom 1142 0x3b9c 0x2c
def_enc_sub encCol0MidAtom 1143 0x3bcc 0x14
def_enc_sub encCol0FinAtom 1144 0x3be4 0x14
def_enc_sub encCol1BrAtom 1145 0x3bfc 0x28
def_enc_sub encCol1MidAtom 1146 0x3c28 0x14
def_enc_sub encCol1FinAtom 1147 0x3c40 0x14
def_enc_sub encCol2BrAtom 1148 0x3c58 0x30
def_enc_sub encCol2MidAtom 1149 0x3c8c 0x14
def_enc_sub encCol2FinAtom 1150 0x3ca4 0x14
def_enc_sub encCol3BrAtom 1151 0x3cbc 0x20
def_enc_sub encCol3MidAtom 1152 0x3ce0 0x14
def_enc_sub encCol3FinAtom 1153 0x3cf8 0x14
def_enc_sub encCol3JmpAtom 1154 0x3d10 0x08

private theorem kyberEncapsNeonAtom_align : Nat.max kyberEncapsNeonAtom.align 4 % 4 = 0 := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem enc_shift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x20 = BitVec.ofNat 64 i → rb'.x21 = pl.atomAddr keccakRcAtom.id →
      rb'.x24 = sp + 0x69c8#64 → rb'.x25 = 0#64 → rb'.x26 = sp + 0x60c0#64 →
      rb'.x27 = 544#64 → rb'.x28 = 4#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b9c#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           ptsTo (sp + 0x0a40#64) .full ((packHalfwordsLE h0).take 512) ∗
           ptsTo (sp + 0x0c40#64) .full ((packHalfwordsLE h1).take 512) ∗
           ptsTo (sp + 0x0e40#64) .full ((packHalfwordsLE h2).take 512) ∗
           ptsTo (sp + 0x1040#64) .full ((packHalfwordsLE h3).take 512) ∗
           ptsToUninit (sp + 0x0a30#64) 16 ∗ ptsToUninit (sp + 0x1240#64) 8 ∗
           ptsToUninit (sp + 0x1248#64) 104 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗ R))) post := by
  have hb0 : (packHalfwordsLE h0).length = 544 := by rw [packHalfwordsLE_length, hh0]
  have hb1 : (packHalfwordsLE h1).length = 544 := by rw [packHalfwordsLE_length, hh1]
  have hb2 : (packHalfwordsLE h2).length = 544 := by rw [packHalfwordsLE_length, hh2]
  have hb3 : (packHalfwordsLE h3).length = 544 := by rw [packHalfwordsLE_length, hh3]
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, _, _, hx24, _, hx26, hx27, hx29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx24 hx26 hx27 hx29; cases hsp.symm
  rw [slots4_0a30_eq sp h0 h1 h2 h3,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0a30) hb0,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0c50) hb1,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0e70) hb2,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x1090) hb3]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  unfold encRowConsts; flat_sp
  refine enter_seg_block 0x3780 hctx.code (encShift1Atom_sub pl) ?_
  sym_sample_seg encShift1Atom encShift1Atom_len encShift1Atom_norel encShift1Atom_align hsp16 to 0x1ec
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x3780 0x1ec; flat_sp; pull_sp sp [0x0a30]; rw [split_hdr128_0_4_at sp 0x0a30 0x0a38]; flat_sp
  rw [hrbS1]
  refine enter_seg_block 0x396c hctx.code (encShift2Atom_sub pl) ?_
  sym_sample_seg encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x228
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x396c 0x228; flat_sp; prep_sp16 sp [] [0x1240]
  rw [uninit_split2 sp 0x1240 0x1248 8 8 16]; flat_sp; rw [hrbS2]
  refine enter_seg_block 0x3b94 hctx.code (encShift3Atom_sub pl) ?_
  sym_sample_seg encShift3Atom encShift3Atom_len encShift3Atom_norel encShift3Atom_align hsp16 to 0x04
  sym_branch hbr
  refine bind_regs_code fun rb' hrb' => ?_
  exit_seg 0x3b94 0x08; flat_sp
  pull_sp16_group sp 0x0a40 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0a40 (packHalfwordsLE h0) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0c40 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0c40 (packHalfwordsLE h1) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0e40 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0e40 (packHalfwordsLE h2) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x1040 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x1040 (packHalfwordsLE h3) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  uninit_sp8 sp [0x0a30, 0x0a38, 0x1240]
  pull_sp_group sp [0x0a30, 0x0a38]; rw [← uninit_split2 sp 0x0a30 0x0a38 8 8 16]
  prep_sp16_flat sp [] [0x1250, 0x1260, 0x1270, 0x1280, 0x1290, 0x12a0]
  pull_sp_group sp [0x1248, 0x1250, 0x1260, 0x1270, 0x1280, 0x1290, 0x12a0]
  rw [uninit_merge_104 sp 0x1248 0x1250 0x1260 0x1270 0x1280 0x1290 0x12a0]
  pull_sp_group sp [0x090, 0x0a0, 0x0b0, 0x0c0, 0x0d8, 0x0e0, 0x0e8, 0x110, 0x120, 0x130, 0x140, 0x150]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗ _))) post
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx1) (by rw [hrb']; exact hx19)
      (by rw [hrb']; exact hx20) (by rw [hrb']; exact hx21) (by rw [hrb']; exact hx24)
      (by rw [hrb']) (by rw [hrb']; exact hx26) (by rw [hrb']; exact hx27)
      (by rw [hrb']) (by rw [hrb']; exact hx29))
  sep_perm

/-! ## 3. Encaps `4 × 3` `memcpy` Column Dispatch (`+0x3b9c -> +0x07cc`) -/

@[expose] def EncColKeepRegs (pl : LinkPlacement) (sp fp rowPtr : BitVec 64) (i j : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = sp + 0x0a30#64 ∧ rb.x20 = rowPtr ∧
  rb.x21 = pl.atomAddr keccakRcAtom.id ∧ rb.x22 = BitVec.ofNat 64 (i + 1) ∧
  rb.x23 = BitVec.ofNat 64 j ∧ rb.x24 = sp + 0x69c8#64 ∧
  rb.x25 = 0#64 ∧ rb.x26 = sp + 0x60c0#64 ∧ rb.x27 = 544#64 ∧
  rb.x28 = 4#64 ∧ rb.x29 = fp

private theorem colKeep_of_cs {pl : LinkPlacement} {sp fp rowPtr : BitVec 64} {i j : Nat}
    {rb rb' : MachineRegs} (h : EncColKeepRegs pl sp fp rowPtr i j rb)
    (hcs : CalleeSavedPreserved rb rb') : EncColKeepRegs pl sp fp rowPtr i j rb' := by
  rcases h with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
    hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23,
    hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26,
    hcs.x27_eq.trans h27, hcs.x28_eq.trans h28, hcs.x29_eq.trans h29⟩

local macro "prove_mid5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb1 _ _ hk1 hc => by
    rcases hk1 with ⟨hs1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv1⟩; cases sv1; dsimp only at *; cases hs1.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb2 hrb2 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb2 (by rw [hrb2]; exact ⟨rfl, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; rfl))

local macro "prove_fin5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb3 _ _ hk3 hc => by
    rcases hk3 with ⟨hs3, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv3⟩; cases sv3; dsimp only at *; cases hs3.symm; cases h20.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb4 hrb4 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb4 (by rw [hrb4]; exact ⟨rfl, h19, rfl, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb4]; try (dsimp only; rw [BitVec.add_zero])) (by rw [hrb4]) (by rw [hrb4]; rfl))

local macro "step_enc_bounce" hpl:ident hctx:ident hsp16:ident hspBnd:ident hrowBnd:ident
    hhdr:ident hp:ident o1:num o2:num o3:num srcOff:num dstOff:num
    v1:term:max v2:term:max v3:term:max
    mOff:num mAtom:ident mLen:ident mNr:ident mAl:ident mSub:ident
    fOff:num fAtom:ident fLen:ident fNr:ident fAl:ident fSub:ident
    pl:ident hk0:ident hrb0:term:max hcont:term:max : term =>
  `(step_col_bounce_gen $hsp16 $hspBnd $hrowBnd ($hctx).code ($hctx).memcpy ($hpl).sym_memcpy
      kyberEncapsNeonAtom_align 0x70e0 0x70e8 0x68c0 0x68c8 rfl rfl (by decide) (by decide)
      (fun _ h => h.1) (fun _ _ => colKeep_of_cs) $hhdr $hp $o1 $o2 $o3 $srcOff $dstOff
      (by decide) (by decide) $v1 (by decide +kernel) (by decide +kernel)
      $v2 (by decide +kernel) (by decide +kernel) $v3 (by decide +kernel) (by decide +kernel)
      (prove_mid5 $mOff $mAtom $mLen $mNr $mAl $mSub $pl $hctx $hsp16)
      (prove_fin5 $fOff $fAtom $fLen $fNr $fAl $fSub $pl $hctx $hsp16)
      $hk0 (by rw [$hrb0:term]) (by rw [$hrb0:term]) (by rw [$hrb0:term]; rfl) $hcont)

set_option maxHeartbeats 400000 in
private theorem enc_col0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} (hi : i < 4) (hrowPtr : rowPtr = sp + BitVec.ofNat 64 (0x3250 + 0x800 * i))
    {hdr8 p0 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp0 : p0.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 (i + 1))
    (hx19 : rb.x19 = sp + 0x0a30#64) (hx20 : rb.x20 = BitVec.ofNat 64 i)
    (hx21 : rb.x21 = pl.atomAddr keccakRcAtom.id) (hx24 : rb.x24 = sp + 0x69c8#64)
    (hx25 : rb.x25 = 0#64) (hx26 : rb.x26 = sp + 0x60c0#64)
    (hx27 : rb.x27 = 544#64) (hx28 : rb.x28 = 4#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 1 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bfc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0#64) .full p0 ∗ ptsTo (sp + 0x0a40#64) .full p0 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b9c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x0a40#64) .full p0 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx24 hx25 hx26 hx27 hx28 hx29
  cases hsp.symm; subst hx1 hx19 hx20 hx25 hx28
  refine enter_seg_block 0x3b9c hctx.code (encCol0PreAtom_sub pl) ?_
  sym_sample_seg encCol0PreAtom encCol0PreAtom_len encCol0PreAtom_norel encCol0PreAtom_align hsp16 to 0x2c
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3b9c 0x2c
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 1 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, by dsimp only; rw [hrowPtr]; exact rowPtr_eq_at 0x3250 hi, hx21, rfl, rfl, hx24, rfl, hx26, hx27, rfl, hx29⟩
  exact step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp0 0x3bc8 0x3be0 0x3bf8 0x0a40 0
    hpl.ven_3bc8 hpl.ven_3be0 hpl.ven_3bf8
    0x3bcc encCol0MidAtom encCol0MidAtom_len encCol0MidAtom_norel encCol0MidAtom_align encCol0MidAtom_sub
    0x3be4 encCol0FinAtom encCol0FinAtom_len encCol0FinAtom_norel encCol0FinAtom_align encCol0FinAtom_sub
    pl hk0 hrb0 hcont

set_option maxHeartbeats 400000 in
private theorem enc_col1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p1 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp1 : p1.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 1 rb)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 2 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c58#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x200#64) .full p1 ∗ ptsTo (sp + 0x0c40#64) .full p1 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bfc#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x0c40#64) .full p1 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x200#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3bfc hctx.code (encCol1BrAtom_sub pl) ?_
  sym_sample_seg encCol1BrAtom encCol1BrAtom_len encCol1BrAtom_norel encCol1BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol1BrAtom encCol1BrAtom_len encCol1BrAtom_norel encCol1BrAtom_align hsp16 to 0x28
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3bfc 0x28
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 2 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  exact step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp1 0x3c24 0x3c3c 0x3c54 0x0c40 0x200
    hpl.ven_3c24 hpl.ven_3c3c hpl.ven_3c54
    0x3c28 encCol1MidAtom encCol1MidAtom_len encCol1MidAtom_norel encCol1MidAtom_align encCol1MidAtom_sub
    0x3c40 encCol1FinAtom encCol1FinAtom_len encCol1FinAtom_norel encCol1FinAtom_align encCol1FinAtom_sub
    pl hk0 hrb0 hcont

set_option maxHeartbeats 400000 in
private theorem enc_col2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p2 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp2 : p2.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 2 rb)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 3 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cbc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x400#64) .full p2 ∗ ptsTo (sp + 0x0e40#64) .full p2 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ ptsToUninit (sp + 0x1240#64) 8 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c58#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x1240#64) 8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
         ptsTo (sp + 0x0e40#64) .full p2 ∗ ptsTo (sp + 0x70e0#64) .full hdr8 ∗
         ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x400#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3c58 hctx.code (encCol2BrAtom_sub pl) ?_
  sym_sample_seg encCol2BrAtom encCol2BrAtom_len encCol2BrAtom_norel encCol2BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol2BrAtom encCol2BrAtom_len encCol2BrAtom_norel encCol2BrAtom_align hsp16 to 0x30
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3c58 0x30; flat_sp; uninit_sp8 sp [0x1240]
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  exact AtomSep.Reaches.mono_pre (by sep_perm)
    (step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp2 0x3c88 0x3ca0 0x3cb8 0x0e40 0x400
      hpl.ven_3c88 hpl.ven_3ca0 hpl.ven_3cb8
      0x3c8c encCol2MidAtom encCol2MidAtom_len encCol2MidAtom_norel encCol2MidAtom_align encCol2MidAtom_sub
      0x3ca4 encCol2FinAtom encCol2FinAtom_len encCol2FinAtom_norel encCol2FinAtom_align encCol2FinAtom_sub
      pl hk0 hrb0 hcont)

set_option maxHeartbeats 400000 in
private theorem enc_col3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p3 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp3 : p3.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 3 rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x600#64) .full p3 ∗ ptsTo (sp + 0x1040#64) .full p3 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cbc#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x1040#64) .full p3 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x600#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3cbc hctx.code (encCol3BrAtom_sub pl) ?_
  sym_sample_seg encCol3BrAtom encCol3BrAtom_len encCol3BrAtom_norel encCol3BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol3BrAtom encCol3BrAtom_len encCol3BrAtom_norel encCol3BrAtom_align hsp16 to 0x20
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3cbc 0x20
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  refine step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp3 0x3cdc 0x3cf4 0x3d0c 0x1040 0x600
    hpl.ven_3cdc hpl.ven_3cf4 hpl.ven_3d0c
    0x3ce0 encCol3MidAtom encCol3MidAtom_len encCol3MidAtom_norel encCol3MidAtom_align encCol3MidAtom_sub
    0x3cf8 encCol3FinAtom encCol3FinAtom_len encCol3FinAtom_norel encCol3FinAtom_align encCol3FinAtom_sub
    pl hk0 hrb0 (fun rb5 hk5 => ?_)
  rcases hk5 with ⟨hs5, h19_5, _, h21_5, h22_5, _, h24_5, _, h26_5, h27_5, _, h29_5⟩
  rcases rb5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv5⟩; cases sv5; dsimp only at *; cases hs5.symm; subst h22_5
  refine enter_seg_block 0x3d10 hctx.code (encCol3JmpAtom_sub pl) ?_
  sym_sample_seg encCol3JmpAtom encCol3JmpAtom_len encCol3JmpAtom_norel encCol3JmpAtom_align hsp16 to 0x04
  sym_step
  refine bind_regs_code fun rbJ hrbJ => ?_
  exit_seg_back 0x3d10 0x3544
  exact hcont rbJ (by rw [hrbJ]) (by rw [hrbJ]) (by rw [hrbJ]; exact h19_5)
    (by rw [hrbJ]; exact h21_5) (by rw [hrbJ]; exact h24_5) (by rw [hrbJ]; exact h26_5)
    (by rw [hrbJ]; exact h27_5) (by rw [hrbJ]; exact h29_5)

/-! ## 4. Full Per-Row Shift + Copy + Scratch-Restore Stepper (`+0x3780 -> +0x07cc`) -/

set_option maxHeartbeats 400000 in
theorem enc_row_copy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i extra : Nat} (hi : i < 4) {h0 h1 h2 h3 : List (BitVec 16)}
    (hinv : RowClampedInv rho i extra 256 256 256 256 h0 h1 h2 h3)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      EncSamplePolyOk rho i 0 p0 → EncSamplePolyOk rho i 1 p1 →
      EncSamplePolyOk rho i 2 p2 → EncSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full p0 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full p1 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full p2 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full p3 ∗
           ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗ cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
         slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  have hok0 := sampleMatrixPoly_of_clamped256 hrho hi (j := 0) (by decide) hinv.1
  have hok1 := sampleMatrixPoly_of_clamped256 hrho hi (j := 1) (by decide) hinv.2.1
  have hok2 := sampleMatrixPoly_of_clamped256 hrho hi (j := 2) (by decide) hinv.2.2.1
  have hok3 := sampleMatrixPoly_of_clamped256 hrho hi (j := 3) (by decide) hinv.2.2.2
  rw [← AtomSep.sepConj_assoc (cnts4 (sp + 0x60c0#64) 256 256 256 256) (slots4 (sp + 0x0a30#64) h0 h1 h2 h3),
      AtomSep.sepConj_comm (cnts4 (sp + 0x60c0#64) 256 256 256 256) (slots4 (sp + 0x0a30#64) h0 h1 h2 h3),
      AtomSep.sepConj_assoc]
  refine enc_shift_ok hctx hsp16 hinv.1.1.1 hinv.2.1.1.1 hinv.2.2.1.1.1 hinv.2.2.2.1.1 hps
    fun rbS hspS hx1S hx19S hx20S hx21S hx24S hx25S hx26S hx27S hx28S hx29S => ?_
  rw [cnts4_60c0_eq sp 256 256 256 256]; flat_sp
  uninit_sp8 sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]
  pull_sp_group sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]; rw [uninit_merge_4x8 sp 0x60c0 0x60c8 0x60d0 0x60d8]
  let rowPtr := sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)
  have hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64 := by
    dsimp only [rowPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hr0 : sp + BitVec.ofNat 64 (0x3250 + 0x800 * i) = rowPtr + 0#64 := (BitVec.add_zero _).symm
  have hr1 : sp + BitVec.ofNat 64 (0x3450 + 0x800 * i) = rowPtr + 0x200#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr2 : sp + BitVec.ofNat 64 (0x3650 + 0x800 * i) = rowPtr + 0x400#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr3 : sp + BitVec.ofNat 64 (0x3850 + 0x800 * i) = rowPtr + 0x600#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have h68c0 := uninit_split2 sp 0x68c0 0x6ac8 520 152 672
  have h70e0 := (uninit_merge_2016 sp 0x70e0 0x70e8 0x72e8).symm
  rw [hr0, hr1, hr2, hr3, h68c0, h70e0]; flat_sp; pull_sp sp [0x70e0]
  refine reaches_materialize_uninit fun hdr8 hhdr8 => ?_
  pull_sp rowPtr [0]; pull_sp sp [0x70e8, 0x0a40, 0x70e0, 0x68c0]
  refine enc_col0_ok hpl hctx hsp16 hspBnd hrowBnd hi rfl hhdr8 hok0.1
    hspS hx1S hx19S hx20S hx21S hx24S hx25S hx26S hx27S hx28S hx29S fun rbC0 hkC0 => ?_
  pull_sp rowPtr [0x200]; pull_sp sp [0x70e8, 0x0c40, 0x70e0, 0x68c0]
  refine enc_col1_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok1.1 hkC0 fun rbC1 hkC1 => ?_
  pull_sp rowPtr [0x400]; pull_sp sp [0x1240, 0x70e8, 0x0e40, 0x70e0, 0x68c0]
  refine enc_col2_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok2.1 hkC1 fun rbC2 hkC2 => ?_
  pull_sp rowPtr [0x600]; pull_sp sp [0x70e8, 0x1040, 0x70e0, 0x68c0]
  refine enc_col3_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok3.1 hkC2
    fun rbOut hspOut hx1Out hx19Out hx21Out hx24Out hx26Out hx27Out hx29Out => ?_
  flat_sp
  pull_sp sp [0x0a40]; refine bupd_uninit_at_tail hok0.1 rfl ?_
  pull_sp sp [0x0c40]; refine bupd_uninit_at_tail hok1.1 rfl ?_
  pull_sp sp [0x0e40]; refine bupd_uninit_at_tail hok2.1 rfl ?_
  pull_sp sp [0x1040]; refine bupd_uninit_at_tail hok3.1 rfl ?_
  pull_sp sp [0x70e0]; refine bupd_uninit_at_tail hhdr8 rfl ?_
  pull_sp_group sp [0x0a30, 0x0a40, 0x0c40, 0x0e40, 0x1040, 0x1240, 0x1248]
  rw [uninit_merge_2176 sp 0x0a30 0x0a40 0x0c40 0x0e40 0x1040 0x1240 0x1248]
  pull_sp_group sp [0x68c0, 0x6ac8]; rw [← h68c0]
  pull_sp_group sp [0x70e0, 0x70e8, 0x72e8]; rw [← h70e0]
  rw [← hr0, ← hr1, ← hr2, ← hr3]
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rbOut _ _ _ _ hspOut hx1Out hx19Out hx21Out hx24Out hx26Out hx27Out hx29Out
      hok0 hok1 hok2 hok3)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa
