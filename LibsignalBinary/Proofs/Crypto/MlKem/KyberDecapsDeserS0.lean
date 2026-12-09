/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# Kyber-1024 Decaps Initial Segment Helpers & `memset`/`memcpy` Call Combinators (`KyberDecapsDeserS0`)

Provides reusable `kyberDecapsNeonAtom` `memset`/`memcpy` call-step combinators, 512-byte stack
zeroing, and straight-line segment lemmas (`+0x0044 .. +0x04b8`) for `KyberDecapsDeserS` in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0

open Arm64 (leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  CalleeSavedPreserved Dfrac MachineRegs Reaches SepPersistent SepProp StackBelow
  ptsTo ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded RelocSite relocSiteAt)
open VerifiedLibraries.MuslRust (
  memsetUninitSpec memsetUninitSpec_frameX30
  memcpyUninitSpec memcpyUninitSpec_frameX30
)
open LibsignalBinary.Generated.Crypto (cst16_off2110Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (cst16_off2110_word128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (slots16 reaches_restore_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memset_uninit_ok kyberCtx_memcpy_uninit_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs with_subAtom step_call26_kyber
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (reaches_demote_ptsTo)

/-! ## 1. Stack Address Bounds & `memset` / `memcpy` Call Combinators -/

theorem sp_off_va {spF : BitVec 64} (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (off len : Nat) (hle : off + len ≤ 34800) (hlen_pos : 0 < len := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hoff_lt : off < 18446744073709551616 := by omega
  have hoff_mod : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, h264, Nat.mod_eq_of_lt hoff_lt]
  have hlt : spF.toNat + off < 2 ^ 64 := by
    rw [h264] at hspF_va ⊢; omega
  have hlt' : spF.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by
    rwa [hoff_mod]
  rw [BitVec.toNat_add_of_lt hlt', hoff_mod]
  omega

theorem call_memset_zero {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (off len : Nat) {rb : MachineRegs} {spF dst : BitVec 64} {Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt kyberDecapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 })
    (hven : pl.veneerAt kyberDecapsNeonAtom.id off = none)
    (hw0 : (word32OfBytesLE kyberDecapsNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = 0#64) (hx2 : rb.x2.toNat = len)
    (hva : dst.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          ptsTo dst .full (List.replicate len 0#8) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        (StackBelow spF 1136 ∗ ptsToUninit dst len ∗ Frame)) post := by
  refine step_call26_kyber (cap := 1136)
    (r := { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 })
    memsetUninitSpec_frameX30 hcode hrel hven rfl
    (kyberCtx_memset_uninit_ok hpl) (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := hw0)
    (hsp := by rw [hsp]; exact hsp_al) (hcap := by dsimp [memsetUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]
      rw [hsp, hx0, hx2, eq_true hva, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb' hcs => ?_)
  dsimp only [memsetUninitSpec]
  rw [hsp, hx0, hx1, hx2, show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dst⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
        ptsTo dst .full (List.replicate len 0#8) ∗ Frame))
    (by sep_perm) ?_
  exact Reaches.pure_left fun _ => hcont rb' hcs

theorem call_memset_demote {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (off len : Nat) {rb : MachineRegs} {spF dst : BitVec 64} {Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt kyberDecapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 })
    (hven : pl.veneerAt kyberDecapsNeonAtom.id off = none)
    (hw0 : (word32OfBytesLE kyberDecapsNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = 0#64) (hx2 : rb.x2.toNat = len)
    (hva : dst.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          ptsToUninit dst len ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        (StackBelow spF 1136 ∗ ptsToUninit dst len ∗ Frame)) post := by
  refine call_memset_zero hpl hcode off len hrel hven hw0 hsp hsp_al hx0 hx1 hx2 hva
    fun rb' hcs => ?_
  exact reaches_demote_ptsTo (addr := dst) (bs := List.replicate len 0#8) (n := len)
    (R := Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗ Frame)
    List.length_replicate (by sep_perm)
    (Reaches.mono_pre (by sep_perm) (hcont rb' hcs))

theorem call_memcpy_keep {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (off len : Nat) {dq : Dfrac} {rb : MachineRegs} {spF dst src : BitVec 64}
    {srcBs : List (BitVec 8)} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt kyberDecapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (hven : pl.veneerAt kyberDecapsNeonAtom.id off = none)
    (hw0 : (word32OfBytesLE kyberDecapsNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = src) (hx2 : rb.x2.toNat = len)
    (hlen : srcBs.length = len)
    (hdst_va : dst.toNat + len ≤ 2 ^ 64) (hsrc_va : src.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        (StackBelow spF 1136 ∗ ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ Frame)) post := by
  refine step_call26_kyber (cap := 1136)
    (r := { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 dq srcBs) hcode hrel hven rfl
    (kyberCtx_memcpy_uninit_ok hpl dq srcBs) (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := hw0)
    (hsp := by rw [hsp]; exact hsp_al) (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      have hφ : srcBs.length = len ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64 :=
        ⟨hlen, hdst_va, hsrc_va⟩
      rw [hsp, hx0, hx1, hx2, eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb' hcs => ?_)
  dsimp only [memcpyUninitSpec]
  rw [hsp, hx0, hx1]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dst⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
        ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame))
    (by sep_perm) ?_
  exact Reaches.pure_left fun _ => hcont rb' hcs

theorem call_memcpy_demote {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (off len : Nat) {rb : MachineRegs} {spF dst src : BitVec 64}
    {srcBs : List (BitVec 8)} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt kyberDecapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (hven : pl.veneerAt kyberDecapsNeonAtom.id off = none)
    (hw0 : (word32OfBytesLE kyberDecapsNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = src) (hx2 : rb.x2.toNat = len)
    (hlen : srcBs.length = len)
    (hdst_va : dst.toNat + len ≤ 2 ^ 64) (hsrc_va : src.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          ptsTo dst .full srcBs ∗ ptsToUninit src len ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        (StackBelow spF 1136 ∗ ptsToUninit dst len ∗ ptsTo src .full srcBs ∗ Frame)) post := by
  refine call_memcpy_keep hpl hcode off len hrel hven hw0 hsp hsp_al hx0 hx1 hx2
    hlen hdst_va hsrc_va fun rb' hcs => ?_
  exact reaches_demote_ptsTo (addr := src)
    (R := Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗ ptsTo dst .full srcBs ∗ Frame)
    hlen (by sep_perm)
    (Reaches.mono_pre (by sep_perm) (hcont rb' hcs))

/-! ## 2. Relocation-Free Sub-Atoms & Segment Lemmas (`+0x0044 .. +0x04b8`) -/

@[expose] def segDecZero38 : CodeAtom := subAtom 5102 (kyber_slice_bytes% kyberDecapsNeonAtom 0x00bc 0x0080)
@[expose] def segDecDeser0 : CodeAtom := subAtom 5100 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0044 0x0050)
@[expose] def segDecPre0   : CodeAtom := subAtom 5101 (kyber_slice_bytes% kyberDecapsNeonAtom 0x00a8 0x0014)
@[expose] def segDecPost0  : CodeAtom := subAtom 5103 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0184 0x0020)
@[expose] def segDecPre1   : CodeAtom := subAtom 5104 (kyber_slice_bytes% kyberDecapsNeonAtom 0x01a8 0x0010)
@[expose] def segDecPost1  : CodeAtom := subAtom 5105 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0280 0x0020)
@[expose] def segDecPre2   : CodeAtom := subAtom 5106 (kyber_slice_bytes% kyberDecapsNeonAtom 0x02a4 0x0014)
@[expose] def segDecPost2  : CodeAtom := subAtom 5107 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0380 0x0020)
@[expose] def segDecPre3   : CodeAtom := subAtom 5108 (kyber_slice_bytes% kyberDecapsNeonAtom 0x03a4 0x0018)
@[expose] def segDecPost3  : CodeAtom := subAtom 5109 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0484 0x0020)
@[expose] def segDecFin    : CodeAtom := subAtom 5110 (kyber_slice_bytes% kyberDecapsNeonAtom 0x04a8 0x0010)

private theorem segDecDeser0_len : segDecDeser0.bytes.length = 0x0050 := rfl
private theorem segDecDeser0_norel : segDecDeser0.relocs = [] := rfl
private theorem segDecDeser0_al : Nat.max segDecDeser0.align 4 % 4 = 0 := rfl
private theorem segDecPre0_len : segDecPre0.bytes.length = 0x0014 := rfl
private theorem segDecPre0_norel : segDecPre0.relocs = [] := rfl
private theorem segDecPre0_al : Nat.max segDecPre0.align 4 % 4 = 0 := rfl
private theorem segDecZero38_len : segDecZero38.bytes.length = 0x0080 := rfl
private theorem segDecZero38_norel : segDecZero38.relocs = [] := rfl
private theorem segDecZero38_al : Nat.max segDecZero38.align 4 % 4 = 0 := rfl
private theorem segDecPost0_len : segDecPost0.bytes.length = 0x0020 := rfl
private theorem segDecPost0_norel : segDecPost0.relocs = [] := rfl
private theorem segDecPost0_al : Nat.max segDecPost0.align 4 % 4 = 0 := rfl
private theorem segDecPre1_len : segDecPre1.bytes.length = 0x0010 := rfl
private theorem segDecPre1_norel : segDecPre1.relocs = [] := rfl
private theorem segDecPre1_al : Nat.max segDecPre1.align 4 % 4 = 0 := rfl
private theorem segDecPost1_len : segDecPost1.bytes.length = 0x0020 := rfl
private theorem segDecPost1_norel : segDecPost1.relocs = [] := rfl
private theorem segDecPost1_al : Nat.max segDecPost1.align 4 % 4 = 0 := rfl
private theorem segDecPre2_len : segDecPre2.bytes.length = 0x0014 := rfl
private theorem segDecPre2_norel : segDecPre2.relocs = [] := rfl
private theorem segDecPre2_al : Nat.max segDecPre2.align 4 % 4 = 0 := rfl
private theorem segDecPost2_len : segDecPost2.bytes.length = 0x0020 := rfl
private theorem segDecPost2_norel : segDecPost2.relocs = [] := rfl
private theorem segDecPost2_al : Nat.max segDecPost2.align 4 % 4 = 0 := rfl
private theorem segDecPre3_len : segDecPre3.bytes.length = 0x0018 := rfl
private theorem segDecPre3_norel : segDecPre3.relocs = [] := rfl
private theorem segDecPre3_al : Nat.max segDecPre3.align 4 % 4 = 0 := rfl
private theorem segDecPost3_len : segDecPost3.bytes.length = 0x0020 := rfl
private theorem segDecPost3_norel : segDecPost3.relocs = [] := rfl
private theorem segDecPost3_al : Nat.max segDecPost3.align 4 % 4 = 0 := rfl
private theorem segDecFin_len : segDecFin.bytes.length = 0x0010 := rfl
private theorem segDecFin_norel : segDecFin.relocs = [] := rfl
private theorem segDecFin_al : Nat.max segDecFin.align 4 % 4 = 0 := rfl

private theorem step_zero38_sub {onExit : ProcessOutcome → Prop}
    {plSub : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hv1 : rb.simd.v1 = 0#128)
    (hcont : Reaches onExit (plSub.atomAddr segDecZero38.id + 0x0080#64)
      (CodeAtomLoaded segDecZero38 plSub ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post) :
    Reaches onExit (plSub.atomAddr segDecZero38.id + 0#64)
      (CodeAtomLoaded segDecZero38 plSub ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post := by
  subst hsp
  have hsplit : ptsToUninit (rb.sp + 0x38e0#64) 512 = uninitSlots rb.sp 0x38e0 16 32 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x38e0 16 32 (by decide)
  sep_rw [hsplit]
  dsimp only [uninitSlots]
  simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn _ => rw [show rb = { rb with simd := { rb.simd with v1 := 0#128 } } by
    cases rb; rename_i simd; cases simd; dsimp only at hv1 ⊢; subst hv1; rfl]
  sym_kyber_seg segDecZero38 segDecZero38_len segDecZero38_norel segDecZero38_al to 0x0080
  have hrb_restore : { rb with simd := { rb.simd with v1 := 0#128 } } = rb := by
    cases rb; rename_i simd; cases simd; dsimp only at hv1 ⊢; subst hv1; rfl
  rw [hrb_restore]
  refine Reaches.mono_pre
    (P' := slots16 rb.sp 0x38e0 (List.replicate 32 0#128) ∗
      (CodeAtomLoaded segDecZero38 plSub ∗ regsOwn rb ∗ R))
    (by dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_perm) ?_
  refine reaches_restore_slots16 0x38e0 (List.replicate 32 0#128) (by decide) ?_
  exact Reaches.mono_pre (by sep_perm) hcont

theorem step_zero38_at {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (start endOff : Nat)
    (hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero38 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)))
    (hend : BitVec.ofNat 64 start + 0x0080#64 = BitVec.ofNat 64 endOff)
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hv1 : rb.simd.v1 = 0#128)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 endOff)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)
      (ctx ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ R)) post := by
  refine with_subAtom hcode hsub ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecZero38
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) ∗
      regsOwn rb ∗ ptsToUninit (spF + 0x38e0#64) 512 ∗ (ctx ∗ R))
    (by sep_frame) ?_
  refine step_zero38_sub hsp hsp_al hv1 ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
      segDecZero38.id + 0x0080#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 endOff by
    dsimp [shiftPl]; rw [BitVec.add_assoc, hend]]
  exact Reaches.mono_pre (by sep_frame) hcont

theorem step_load_cst2110 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp → rb'.x29 = rb.x29 →
      rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
      rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v0 = dup4x32 0xfffc0000#32 →
      rb'.simd.v1 = 0#128 →
      rb'.simd.v3 = 0x0b0a0a09080707060504040302010100#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x00a8#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          RODataAtomLoaded cst16_off2110Atom pl ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0098#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        RODataAtomLoaded cst16_off2110Atom pl ∗ R) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  cases simd
  iterate 4 mlkem_step_big
  simp only [cst16_off2110_word128]
  apply bind_regs; intro rb' hrb'
  exact hcont rb'
    (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)

theorem step_deser0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF sretPtr skPtr ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = skPtr) (hx2 : rb.x2 = ctPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x7970#64 → rb1.x1 = 0#64 → rb1.x2 = 0x600#64 →
      rb1.x19 = skPtr + 0x180#64 ∧ rb1.x20 = spF + 0x7058#64 ∧ rb1.x21 = skPtr ∧
      rb1.x22 = skPtr + 0x180#64 ∧ rb1.x23 = ctPtr ∧ rb1.x26 = spF + 0x6f50#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0094#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsToUninit spF 8 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x108#64) .full (leBytes64 (spF + 0x7878#64)) ∗
          ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
          ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0044#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
        ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x850#64) 8 ∗
        ptsToUninit (spF + 0x870#64) 8 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecDeser0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0044#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0044) (len := 0x0050)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp hx0 hx1 hx2
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecDeser0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0044#64)) ∗
      regsOwn rb ∗ ptsToUninit rb.sp 8 ∗ ptsToUninit (rb.sp + 0x80#64) 8 ∗
      ptsToUninit (rb.sp + 0x108#64) 8 ∗ ptsToUninit (rb.sp + 0x850#64) 8 ∗
      ptsToUninit (rb.sp + 0x870#64) 8 ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecDeser0 segDecDeser0_len segDecDeser0_norel segDecDeser0_al to 0x0050
  apply bind_regs; intro rb1 hrb1
  demote_ptsTo rb.sp 8 (by simp)
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0044#64)).atomAddr
      segDecDeser0.id + 0x0050#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x0094#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))

theorem step_pre0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF skPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx21 : rb.x21 = skPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x8 = 0#64 → rb1.x9 = spF + 0x38e0#64 → rb1.x10 = skPtr →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = rb.x22 ∧
      rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 → rb1.simd = rb.simd →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x00bc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x00a8#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x890#64) 8 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPre0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x00a8#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x00a8) (len := 0x0014)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp hx21
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPre0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x00a8#64)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x890#64) 8 ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPre0 segDecPre0_len segDecPre0_norel segDecPre0_al to 0x0014
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x00a8#64)).atomAddr
      segDecPre0.id + 0x0014#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x00bc#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by subst hrb1; rfl))

theorem step_post0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {q3v : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hv3 : rb.simd.v3 = q3v)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x7770#64 → rb1.x1 = spF + 0x38e0#64 → rb1.x2 = 0x200#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = spF + 0x38e0#64 ∧
      rb1.x22 = rb.x22 ∧ rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x01a4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 q3v) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0184#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x8a0#64) 16 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPost0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0184#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0184) (len := 0x0020)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp hv3
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPost0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0184#64)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x8a0#64) 16 ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPost0 segDecPost0_len segDecPost0_norel segDecPost0_al to 0x0020
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0184#64)).atomAddr
      segDecPost0.id + 0x0020#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x01a4#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))

theorem step_pre1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {q3v : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 → rb1.x8 = 0#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = rb.x22 ∧ rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = dup4x32 0xfffc0000#32 → rb1.simd.v1 = 0#128 → rb1.simd.v3 = q3v →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x01b8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 q3v) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x01a8#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ ptsTo (spF + 0x8a0#64) .full (leBytes128 q3v) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPre1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x01a8#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x01a8) (len := 0x0010)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPre1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x01a8#64)) ∗
      regsOwn rb ∗ ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 q3v) ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPre1 segDecPre1_len segDecPre1_norel segDecPre1_al to 0x0010
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x01a8#64)).atomAddr
      segDecPre1.id + 0x0010#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x01b8#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))

theorem step_post1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x7970#64 → rb1.x1 = spF + 0x38e0#64 → rb1.x2 = 0x200#64 →
      rb1.x19 = spF + 0x38e0#64 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = rb.x22 ∧
      rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x02a0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0280#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPost1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0280#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0280) (len := 0x0020)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPost1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0280#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPost1 segDecPost1_len segDecPost1_norel segDecPost1_al to 0x0020
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0280#64)).atomAddr
      segDecPost1.id + 0x0020#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x02a0#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

theorem step_pre2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF skPtr : BitVec 64} {q3v : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx22 : rb.x22 = skPtr + 0x180#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 → rb1.x8 = 0#64 → rb1.x9 = skPtr + 0x300#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = skPtr + 0x180#64 ∧
      rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = dup4x32 0xfffc0000#32 → rb1.simd.v1 = 0#128 → rb1.simd.v3 = q3v →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x02b8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 q3v) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x02a4#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ ptsTo (spF + 0x8a0#64) .full (leBytes128 q3v) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPre2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x02a4#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x02a4) (len := 0x0014)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPre2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x02a4#64)) ∗
      regsOwn rb ∗ ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 q3v) ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPre2 segDecPre2_len segDecPre2_norel segDecPre2_al to 0x0014
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x02a4#64)).atomAddr
      segDecPre2.id + 0x0014#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x02b8#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rw [hx22, BitVec.add_assoc]; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, hx22, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))

theorem step_post2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x7b70#64 → rb1.x1 = spF + 0x38e0#64 → rb1.x2 = 0x200#64 →
      rb1.x19 = spF + 0x38e0#64 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = rb.x22 ∧
      rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x03a0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0380#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPost2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0380#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0380) (len := 0x0020)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPost2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0380#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPost2 segDecPost2_len segDecPost2_norel segDecPost2_al to 0x0020
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0380#64)).atomAddr
      segDecPost2.id + 0x0020#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x03a0#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

theorem step_pre3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF skPtr : BitVec 64} {q3v : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx22 : rb.x22 = skPtr + 0x180#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 → rb1.x8 = 0#64 → rb1.x9 = skPtr + 0x480#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = dup4x32 0xfffc0000#32 → rb1.simd.v1 = 0#128 → rb1.simd.v3 = q3v →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x03bc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x880#64) .full (leBytes64 (skPtr + 0x180#64)) ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 q3v) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x03a4#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x880#64) 8 ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 q3v) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPre3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x03a4#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x03a4) (len := 0x0018)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPre3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x03a4#64)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x880#64) 8 ∗
      ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 q3v) ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPre3 segDecPre3_len segDecPre3_norel segDecPre3_al to 0x0018
  apply bind_regs; intro rb1 hrb1
  rw [hx22, show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x03a4#64)).atomAddr
      segDecPre3.id + 0x0018#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x03bc#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rw [hx22, BitVec.add_assoc]; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))

theorem step_post3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x7d70#64 → rb1.x1 = spF + 0x38e0#64 → rb1.x2 = 0x200#64 →
      rb1.x19 = spF + 0x38e0#64 ∧ rb1.x20 = rb.x20 ∧ rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x04a4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0484#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPost3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0484#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0484) (len := 0x0020)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPost3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0484#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPost3 segDecPost3_len segDecPost3_norel segDecPost3_al to 0x0020
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0484#64)).atomAddr
      segDecPost3.id + 0x0020#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x04a4#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))

theorem step_fin {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x38e0#64 → rb1.x1 = 0#64 → rb1.x2 = 0x800#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x23 = rb.x23 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x04b8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x04a8#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecFin (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x04a8#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x04a8) (len := 0x0010)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecFin (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x04a8#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecFin segDecFin_len segDecFin_norel segDecFin_al to 0x0010
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x04a8#64)).atomAddr
      segDecFin.id + 0x0010#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x04b8#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0
