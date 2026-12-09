/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Sub-Atoms & Framing Helpers for Decaps Extra-Block `SampleNTT` (`KyberSampleDecaps2a`)

Provides `kyber_slice_bytes%` sub-atom slices (`decExtraPreK6Atom`, `decExtraK6ToK7Atom`,
`decExtraSqueeze1Atom`, `rejWrapDec2Atom_sub`), `getSimdLane_64_1_truncate`, and memory framing
lemmas (`fold_sqz4_168`, `bupd_sqz4_168_to_uninit`, `cnts4_6750_eq`, `slots4_10c0_eq`) shared by
`KyberSampleDecaps2` and `KyberSampleDecapsa` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom shiftPl
  codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  rejWrapDec2Atom rejWrapDec2Atom_eq cnts4 slots4 sqz4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (cnts4_sp_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail enter_seg_block exit_seg_block exit_seg_block_back)

/-! ## 1. Sub-Atoms `1210..1212` & `rejWrapDec2Atom` -/

@[expose] def decExtraPreK6Atom : CodeAtom :=
  subAtom 1210 (kyber_slice_bytes% kyberDecapsNeonAtom 0x632c 0x4c)
theorem decExtraPreK6Atom_len : decExtraPreK6Atom.bytes.length = 0x4c := by decide +kernel
theorem decExtraPreK6Atom_norel : decExtraPreK6Atom.relocs = [] := rfl
theorem decExtraPreK6Atom_align : Nat.max decExtraPreK6Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem decExtraPreK6Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decExtraPreK6Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)) := by
  rw [show decExtraPreK6Atom = subAtom 1210 decExtraPreK6Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x632c) (len := 0x4c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def decExtraK6ToK7Atom : CodeAtom :=
  subAtom 1211 (kyber_slice_bytes% kyberDecapsNeonAtom 0x66b0 0x14c)
theorem decExtraK6ToK7Atom_len : decExtraK6ToK7Atom.bytes.length = 0x14c := by decide +kernel
theorem decExtraK6ToK7Atom_norel : decExtraK6ToK7Atom.relocs = [] := rfl
theorem decExtraK6ToK7Atom_align : Nat.max decExtraK6ToK7Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem decExtraK6ToK7Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decExtraK6ToK7Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x66b0#64)) := by
  rw [show decExtraK6ToK7Atom = subAtom 1211 decExtraK6ToK7Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x66b0) (len := 0x14c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

@[expose] def decExtraSqueeze1Atom : CodeAtom :=
  subAtom 1212 (kyber_slice_bytes% kyberDecapsNeonAtom 0x6b38 0x1a8)
theorem decExtraSqueeze1Atom_len : decExtraSqueeze1Atom.bytes.length = 0x1a8 := by decide +kernel
theorem decExtraSqueeze1Atom_norel : decExtraSqueeze1Atom.relocs = [] := rfl
theorem decExtraSqueeze1Atom_align : Nat.max decExtraSqueeze1Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem decExtraSqueeze1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decExtraSqueeze1Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x6b38#64)) := by
  rw [show decExtraSqueeze1Atom = subAtom 1212 decExtraSqueeze1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x6b38) (len := 0x1a8)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl

set_option maxRecDepth 2000 in
theorem rejWrapDec2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded rejWrapDec2Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x6ce0#64)) := by
  rw [show rejWrapDec2Atom = subAtom 1005 rejWrapDec2Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x6ce0) (len := 0x334)
    kyberDecapsNeonAtom_bytes_len rejWrapDec2Atom_eq (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl

/-! ## 2. `getSimdLane` Bridge & `rejClampDec2` / Buffer Framing -/

@[simp] theorem getSimdLane_64_1_truncate (w : BitVec 128) :
    (Arm64.getSimdLane w 64 1).truncate 64 = lane64 w ⟨1, by decide⟩ := by
  rw [Arm64.getSimdLane, show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane64, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hk, decide_true,
    Bool.true_and, Nat.one_mul]
  have hall : ∀ j : Fin 64, (0xffffffffffffffff#128 : BitVec 128).getLsbD j.val = true := by decide
  rw [hall ⟨k, hk⟩, Bool.and_true]

theorem enter_clamp2_block {onExit : ProcessOutcome → Prop}
    {ctx c4 wu rd rAfter : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb ∗ c4 ∗ wu ∗ rd ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ (c4 ∗ (wu ∗ (rd ∗ rAfter))))) post := by
  refine enter_seg_block startOff hcode hsub ?_
  rw [BitVec.add_zero]
  exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

theorem exit_clamp2_done_block {onExit : ProcessOutcome → Prop}
    {ctx c4' wr rd rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff))
      (ctx ∗ (regsOwn rb' ∗ (c4' ∗ (wr ∗ (rd ∗ rAfter))))) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id +
        BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb' ∗ c4' ∗ wr ∗ rd ∗ (rAfter ∗ ctx)) post := by
  refine AtomSep.Reaches.mono_pre ?_
    (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)
  sep_perm

theorem exit_clamp2_more_block {onExit : ProcessOutcome → Prop}
    {ctx c4' wr rd rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff backOff : Nat)
    (hle : backOff ≤ startOff)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff - backOff))
      (ctx ∗ (regsOwn rb' ∗ (c4' ∗ (wr ∗ (rd ∗ rAfter))))) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id -
        BitVec.ofNat 64 backOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        regsOwn rb' ∗ c4' ∗ wr ∗ rd ∗ (rAfter ∗ ctx)) post := by
  refine AtomSep.Reaches.mono_pre ?_
    (exit_seg_block_back (ctx := ctx) (parent := parent) (seg := seg) startOff backOff hle hcont)
  sep_perm

theorem fold_sqz4_168 (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x6f50#64) .full b0 ∗
      (ptsTo (sp + 0x6ff8#64) .full b1 ∗
        (ptsTo (sp + 0x70a0#64) .full b2 ∗ ptsTo (sp + 0x7148#64) .full b3))) =
      sqz4 (sp + 0x6f50#64) 168 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x6f50#64) + BitVec.ofNat 64 168 = sp + 0x6ff8#64 by bv_omega,
      show (sp + 0x6f50#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x70a0#64 by bv_omega,
      show (sp + 0x6f50#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x7148#64 by bv_omega]

theorem bupd_sqz4_168_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 168) (hb1 : b1.length = 168) (hb2 : b2.length = 168) (hb3 : b3.length = 168)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (ptsToUninit (sp + 0x6f50#64) 672 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x6f50#64) 168 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x6f50#64) + BitVec.ofNat 64 168 = sp + 0x6ff8#64 by bv_omega,
      show (sp + 0x6f50#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x70a0#64 by bv_omega,
      show (sp + 0x6f50#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x7148#64 by bv_omega]
  simp only [AtomSep.sepConj_assoc]
  refine bupd_uninit_at_tail hb0 rfl ?_
  pull_sp sp [0x6ff8]
  refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x70a0]
  refine bupd_uninit_at_tail hb2 rfl ?_
  pull_sp sp [0x7148]
  refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x6f50, 0x6ff8, 0x70a0, 0x7148]
  have hmerge :
      (ptsToUninit (sp + 0x6f50#64) 168 ∗
        (ptsToUninit (sp + 0x6ff8#64) 168 ∗
          (ptsToUninit (sp + 0x70a0#64) 168 ∗ ptsToUninit (sp + 0x7148#64) 168))) =
        ptsToUninit (sp + 0x6f50#64) 672 := by
    symm
    rw [show (672 : Nat) = 168 + (168 + (168 + 168)) from rfl,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x6f50 168,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x6ff8 168,
        AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x70a0 168]
  rw [hmerge]
  exact hcont

theorem cnts4_6750_eq (sp : BitVec 64) (s0 s1 s2 s3 : Nat) :
    cnts4 (sp + 0x6750#64) s0 s1 s2 s3 =
      (ptsTo (sp + 0x6750#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s0)) ∗
       ptsTo (sp + 0x6758#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s1)) ∗
       ptsTo (sp + 0x6760#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s2)) ∗
       ptsTo (sp + 0x6768#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 s3))) :=
  cnts4_sp_eq sp 0x6750 s0 s1 s2 s3

theorem slots4_10c0_eq (sp : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) :
    slots4 (sp + 0x10c0#64) h0 h1 h2 h3 =
      (ptsTo (sp + 0x10c0#64) .full (packHalfwordsLE h0) ∗
       ptsTo (sp + 0x12e0#64) .full (packHalfwordsLE h1) ∗
       ptsTo (sp + 0x1500#64) .full (packHalfwordsLE h2) ∗
       ptsTo (sp + 0x1720#64) .full (packHalfwordsLE h3)) := by
  unfold slots4
  rw [show (sp + 0x10c0#64) + 544#64 = sp + 0x12e0#64 by bv_omega,
      show (sp + 0x10c0#64) + 1088#64 = sp + 0x1500#64 by bv_omega,
      show (sp + 0x10c0#64) + 1632#64 = sp + 0x1720#64 by bv_omega]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a
