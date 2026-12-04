/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral

/-!
# `<usize / u64 as core::fmt::Display>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsize`)

Verifies `rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom` (`26ddec .. 26de48`),
which implements both:
- `@[fn_spec "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"]` (`<usize as Display>::fmt`)
- `@[fn_spec "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt"]` (`<u64 as Display>::fmt`)

Loads `*valPtr`, formats its decimal representation into `[sp + 0x0c, sp + 0x20)` via `_fmt_inner`,
and delegates to `Formatter::pad_integral` on the unpadded non-negative fast path.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process Carbon Carbon.ObjLink

/-- AAPCS64 contract for `<usize / u64 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`). -/
def displayU64Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 80 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

theorem displayU64Spec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ) :
    (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem displayU64Spec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ) :
    (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem disp_off_56 (s : BitVec 64) : s + 48#64 + 8#64 = s + 56#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem sub_twenty_sub_len {L : Nat} (hL : L ≤ 20) :
    20#64 - BitVec.ofNat 64 (20 - L) = BitVec.ofNat 64 L := by
  have hsum : BitVec.ofNat 64 (20 - L) + BitVec.ofNat 64 L = 20#64 := by
    rw [← BitVec.ofNat_add, show (20 - L) + L = 20 by omega]
  rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem reclaim_scratch32 (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = 20) :
    (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) off ∗
      ptsTo (s + BitVec.ofNat 64 (12 + off)) .full bs) ⊢ |==> ptsToUninit s 32 := by
  rw [← sepConj_assoc, ← ptsToUninit_add (by omega : 12 + off ≤ 2 ^ 64)]
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : (12 + off) + bs.length ≤ 2 ^ 64),
      show (12 + off) + bs.length = 32 by omega]
  exact Entails.refl _

private theorem bupd_reclaim_after_regs {C Regs Tail Rest : SepProp} (s : BitVec 64) {off : Nat}
    (bs : List (BitVec 8)) (hsum : off + bs.length = 20)
    (hperm : Tail ⊢ (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) off ∗
      ptsTo (s + BitVec.ofNat 64 (12 + off)) .full bs) ∗ Rest) :
    (C ∗ Regs ∗ Tail) ⊢ |==> (C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest) := by
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs
    (Entails.trans hperm (Entails.trans
      (sepConj_mono_left Rest (reclaim_scratch32 s bs hsum)) (bupd_frame_r _ _))))) ?_
  exact Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _)

set_option maxHeartbeats 400000 in
/-- Atom-level verification of `<usize / u64 as core::fmt::Display>::fmt`. -/
theorem display_u64_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx
      (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let cap := 80 + Nat.max 160 vt.stackNeed
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [displayU64Spec, ptsToU64]
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _) _
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo valPtr vdq (leBytes64 v) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr s false))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hval_align, hfmt_align, hfmt_bnd, hf21, hf23⟩
  have hcap80 : 80 ≤ cap := Nat.le_add_right 80 _
  sym_stack_alloc 80
  -- +0x00 .. +0x28 (`26ddec .. 26de14`): prologue + `ldr x0, [x0]` + setup `_fmt_inner`
  sym_steps 11
  rw [hx1, ptsToUninit_add (addr := rb.sp - 80#64) (m := 12) (n := 20) (by decide)]
  have hsp_sub_toNat : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 := BitVec.toNat_sub_of_le hsp_bound
  have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  have hbuf_toNat : ((rb.sp - 80#64) + 12#64).toNat = rb.sp.toNat - 80 + 12 := by
    rw [BitVec.toNat_add, hsp_sub_toNat, Nat.mod_eq_of_lt (by change (rb.sp.toNat - 80) + 12 < 2 ^ 64; omega)]
    rfl
  have hbuf_bnd : ((rb.sp - 80#64) + 12#64).toNat + 20 ≤ 2 ^ 64 := by omega
  have hcap16 : 16 ≤ cap - 80 := by
    have h160 : 160 ≤ Nat.max 160 vt.stackNeed := Nat.le_max_left 160 vt.stackNeed
    omega
  have hinner_ok := fmt_inner_atom_ok onExit pl ctx v ((rb.sp - 80#64) + 12#64) hcode_inner hlut
  -- +0x2c (`26de18`): `bl __fmt_inner`
  sym_call hinner_ok
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = BitVec.ofNat 64 (20 - (formatDecimalNat v.toNat).length)) (by sep_frame)
  intro hx0_inner
  rw [hx0_inner]
  -- +0x30 .. +0x44 (`26de1c .. 26de30`): setup `Formatter::pad_integral`
  sym_steps 6
  have hlen20 : (formatDecimalNat v.toNat).length ≤ 20 := (Pure.formatDecimalNat_u64_length v.isLt).2
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 20#64) = 20#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
      sub_twenty_sub_len hlen20]
  have hdig_bnd :
      ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length))).toNat +
        (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
    have hoff_lt : 12 + (20 - (formatDecimalNat v.toNat).length) < 2 ^ 64 := by omega
    have hadd :
        ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length))).toNat =
          (rb.sp - 80#64).toNat + (12 + (20 - (formatDecimalNat v.toNat).length)) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
          Nat.mod_eq_of_lt (by omega)]
    omega
  have hcap_pad : Nat.max 160 vt.stackNeed ≤ cap - 80 := by omega
  have hw1_tr : (1#64 : BitVec 64).truncate 32 = 1#32 := rfl
  have hfmt_bnd' := hfmt_bnd
  simp at hfmt_bnd' hdig_bnd
  have hpad_ok := pad_integral_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length)))
    .full (formatDecimalNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp
  -- +0x48 (`26de34`): `bl Formatter::pad_integral`
  sym_call hpad_ok
  simp only [disp_off_56]
  -- Reclaim `[sp + 0 .. sp + 32)` back into `ptsToUninit (rb.sp - 80#64) 32`
  apply Reaches.bupd_left (bupd_reclaim_after_regs (Rest :=
    StackBelow (rb.sp - 80#64) (cap - 80) ∗
    ptsTo (rb.sp - 80#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x21) ∗
    ptsToUninit (rb.sp - 80#64 + 56#64) 8 ∗
    ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsTo valPtr vdq (leBytes64 v) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    (∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb_ret.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed))
    (rb.sp - 80#64) (off := 20 - (formatDecimalNat v.toNat).length)
    (formatDecimalNat v.toNat) (by omega) (by sep_perm))
  -- +0x4c .. +0x5c (`26de38 .. 26de48`): restore `x20, x19, x21, x29, x30`, `add sp, sp, #0x50`, `ret`
  sym_steps 4
  sym_stack_free
  sym_ret

/-- Symbol-level `AbiCallOk` for `<usize as core::fmt::Display>::fmt`. -/
@[fn_spec "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"]
theorem display_usize_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt")
      ctx
      (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact display_u64_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp hven_inner hven_pad hven_wp

/-- Symbol-level `AbiCallOk` for `<u64 as core::fmt::Display>::fmt`. -/
@[fn_spec "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt"]
theorem display_u64_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt")
      ctx
      (displayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact display_u64_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp hven_inner hven_pad hven_wp

end VerifiedLibraries.RustStd
