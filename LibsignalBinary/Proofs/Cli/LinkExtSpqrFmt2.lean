/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1
import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload

/-!
# `BoundedFmtVtable`, `Formatter` Leaves, & `<u64 as Display>::fmt` (`Cli.LinkExtSpqrFmt2`)

Defines `BoundedFmtVtable` and `StringDoubleOwn` and verifies bounded
`Formatter::{write_str, pad_integral}` and `<u64 as Display>::fmt` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow
  bupd_frame_l bupd_frame_r pers_dup
  ptsTo ptsToU64 ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn roDataAtomLoaded_bounds
  sepConj_assoc sepConj_elim_right
  sepConj_mono sepConj_mono_right sepExists_mono
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (
  defaultFmtFlags fmtInnerU64Spec fmtInnerU64Spec_frameX16 fmtInnerU64Spec_frameX30
  fmt_inner_atom_ok formatterBytes lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom
  rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom
  rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom
  rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom
  writePrefixSpec writePrefixSpec_frameX16 writePrefixSpec_frameX30 write_prefix_atom_ok
)
open VerifiedLibraries.RustStd.Pure (formatDecimalNat_u64_length)
open LibsignalBinary.Generated.Runtime (
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk4 PanicHookChunk5 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (intro_pure_in_tail_pre step_atom_jump_br)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (
  align8_add readSlice_zero_leBytes64_pair_append rodata_slot_both word64_pair_0 word64_pair_8
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 (
  allocCliStringVtableAtom allocCliStringWriteStrAtom
)

attribute [local simp]
  writePrefixSpec_frameX16 writePrefixSpec_frameX30
  fmtInnerU64Spec_frameX16 fmtInnerU64Spec_frameX30

/-! ## 1. `BoundedFmtVtable` & `StringDoubleOwn` -/

/-- Remaining-byte-budget `fmt::Write::write_str` contract (`bs.length ≤ rem`, infallible `0#32`). -/
@[expose] def bfmtWriteStrSpec (stackNeed : Nat) (recv : BitVec 64 → Nat → SepProp)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr dq bs ∗ recv dataPtr rem
  post := fun _ rb' =>
    ptsTo strPtr dq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ recv dataPtr (rem - bs.length)
@[simp] theorem bfmtWriteStrSpec_frameX16 (sn : Nat) (recv : BitVec 64 → Nat → SepProp)
    (dp sp : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) :
    (bfmtWriteStrSpec sn recv dp sp dq bs rem).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem bfmtWriteStrSpec_frameX30 (sn : Nat) (recv : BitVec 64 → Nat → SepProp)
    (dp sp : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) :
    (bfmtWriteStrSpec sn recv dp sp dq bs rem).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Bounded-capacity `core::fmt::Write` vtable bundle tracking remaining byte allowance `rem : Nat`. -/
structure BoundedFmtVtable (onExit : ProcessOutcome → Prop) (ctx : SepProp) where
  vtablePtr     : BitVec 64
  writeStrFn    : BitVec 64
  stackNeed     : Nat
  recv          : BitVec 64 → Nat → SepProp
  hvtable_bound : vtablePtr.toNat + 0x20 ≤ 2 ^ 64
  hvtable_align : vtablePtr.toNat % 8 = 0
  hvtable_slot  : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn)
  recv_mono     : ∀ (dataPtr : BitVec 64) {r1 r2 : Nat}, r1 ≤ r2 → recv dataPtr r2 ⊢ recv dataPtr r1
  hwrite_str    : ∀ (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rem : Nat),
    bs.length ≤ rem →
    AbiCallOk onExit writeStrFn ctx (bfmtWriteStrSpec stackNeed recv dataPtr strPtr dq bs rem)

theorem BoundedFmtVtable.slot_align {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) : (vt.vtablePtr + 0x18#64).toNat % 8 = 0 :=
  align8_add vt.vtablePtr 24 vt.hvtable_align rfl (by have := vt.hvtable_bound; omega)

/-- Pre-allocated `String` receiver invariant (`4 ≤ cap`, `curBs.length + rem ≤ 2 * cap`) supporting
arbitrary sequences of writes summing to `≤ rem` with at most one `realloc` (`2 * cap`). -/
@[expose] def StringDoubleOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (paFloor saFloor : Nat)
    (dataPtr : BitVec 64) (rem : Nat) : SepProp :=
  ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (curBs : List (BitVec 8)) (pa sa : Nat),
    ⌜dataPtr = selfPtr ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧
      4 ≤ cap ∧ cap ≤ MAX_MALLOC_REQ ∧ curBs.length ≤ cap ∧ curBs.length + rem ≤ 2 * cap ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
      (if curBs.length + rem ≤ cap then paFloor ≤ pa ∧ saFloor ≤ sa
       else 2 * cap ≤ MAX_MALLOC_REQ ∧
         paFloor + reallocPhysCost (2 * cap) ≤ pa ∧
         saFloor + reallocSlotsCost (2 * cap) ≤ sa)⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
    ptsTo bufPtr .full curBs ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (cap - curBs.length) ∗
    m.Block bufPtr cap ∗ m.Heap pa sa

theorem stringDoubleOwn_mono {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (paFloor saFloor : Nat)
    (dataPtr : BitVec 64) {r1 r2 : Nat} (hle : r1 ≤ r2) :
    StringDoubleOwn m selfPtr paFloor saFloor dataPtr r2 ⊢
      StringDoubleOwn m selfPtr paFloor saFloor dataPtr r1 := by
  unfold StringDoubleOwn
  refine sepExists_mono fun cap => sepExists_mono fun bufPtr => sepExists_mono fun curBs =>
    sepExists_mono fun pa => sepExists_mono fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨hd, hal, hbnd, hc4, hcmax, hcur, hr2, hbnz, hbb, hbud⟩ => ?_
  refine pure_sepConj_intro_left ⟨hd, hal, hbnd, hc4, hcmax, hcur, by omega, hbnz, hbb, ?_⟩ Entails.rfl
  by_cases h1 : curBs.length + r1 ≤ cap <;> by_cases h2 : curBs.length + r2 ≤ cap <;>
    simp only [h1, h2, ↓reduceIte] at hbud ⊢ <;> first | exact hbud | exact ⟨by omega, by omega⟩ | omega

/-- Extract alignment, non-wrap bound, and `+24` `write_str` slot of `allocCliStringVtableAtom`. -/
theorem allocCliStringVtable_props {pl : LinkPlacement} :
    RODataAtomLoaded allocCliStringVtableAtom pl ⊢
      ⌜(pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64) .discarded
        (leBytes64 (pl.atomAddr allocCliStringWriteStrAtom.id)) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono ?_ ?_)
  · refine Entails.trans (roDataAtomLoaded_bounds allocCliStringVtableAtom pl)
      (Carbon.pure_elim fun ⟨hal, hb⟩ => pure_intro ⟨hal, by change _ + 48 ≤ 2 ^ 48 at hb; omega⟩)
  · refine Entails.trans (rodata_slot_both (atom := allocCliStringVtableAtom) (off := 24)
      (tgt := .atom allocCliStringWriteStrAtom.id 0)) ?_
    dsimp only [ptsToU64, Carbon.ObjLink.LinkPlacement.targetBase]; rw [BitVec.add_zero]
    exact sepConj_elim_right _ _

/-! ## 2. Bounded `Formatter::{write_str, pad_integral}` & `<u64 as Display>::fmt` -/

/-- Bounded `Formatter::write_str` (`bs.length ≤ rem`). -/
@[expose] def bfmtFormatterWriteStrSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (rem : Nat) : AbiSpec where
  stackNeed := vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗ vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - bs.length)
@[simp] theorem bfmtFormatterWriteStrSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32)
    (w p : BitVec 16) (sp : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) :
    (bfmtFormatterWriteStrSpec vt fp dp fdq fl w p sp sdq bs rem).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem bfmtFormatterWriteStrSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32)
    (w p : BitVec 16) (sp : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) :
    (bfmtFormatterWriteStrSpec vt fp dp fdq fl w p sp sdq bs rem).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem bfmt_formatter_write_str_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) (hbs : bs.length ≤ rem)
    (hplEx : PanicHookExtraPlacement pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str") ctx
      (bfmtFormatterWriteStrSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have _hvt_al := vt.slot_align
  rw [hplEx.sym_fmt_write_str]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [bfmtFormatterWriteStrSpec, formatterBytes]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp vt.stackNeed ∗
      ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
        (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)))) ∗
      ptsTo strPtr sdq bs ∗ vt.recv dataPtr rem)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1, hx2, hfmt_al, hfmt_bnd, hstr_bnd⟩; subst hx0
  apply Reaches.with_ctx_ptsTo_discarded vt.hvtable_slot
  sym_step; simp only [readSlice_zero_leBytes64_pair_append, word64_pair_0, word64_pair_8]
  sym_step
  refine step_atom_jump_br
    (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom) (pl := pl) (off := 0x08)
    (rn := .gpr 3#5) (entry := vt.writeStrFn)
    (R := ptsTo rb.x0 fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
        (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)))) ∗
      ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn))
    (rb0 := rb) (cap := vt.stackNeed)
    ?_ ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ ?_ (Nat.le_refl _) (vt.hwrite_str dataPtr strPtr sdq bs rem hbs) ?_ ?_ ?_
  · dsimp only [bfmtWriteStrSpec]; exact intro_pure_in_tail_pre ⟨rfl, hx1, hx2, hstr_bnd⟩ (by sep_perm)
  · intro _ _; dsimp only [bfmtWriteStrSpec]; sep_cancel
  all_goals first | rfl | exact hsp | exact {}

/-- Bounded unpadded `Formatter::pad_integral` (`digits.length ≤ rem`). -/
@[expose] def bfmtPadIntegralSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16) (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits : List (BitVec 8)) (rem : Nat) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - digits.length)
@[simp] theorem bfmtPadIntegralSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32)
    (p : BitVec 16) (digP : BitVec 64) (ddq : Dfrac) (digs : List (BitVec 8)) (rem : Nat) :
    (bfmtPadIntegralSpec vt fp dp fdq fl p digP ddq digs rem).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem bfmtPadIntegralSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32)
    (p : BitVec 16) (digP : BitVec 64) (ddq : Dfrac) (digs : List (BitVec 8)) (rem : Nat) :
    (bfmtPadIntegralSpec vt fp dp fdq fl p digP ddq digs rem).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem flags_bit21_zero_and {flags : BitVec 32} (h21 : flags &&& 0x200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = 0#32 := by
  have htr : (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = flags &&& 0x200000#32 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr, h21]

private theorem flags_bit23_getLsbD_false {flags : BitVec 32} (h23 : flags &&& 0x800000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags).getLsbD 23 = false := by
  rw [BitVec.zeroExtend_eq_setWidth]
  simpa [BitVec.getLsbD_and] using congrArg (fun x => x.getLsbD 23) h23

private theorem pad_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by rw [BitVec.add_assoc]; rfl
private theorem pad_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem pad_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem pad_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

set_option maxRecDepth 4000 in
theorem bfmt_pad_integral_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (rem : Nat)
    (hdig_rem : digits.length ≤ rem)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (bfmtPadIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits rem) := by
  have hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven_wp := hplPh.no_veneers rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88
  have _hvt_al := vt.slot_align
  let cap := Nat.max 160 vt.stackNeed
  rw [hplPh.sym_pad_integral]; apply AbiCallOk.of_exact_stack; intro rb hsp
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _) _
  dsimp only [bfmtPadIntegralSpec, formatterBytes]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
        (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
      ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hw1, hx3, hx4, hx5, hfmt_al, hfmt_bnd, hdig_bnd, hf21, hf23⟩
  have _hf10_al : (fmtPtr + 16#64).toNat % 4 = 0 := by have := align8_add fmtPtr 16 hfmt_al rfl (by omega); omega
  have _hf14_al : (fmtPtr + 20#64).toNat % 2 = 0 := by
    have hadd : (fmtPtr + 20#64).toNat = fmtPtr.toNat + 20 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change fmtPtr.toNat + 20 < 2 ^ 64; omega)]; rfl
    omega
  have hcap112 : 112 ≤ cap := Nat.le_trans (by decide : 112 ≤ 160) (Nat.le_max_left 160 vt.stackNeed)
  sym_stack_alloc 112; sym_steps 23; sym_branch htbnz23
  · exfalso; rw [flags_bit23_getLsbD_false hf23] at htbnz23; cases htbnz23
  · sym_steps 3; sym_branch hblo_w
    · exfalso; have hlt := BitVec.lt_def.mp (of_decide_eq_true hblo_w); simp at hlt
    · sym_steps 6
      simp only [readSlice_zero_leBytes64_pair_append, word64_pair_0, word64_pair_8]
      have hwp_ok := write_prefix_atom_ok onExit pl ctx hcode_wp
      have hcap160 : 160 ≤ cap := Nat.le_max_left 160 vt.stackNeed
      have _hcap48 : 48 ≤ cap - 112 := by omega
      have _hw2_wp :
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (if (BitVec.truncate 32 rb.x1 != BitVec.truncate 32 0#64) = true then
                    BitVec.zeroExtend 64
                      (BitVec.truncate 32
                        (if (BitVec.truncate 32 (BitVec.zeroExtend 64 flags &&& 2097152#64) !=
                            BitVec.truncate 32 0#64) = true then
                          BitVec.zeroExtend 64 (BitVec.truncate 32 43#64)
                        else ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))
                  else BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)))) =
            0xffffffff#32 := by rw [hw1, flags_bit21_zero_and hf21]; decide
      sym_call hwp_ok
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_wp; rw [hx0_wp]
      sym_branch htbnz_wp
      simp only [pad_off_48, pad_off_64, pad_off_80, pad_off_96]
      rcases hcs with ⟨hx19_c, _, hx21_c, _, _, _, hx25_c, _, _, hx28_c, _, hsp_c,
        hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      dsimp only at hx19_c hx21_c hx25_c hx28_c hsp_c hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
      have hrb_eq : rb_ret = { rb_ret with
          x19 := rb.x5, x21 := vt.vtablePtr,
          x25 := dataPtr, x28 := rb.x4, sp := rb.sp - 112#64 } := by
        cases rb_ret; dsimp only at hx19_c hx21_c hx25_c hx28_c hsp_c
        subst hx19_c hx21_c hx25_c hx28_c hsp_c; rfl
      rw [hrb_eq]
      apply Reaches.with_ctx_ptsTo_discarded vt.hvtable_slot
      sym_steps 11
      norm_regs; sym_stack_free
      rw [show ∀ A B C : SepProp, StackBelow rb.sp cap ∗ A ∗ B ∗ C = A ∗ B ∗ (StackBelow rb.sp cap ∗ C)
        from fun _ _ _ => by sep_perm]
      refine step_atom_jump_br
        (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom)
        (pl := pl) (off := 0xbc) (rn := .gpr 3#5) (entry := vt.writeStrFn)
        (R := ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
            (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ ⌜True⌝)
        (rb0 := rb) (cap := cap)
        ?_ ?_ hcode_pad (by decide) (by decide) (by decide) (by decide) (by decide)
        ?_ ?_ (Nat.le_max_right 160 vt.stackNeed)
        (vt.hwrite_str dataPtr digitsPtr ddq digits rem hdig_rem) ?_ ?_ ?_
      · dsimp only [bfmtWriteStrSpec]
        exact intro_pure_in_tail_pre ⟨rfl, hx4, hx5, hdig_bnd⟩ (by sep_perm)
      · intro rb' _; dsimp only [bfmtWriteStrSpec]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ ⌜True⌝) ∗
          (StackBelow rb.sp cap ∗
            ptsTo fmtPtr fdq (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++
              (leBytes32 flags ++ (leBytes16 0#16 ++ leBytes16 prec)))) ∗
            ptsTo digitsPtr ddq digits ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
            vt.recv dataPtr (rem - digits.length))) ?_
        exact sepConj_elim_right _ _
      all_goals first | rfl | exact hsp | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩

/-- Bounded `core::fmt::Arguments` callback contract deducting `budget ≤ rem`. -/
@[expose] def bfmtArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (argStackNeed budget : Nat) (argRes : SepProp)
    (valPtr fmtPtr dataPtr : BitVec 64) (rem : Nat) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr rem
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - budget)
@[simp] theorem bfmtArgSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (sn b : Nat) (ar : SepProp) (vp fp dp : BitVec 64) (r : Nat) :
    (bfmtArgSpec vt sn b ar vp fp dp r).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem bfmtArgSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (sn b : Nat) (ar : SepProp) (vp fp dp : BitVec 64) (r : Nat) :
    (bfmtArgSpec vt sn b ar vp fp dp r).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem disp_off_56 (s : BitVec 64) : s + 48#64 + 8#64 = s + 56#64 := by rw [BitVec.add_assoc]; rfl
private theorem sub_twenty_sub_len {L : Nat} (hL : L ≤ 20) :
    20#64 - BitVec.ofNat 64 (20 - L) = BitVec.ofNat 64 L := by
  have hsum : BitVec.ofNat 64 (20 - L) + BitVec.ofNat 64 L = 20#64 := by
    rw [← BitVec.ofNat_add, show (20 - L) + L = 20 by omega]
  rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bupd_reclaim_and_weaken {C Regs Tail Rest R R' : SepProp} (s : BitVec 64) {off : Nat}
    (bs : List (BitVec 8)) (hsum : off + bs.length = 20) (hw : R ⊢ R')
    (hperm : Tail ⊢ (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) off ∗
      ptsTo (s + BitVec.ofNat 64 (12 + off)) .full bs) ∗ (Rest ∗ R)) :
    (C ∗ Regs ∗ Tail) ⊢ |==> (C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest ∗ R') := by
  have hrec : (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) off ∗
      ptsTo (s + BitVec.ofNat 64 (12 + off)) .full bs) ⊢ |==> ptsToUninit s 32 := by
    rw [← sepConj_assoc, ← ptsToUninit_add (by omega : 12 + off ≤ 2 ^ 64)]
    refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) (Entails.trans (bupd_frame_l _ _) ?_)
    rw [← ptsToUninit_add (by omega : (12 + off) + bs.length ≤ 2 ^ 64),
        show (12 + off) + bs.length = 32 by omega]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs
    (Entails.trans hperm (Entails.trans (sepConj_mono hrec (sepConj_mono_right Rest hw)) (bupd_frame_r _ _))))) ?_
  exact Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _)

/-- Bounded `<u64 as Display>::fmt` (`20 ≤ rem`, consumes `20` bytes from `rem`). -/
@[expose] def bfmtDisplayU64Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (rem : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsToU64 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 20)

theorem bfmt_display_u64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (rem : Nat) (hrem20 : 20 ≤ rem)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt") ctx
      (bfmtDisplayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have hcode_disp : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hven_inner := hplPh.no_veneers rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c
  have hven_pad := hplPh.no_veneers rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48
  let cap := 80 + Nat.max 160 vt.stackNeed
  rw [hplPh.sym_display_usize]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [bfmtDisplayU64Spec, ptsToU64]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo valPtr vdq (leBytes64 v) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr rem)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1, _hval_bnd, hfmt_al, hfmt_bnd, hf21, hf23⟩
  have _hcap80 : 80 ≤ cap := Nat.le_add_right 80 _
  sym_stack_alloc 80; sym_steps 11
  rw [hx1, ptsToUninit_add (addr := rb.sp - 80#64) (m := 12) (n := 20) (by decide)]
  have hsp_sub : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  have hbuf_toNat : ((rb.sp - 80#64) + 12#64).toNat = rb.sp.toNat - 80 + 12 := by
    rw [BitVec.toNat_add, hsp_sub, Nat.mod_eq_of_lt (by change (rb.sp.toNat - 80) + 12 < 2 ^ 64; omega)]; rfl
  have _hbuf_bnd : ((rb.sp - 80#64) + 12#64).toNat + 20 ≤ 2 ^ 64 := by omega
  have _hcap16 : 16 ≤ cap - 80 := Nat.le_trans (by decide : 16 ≤ 160)
    (by dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left 160 vt.stackNeed)
  have hinner_ok := fmt_inner_atom_ok onExit pl ctx v ((rb.sp - 80#64) + 12#64) hcode_inner hlut
  sym_call hinner_ok
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = BitVec.ofNat 64 (20 - (formatDecimalNat v.toNat).length)) (by sep_frame)
  intro hx0_inner; rw [hx0_inner]
  sym_steps 6
  have ⟨_, hlen20⟩ := formatDecimalNat_u64_length v.isLt
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 20#64) = 20#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
      sub_twenty_sub_len hlen20]
  have _hdig_bnd :
      ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length))).toNat +
        (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
    have hoff_lt : 12 + (20 - (formatDecimalNat v.toNat).length) < 2 ^ 64 := by omega
    have hadd :
        ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length))).toNat =
          (rb.sp - 80#64).toNat + (12 + (20 - (formatDecimalNat v.toNat).length)) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt (by omega)]
    omega
  have _hcap_pad : Nat.max 160 vt.stackNeed ≤ cap - 80 := by
    dsimp only [cap]; rw [Nat.add_sub_cancel_left]; exact Nat.le_refl _
  have hpad_ok := bfmt_pad_integral_sym_ok vt fmtPtr dataPtr fdq flags prec
    ((rb.sp - 80#64) + BitVec.ofNat 64 (12 + (20 - (formatDecimalNat v.toNat).length)))
    .full (formatDecimalNat v.toNat) rem (Nat.le_trans hlen20 hrem20) hplPh hctxPh
  sym_call hpad_ok
  simp only [disp_off_56]
  apply Reaches.bupd_left (bupd_reclaim_and_weaken (Rest :=
    StackBelow (rb.sp - 80#64) (cap - 80) ∗
    ptsTo (rb.sp - 80#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x21) ∗
    ptsToUninit (rb.sp - 80#64 + 56#64) 8 ∗
    ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsTo valPtr vdq (leBytes64 v) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ⌜rb_ret.x0.truncate 32 = 0#32⌝)
    (rb.sp - 80#64) (off := 20 - (formatDecimalNat v.toNat).length)
    (formatDecimalNat v.toNat) (by omega)
    (vt.recv_mono dataPtr (by omega : rem - 20 ≤ rem - (formatDecimalNat v.toNat).length))
    (by sep_perm))
  sym_steps 4; sym_stack_free; sym_ret

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2
