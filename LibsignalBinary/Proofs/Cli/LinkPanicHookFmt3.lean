/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2

/-!
# Multi-Mode `core::fmt::write` & Compositional Byte-Tracking Loop (`Cli.LinkPanicHookFmt3`)

Verifies inline-`&str`, single-callback `[0xc0, 0x00]`, and compositional byte-stream loop modes of
`core::fmt::write` plus `PanicLocationAt` unpacking in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_mono
  sepExists_sepConj_left)
open Carbon.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.RustStd (FmtWriteVtable defaultFmtFlags fmtWriteStrSpec fmtWriteStrSpec_frameX16
  fmtWriteStrSpec_frameX30 formatterBytes formatterBytes_length rNvNtCs2kXltWtc1W_4core3fmt5writeAtom)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookChunk4 PanicHookLoadedCtx
  PanicHookPlacement PanicLocationAt)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (reaches_drop_discarded)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (intro_pure_in_tail_pre step_atom_call_blr step_atom_jump_br)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2 (fmtBytesArgSpec fmtBytesArgSpec_frameX16 fmtBytesArgSpec_frameX30)

attribute [local simp] fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30
  fmtBytesArgSpec_frameX16 fmtBytesArgSpec_frameX30

/-! ## 1. Low-Level Bit & Stack-Formatter Helpers -/
private theorem fw_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl
private theorem bit0_b64_false_of_align8 {p : BitVec 64} (h : p.toNat % 8 = 0) : p.getLsbD 0 = false := by
  simp [BitVec.getLsbD, Nat.testBit_zero]; omega
private theorem bit0_odd_true {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.truncate 32 (BitVec.ofNat 64 (2 * n + 1))).getLsbD 0 = true ∧
      (BitVec.ofNat 64 (2 * n + 1)).getLsbD 0 = true := by
  have h64 : (BitVec.ofNat 64 (2 * n + 1)).getLsbD 0 = true := by
    simp [BitVec.getLsbD, Nat.testBit_zero, Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64)]
  exact ⟨by rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, h64]; decide, h64⟩
private theorem lsr1_odd_ofNat64 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 (2 * n + 1) >>> 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow,
    show 2 ^ 1 = 2 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega
private theorem bit0_true_of_trunc32_one {x : BitVec 64} (h : x.truncate 32 = 1#32) :
    (x.truncate 32).getLsbD 0 = true ∧ x.getLsbD 0 = true := by
  have h1 : (x.truncate 32).getLsbD 0 = true := by rw [h]; decide
  exact ⟨h1, by rwa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at h1⟩
private theorem bit0_false_of_trunc32_zero {x : BitVec 64} (h : x.truncate 32 = 0#32) :
    (x.truncate 32).getLsbD 0 = false ∧ x.getLsbD 0 = false := by
  have h1 : (x.truncate 32).getLsbD 0 = false := by rw [h]; decide
  exact ⟨h1, by rwa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at h1⟩
private theorem merge_stack_formatter (s dataPtr vtablePtr : BitVec 64) :
    (ptsTo (s + 8#64) .full (leBytes64 dataPtr) ∗
      ptsTo (s + 16#64) .full (leBytes64 vtablePtr ++ leBytes64 0x60000020#64)) =
    ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) := by
  have htail : leBytes64 0x60000020#64 = leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16) := by decide
  rw [htail, ← (by rw [BitVec.add_assoc]; rfl : (s + 8#64) + 8#64 = s + 16#64)]
  exact (ptsTo_append (addr := s + 8#64) (dq := .full) (bs1 := leBytes64 dataPtr)
    (bs2 := leBytes64 vtablePtr ++ (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))
    (by simp only [List.length_append]; change 8 + (8 + (4 + (2 + 2))) ≤ 2 ^ 64; decide)).symm

private theorem step_reclaim_formatter {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Regs P : SepProp} {post : BitVec 64 → SepProp} (s dataPtr vtablePtr : BitVec 64) (Rest : SepProp)
    (hperm : P ⊢ ptsToUninit s 8 ∗
      ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ Rest)
    (hcont : Reaches onExit pc (C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest) post) :
    Reaches onExit pc (C ∗ Regs ∗ P) post := by
  have h24 : (ptsToUninit s 8 ∗
      ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16)) ⊢ |==> ptsToUninit s 32 := by
    refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_l _ _) ?_)
    rw [formatterBytes_length, ← ptsToUninit_add (by decide : 8 + 24 ≤ 2 ^ 64)]; exact Entails.rfl
  refine Reaches.bupd_left (Q := C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest) ?_ hcont
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) ?_
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs ?_))
    (Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _))
  rw [← sepConj_assoc]; exact Entails.trans (sepConj_mono_left Rest h24) (bupd_frame_r _ _)

/-! ## 2. Inline-String & Single-Callback `[0xc0, 0x00]` `core::fmt::write` -/

/-- Contract for `core::fmt::write` in inline `&str` `Arguments` mode (`x3 = (len <<< 1) | 1`). -/
@[expose] def fmtWriteInlineStrSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := 112 + vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = strPtr ∧
      rb.x3 = BitVec.ofNat 64 (2 * bs.length + 1) ∧ bs.length < 2 ^ 63 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo strPtr sdq bs ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

@[local simp] theorem fmtWriteInlineStrSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dp sp : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) :
    (fmtWriteInlineStrSpec vt dp sp sdq bs s).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem fmtWriteInlineStrSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dp sp : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) :
    (fmtWriteInlineStrSpec vt dp sp sdq bs s).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 4000 in
/-- `AbiCallOk` for `core::fmt::write` when `Arguments` holds an inline `&str` (`x3` bit 0 set). -/
theorem fmt_write_inline_str_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (dataPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteInlineStrSpec vt dataPtr strPtr sdq bs s) := by
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  let cap := 112 + vt.stackNeed
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteInlineStrSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = strPtr ∧
      rb.x3 = BitVec.ofNat 64 (2 * bs.length + 1) ∧ bs.length < 2 ^ 63 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false))
    (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1, hx2, hx3, hlen_lt, hstr_bnd⟩
  sym_stack_alloc 112; sym_steps 10; simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  have hb0 := bit0_odd_true hlen_lt
  sym_branch htbnz
  · have hvt_slot_align : (vt.vtablePtr + 24#64).toNat % 8 = 0 := vt.slot_align
    apply Reaches.with_ctx_ptsTo_discarded vt.hvtable_slot
    sym_steps 11; norm_regs; sym_stack_free; rw [lsr1_odd_ofNat64 hlen_lt]
    rw [show ∀ A B C : SepProp, StackBelow rb.sp cap ∗ A ∗ B ∗ C = A ∗ B ∗ (StackBelow rb.sp cap ∗ C)
      from fun _ _ _ => by sep_perm]
    refine step_atom_jump_br (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x188)
      (rn := .gpr 3#5) (entry := vt.writeStrFn)
      (R := ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn))
      (Qpost := (fmtWriteInlineStrSpec vt dataPtr strPtr sdq bs s).post rb) (rb0 := rb) (cap := cap)
      ?_ ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide)
      ?_ ?_ (Nat.le_add_left _ _) (vt.hwrite_str dataPtr strPtr sdq bs s) ?_ ?_ ?_
    · dsimp only [fmtWriteStrSpec]; exact intro_pure_in_tail_pre ⟨rfl, rfl, rfl, hstr_bnd⟩ (by sep_perm)
    · intro rb' _; dsimp only [fmtWriteStrSpec, fmtWriteInlineStrSpec]; sep_cancel
    all_goals first | rfl | exact hsp | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exfalso; simp only [hb0.2] at htbnz; cases htbnz

/-- One-shot callback contract for `fmt_write_one_cb_sym_ok` (no vtable loop needed). -/
@[expose] def fmtOneCbArgSpec (argStackNeed : Nat) (argRes preRecv : SepProp)
    (postRecv : Bool → SepProp) (valPtr fmtPtr dataPtr vtablePtr : BitVec 64) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ∃ₛ failed : Bool, ⌜rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ postRecv failed

@[local simp] theorem fmtOneCbArgSpec_frameX16 (n : Nat) (ar pr : SepProp) (qr : Bool → SepProp)
    (vp fp dp vtp : BitVec 64) : (fmtOneCbArgSpec n ar pr qr vp fp dp vtp).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem fmtOneCbArgSpec_frameX30 (n : Nat) (ar pr : SepProp) (qr : Bool → SepProp)
    (vp fp dp vtp : BitVec 64) : (fmtOneCbArgSpec n ar pr qr vp fp dp vtp).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Contract for `core::fmt::write` on `[0xc0#8, 0x00#8]` invoking `fmtFn` once (`FormatStringPayload::get`). -/
@[expose] def fmtWriteOneCbSpec (argStackNeed : Nat) (argRes preRecv : SepProp)
    (postRecv : Bool → SepProp) (dataPtr vtablePtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) : AbiSpec where
  stackNeed := 112 + argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      templatePtr.toNat + 2 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
    ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ preRecv
  post := fun _ rb' =>
    ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ∃ₛ failed : Bool, ⌜rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ postRecv failed

@[local simp] theorem fmtWriteOneCbSpec_frameX16 (n : Nat) (ar pr : SepProp) (qr : Bool → SepProp)
    (dp vtp tp : BitVec 64) (tdq : Dfrac) (ap vp fn : BitVec 64) (adq : Dfrac) :
    (fmtWriteOneCbSpec n ar pr qr dp vtp tp tdq ap vp fn adq).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem fmtWriteOneCbSpec_frameX30 (n : Nat) (ar pr : SepProp) (qr : Bool → SepProp)
    (dp vtp tp : BitVec 64) (tdq : Dfrac) (ap vp fn : BitVec 64) (adq : Dfrac) :
    (fmtWriteOneCbSpec n ar pr qr dp vtp tp tdq ap vp fn adq).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Saved callee-saved register slots `[sp + 32 .. sp + 112)` inside `core::fmt::write`. -/
abbrev CalleeSlots5 (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private abbrev OneCbSaved (rb : MachineRegs) (vtablePtr writeStrFn templatePtr : BitVec 64)
    (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) : SepProp :=
  CalleeSlots5 rb ∗ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
  ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x00#8] ∗
  ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn)

private theorem ret_one_cb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb rb' : MachineRegs}
    {ctx argRes Rest : SepProp} {postRecv : Bool → SepProp} {cap : Nat}
    {vtablePtr writeStrFn templatePtr argsPtr valPtr fmtFn : BitVec 64} {tdq adq : Dfrac} (f : Bool)
    (hw0 : rb'.x0.truncate 32 = (if f then 1#32 else 0#32))
    (hperm : Rest ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      (ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x00#8] ∗
        ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ postRecv f))
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
        ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
        ∃ₛ failed : Bool, ⌜rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ postRecv failed)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ r, ⌜CalleeSavedPreserved rb r⌝ ∗ regsOwn r ∗
        StackBelow rb.sp cap ∗ ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
        ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
        ∃ₛ failed : Bool, ⌜r.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ postRecv failed)) :
    Reaches onExit pc (StackBelow rb.sp cap ∗ ctx ∗ regsOwn rb' ∗ Rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ r, ⌜CalleeSavedPreserved rb r⌝ ∗ regsOwn r ∗
        StackBelow rb.sp cap ∗ ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
        ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
        ∃ₛ failed : Bool, ⌜r.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ postRecv failed) := by
  have hs : ptsTo templatePtr tdq [0xc0#8, 0x00#8] =
      (ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x00#8]) :=
    ptsTo_append (addr := templatePtr) (dq := tdq) (bs1 := [0xc0#8]) (bs2 := [0x00#8]) (by decide)
  refine Reaches.mono_pre ?_ hk; rw [hs]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans hperm (sepConj_elim_right _ _))))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
    ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x00#8] ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ postRecv f) ?_
  sep_cancel
  exact Entails.trans (pure_sepConj_intro_left hw0 Entails.rfl)
    (sepExists_intro (fun fl => ⌜rb'.x0.truncate 32 = (if fl then 1#32 else 0#32)⌝ ∗ postRecv fl) f)

set_option maxRecDepth 4000 in
/-- `AbiCallOk` for `core::fmt::write` on `[0xc0#8, 0x00#8]` via a single callback `fmtFn`. -/
theorem fmt_write_one_cb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (argStackNeed : Nat) (argRes preRecv : SepProp)
    (postRecv : Bool → SepProp) (dataPtr vtablePtr writeStrFn templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac)
    (_hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (fmtOneCbArgSpec argStackNeed argRes preRecv postRecv valPtr fmtPtr dataPtr vtablePtr)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteOneCbSpec argStackNeed argRes preRecv postRecv dataPtr vtablePtr templatePtr tdq
        argsPtr valPtr fmtFn adq) := by
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  let cap := 112 + argStackNeed
  have hsplit2 : ptsTo templatePtr tdq [0xc0#8, 0x00#8] =
      (ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x00#8]) :=
    ptsTo_append (addr := templatePtr) (dq := tdq) (bs1 := [0xc0#8]) (bs2 := [0x00#8]) (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteOneCbSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      templatePtr.toNat + 2 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
      ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ preRecv))
    (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1, hx2, hx3, _, hargs_align⟩
  sym_stack_alloc 112; sym_steps 10
  simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  sym_branch htbnz_align
  · exfalso; simp only [bit0_b64_false_of_align8 hargs_align] at htbnz_align; cases htbnz_align
  · (conv => arg 3; rw [hsplit2])
    apply Reaches.with_ctx_ptsTo_discarded hvt_slot
    sym_steps 1; sym_branch hcbz0; sym_steps 6; norm_regs; sym_branch htbnz7
    sym_steps 1; sym_branch hbeq80; sym_steps 1; sym_branch hbeqc0; sym_steps 5
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) &&& 0xffffffff0000ffff#64 ||| 0x60000000#64)) =
      0x60000020#64 by decide]
    have hsp_sub : (rb.sp - 112#64).toNat = rb.sp.toNat - 112 :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
    have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
    have hfmt_toNat : ((rb.sp - 112#64) + 8#64).toNat = rb.sp.toNat - 112 + 8 := by
      rw [BitVec.toNat_add, hsp_sub, Nat.mod_eq_of_lt (by change (rb.sp.toNat - 112) + 8 < 2 ^ 64; omega)]; rfl
    refine step_atom_call_blr (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x5c)
      (rn := .gpr 8#5) (entry := fmtFn)
      (R := ptsToUninit (rb.sp - 112#64) 8 ∗ OneCbSaved rb vtablePtr writeStrFn templatePtr tdq argsPtr valPtr fmtFn adq)
      (cap := cap - 112)
      (fmtOneCbArgSpec_frameX30 argStackNeed argRes preRecv postRecv valPtr ((rb.sp - 112#64) + 8#64) dataPtr vtablePtr)
      ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega)
      (by dsimp [cap, fmtOneCbArgSpec]; omega) (hfmt_fn ((rb.sp - 112#64) + 8#64) (by omega) (by omega)) ?_
    · dsimp only [fmtOneCbArgSpec, OneCbSaved, CalleeSlots5]
      rw [← merge_stack_formatter (rb.sp - 112#64) dataPtr vtablePtr]
      exact intro_pure_in_tail_pre ⟨rfl, rfl⟩ (by sep_perm)
    · intro rb1 hcs1; dsimp only [fmtOneCbArgSpec]
      refine step_reclaim_formatter (rb.sp - 112#64) dataPtr vtablePtr
        (StackBelow (rb.sp - 112#64) (cap - 112) ∗ argRes ∗
          (∃ₛ failed : Bool, ⌜rb1.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ postRecv failed) ∗
          OneCbSaved rb vtablePtr writeStrFn templatePtr tdq argsPtr valPtr fmtFn adq) (by sep_perm) ?_
      refine Reaches.mono_pre (P' :=
        ∃ₛ failed : Bool, ⌜rb1.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 112#64) (cap - 112) ∗ ptsToUninit (rb.sp - 112#64) 32 ∗
            OneCbSaved rb vtablePtr writeStrFn templatePtr tdq argsPtr valPtr fmtFn adq ∗ argRes ∗ postRecv failed))
        (by
          refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ (∃ₛ failed : Bool,
            ⌜rb1.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ postRecv failed) ∗ _) ?_
          rw [sepExists_sepConj_left]; refine sepExists_mono fun _ => by sep_perm) ?_
      refine Reaches.exists_left fun failed => Reaches.pure_left fun hw0_1 => ?_
      rcases rb1 with ⟨x0_1, x1_1, x2_1, x3_1, x4_1, x5_1, x6_1, x7_1, x8_1, x9_1, x10_1, x11_1, x12_1, x13_1, x14_1,
        x15_1, x16_1, x17_1, x18_1, x19_1, x20_1, x21_1, x22_1, x23_1, x24_1, x25_1, x26_1, x27_1, x28_1, x29_1, x30_1,
        sp_1, pst_1, fpsr_1, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
         v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
      rcases hcs1 with ⟨_, _, _, hx22_1, _, _, _, _, hx27_1, hx28_1, _, hsp1, hd8_1, hd9_1, hd10_1, hd11_1, hd12_1, hd13_1, hd14_1, hd15_1⟩
      dsimp only at hx22_1 hx27_1 hx28_1 hsp1 hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1 hw0_1
      subst hx22_1 hx27_1 hx28_1 hsp1; dsimp only [OneCbSaved, CalleeSlots5]
      cases failed
      · sym_branch htbnz_ok
        · exfalso; simp only [(bit0_false_of_trunc32_zero hw0_1).2] at htbnz_ok; cases htbnz_ok
        · sym_steps 4; sym_branch hcbz_end; sym_steps 8; norm_regs; sym_stack_free
          exact ret_one_cb (vtablePtr := vtablePtr) (writeStrFn := writeStrFn) false (by rfl) (by sep_perm) (by sym_ret)
      · sym_branch htbnz_err
        · sym_steps 7; norm_regs; sym_stack_free
          exact ret_one_cb (vtablePtr := vtablePtr) (writeStrFn := writeStrFn) true (by rfl) (by sep_perm) (by sym_ret)
        · exfalso; simp only [(bit0_true_of_trunc32_one hw0_1).2] at htbnz_err; cases htbnz_err

/-! ## 3. Compositional Byte-Tracking Multi-Argument `core::fmt::write` Loop -/
/-- Loop register invariant across `core::fmt::write` format-template steps (`σ = List (BitVec 8)`). -/
structure FmtBytesRegs {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (rb rb_m : MachineRegs)
    (dataPtr argsPtr : BitVec 64) (idx : Nat) : Prop where
  sp_eq : rb_m.sp = rb.sp - 112#64
  x19_eq : rb_m.x19 = argsPtr
  x20_eq : rb_m.x20 = dataPtr
  x21_eq : rb_m.x21 = vt.vtablePtr
  x24_eq : rb_m.x24 = vt.writeStrFn
  x25_eq : rb_m.x25 = BitVec.ofNat 64 idx
  x26_eq : rb_m.x26 = 0x60000020#64
  x27_eq : rb_m.x27 = rb.x27
  x28_eq : rb_m.x28 = rb.x28
  d8_eq : rb_m.simd.v8.truncate 64 = rb.simd.v8.truncate 64
  d9_eq : rb_m.simd.v9.truncate 64 = rb.simd.v9.truncate 64
  d10_eq : rb_m.simd.v10.truncate 64 = rb.simd.v10.truncate 64
  d11_eq : rb_m.simd.v11.truncate 64 = rb.simd.v11.truncate 64
  d12_eq : rb_m.simd.v12.truncate 64 = rb.simd.v12.truncate 64
  d13_eq : rb_m.simd.v13.truncate 64 = rb.simd.v13.truncate 64
  d14_eq : rb_m.simd.v14.truncate 64 = rb.simd.v14.truncate 64
  d15_eq : rb_m.simd.v15.truncate 64 = rb.simd.v15.truncate 64

/-- Step helper preserving `FmtBytesRegs` across non-clobbering instructions and calls. -/
theorem FmtBytesRegs.step {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {vt : FmtWriteVtable onExit ctx (List (BitVec 8))} {rb r1 r2 : MachineRegs}
    {dataPtr argsPtr : BitVec 64} {idx : Nat} (h : FmtBytesRegs vt rb r1 dataPtr argsPtr idx)
    (hsp : r2.sp = r1.sp := by rfl) (h19 : r2.x19 = r1.x19 := by rfl) (h20 : r2.x20 = r1.x20 := by rfl)
    (h21 : r2.x21 = r1.x21 := by rfl) (h24 : r2.x24 = r1.x24 := by rfl) (h25 : r2.x25 = r1.x25 := by rfl)
    (h26 : r2.x26 = r1.x26 := by rfl) (h27 : r2.x27 = r1.x27 := by rfl) (h28 : r2.x28 = r1.x28 := by rfl)
    (hd8 : r2.simd.v8.truncate 64 = r1.simd.v8.truncate 64 := by rfl)
    (hd9 : r2.simd.v9.truncate 64 = r1.simd.v9.truncate 64 := by rfl)
    (hd10 : r2.simd.v10.truncate 64 = r1.simd.v10.truncate 64 := by rfl)
    (hd11 : r2.simd.v11.truncate 64 = r1.simd.v11.truncate 64 := by rfl)
    (hd12 : r2.simd.v12.truncate 64 = r1.simd.v12.truncate 64 := by rfl)
    (hd13 : r2.simd.v13.truncate 64 = r1.simd.v13.truncate 64 := by rfl)
    (hd14 : r2.simd.v14.truncate 64 = r1.simd.v14.truncate 64 := by rfl)
    (hd15 : r2.simd.v15.truncate 64 = r1.simd.v15.truncate 64 := by rfl) :
    FmtBytesRegs vt rb r2 dataPtr argsPtr idx :=
  ⟨hsp.trans h.sp_eq, h19.trans h.x19_eq, h20.trans h.x20_eq, h21.trans h.x21_eq, h24.trans h.x24_eq,
   h25.trans h.x25_eq, h26.trans h.x26_eq, h27.trans h.x27_eq, h28.trans h.x28_eq, hd8.trans h.d8_eq,
   hd9.trans h.d9_eq, hd10.trans h.d10_eq, hd11.trans h.d11_eq, hd12.trans h.d12_eq,
   hd13.trans h.d13_eq, hd14.trans h.d14_eq, hd15.trans h.d15_eq⟩

/-- Saved callee registers + vtable slot inside `core::fmt::write`. -/
abbrev FmtBytesCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (rb : MachineRegs) : SepProp :=
  CalleeSlots5 rb ∗ ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn)

/-- Spatial frame across `core::fmt::write` loop iterations (`σ = List (BitVec 8)`). -/
abbrev FmtBytesFrame {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (rb : MachineRegs) (cap : Nat)
    (invRes : SepProp) (dataPtr : BitVec 64) (s : List (BitVec 8)) (failed : Bool) : SepProp :=
  StackBelow (rb.sp - 112#64) (cap - 112) ∗ ptsToUninit (rb.sp - 112#64) 32 ∗
  FmtBytesCallee vt rb ∗ invRes ∗ vt.recv dataPtr s failed

/-- Return postcondition of `core::fmt::write` tracking exact byte output `targetBs` on success. -/
abbrev FmtBytesPost {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (rb : MachineRegs) (cap : Nat)
    (invRes : SepProp) (dataPtr : BitVec 64) (targetBs : List (BitVec 8)) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp cap ∗ invRes ∗
    ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed = false → s' = targetBs) ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

private theorem fmt_bytes_at_198 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (rb rb_m : MachineRegs) (cap : Nat) (invRes : SepProp) (dataPtr argsPtr : BitVec 64)
    (s targetBs : List (BitVec 8)) (idx : Nat) (failed : Bool)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hcap112 : 112 ≤ cap) (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hregs : FmtBytesRegs vt rb rb_m dataPtr argsPtr idx)
    (hs_ok : failed = false → s = targetBs)
    (hw0 : rb_m.x0.truncate 32 = (if failed then 1#32 else 0#32)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 408#64)
      (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s failed)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  have _ := hsp; have _ := hcode
  rcases hregs with ⟨hsp_m, _, _, _, _, _, _, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hpack : (ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn) ∗
      vt.recv dataPtr s failed) ⊢
      ∃ₛ failed' : Bool, ∃ₛ s' : List (BitVec 8),
        ⌜(failed' = false → s' = targetBs) ∧
          rb_m.x0.truncate 32 = (if failed' then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed' :=
    Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (pure_sepConj_intro_left ⟨hs_ok, hw0⟩ Entails.rfl)
        (Entails.trans (sepExists_intro (fun s' =>
            ⌜(failed = false → s' = targetBs) ∧
              rb_m.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed) s)
          (sepExists_intro (fun f => ∃ₛ s',
            ⌜(f = false → s' = targetBs) ∧
              rb_m.x0.truncate 32 = (if f then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' f) failed)))
  rcases rb_m with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20,
    x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9,
     v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only [FmtBytesFrame, FmtBytesCallee, FmtBytesPost] at hsp_m hx27 hx28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hpack ⊢
  subst hsp_m hx27 hx28
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (Q2 :=
    StackBelow (rb.sp - 112#64) (cap - 112) ∗ ptsToUninit (rb.sp - 112#64) 32 ∗ CalleeSlots5 rb ∗ invRes ∗
    ∃ₛ failed' : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed' = false → s' = targetBs) ∧
        x0.truncate 32 = (if failed' then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed') ?_)) ?_
  · refine Entails.trans (by sep_perm : _ ⊢ StackBelow (rb.sp - 112#64) (cap - 112) ∗
      ptsToUninit (rb.sp - 112#64) 32 ∗ CalleeSlots5 rb ∗ invRes ∗
      (ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn) ∗ vt.recv dataPtr s failed)) ?_
    sep_cancel; exact hpack
  · dsimp only [CalleeSlots5]; sym_steps 6; norm_regs; sym_stack_free; sym_ret

/-- Offset step `+ 1` along a format template atom. -/
theorem add_off_1 (base : BitVec 64) (off : Nat) :
    (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
/-- Offset step `+ 1 + len` along a format template atom. -/
theorem add_off_lit (base : BitVec 64) (off len : Nat) :
    ((base + BitVec.ofNat 64 off) + 1#64) + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + 1 + len) := by
  rw [add_off_1, BitVec.add_assoc, ← BitVec.ofNat_add]
/-- Non-wrapping slice bound for a literal run inside a 48-bit placed rodata atom. -/
theorem rodata_off_lit_bnd {base : BitVec 64} {size off len : Nat}
    (hb48 : base.toNat + size ≤ 2 ^ 48) (hsub : off + 1 + len ≤ size) :
    ((base + BitVec.ofNat 64 off) + 1#64).toNat + len ≤ 2 ^ 64 := by
  rw [add_off_1, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + 1) < 2 ^ 64)]; omega

private theorem bit7_lt128_false {n : Nat} (hn : n < 128) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 n))).getLsbD 7 = false ∧
      (BitVec.zeroExtend 64 (BitVec.ofNat 8 n)).getLsbD 7 = false := by
  have hb : (BitVec.ofNat 8 n).getLsbD 7 = false := by
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : n < 256)]; omega
  have h64 : (BitVec.zeroExtend 64 (BitVec.ofNat 8 n)).getLsbD 7 = false := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hb]; decide
  exact ⟨by rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, h64]; decide, h64⟩

private theorem shl4_ofNat64 {idx : Nat} (h : 16 * idx < 2 ^ 64) :
    BitVec.ofNat 64 idx <<< 4 = BitVec.ofNat 64 (16 * idx) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem mov_w_u8_eq (n : Nat) (hn : n < 256) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.ofNat 8 n))) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

set_option maxRecDepth 4000 in
/-- Step a `< 0x80` literal run from `+0x74` (`+116`) to `+0x68` (`+104`) in `core::fmt::write`. -/
theorem fmt_bytes_lit_at_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (rb rb_m : MachineRegs) (cap : Nat) (invRes : SepProp) (dataPtr argsPtr curPtr : BitVec 64)
    (s targetBs litBs : List (BitVec 8)) (idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcap_vt : vt.stackNeed ≤ cap - 112)
    (hlen_hi : litBs.length < 128) (hlit_bnd : (curPtr + 1#64).toNat + litBs.length ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hlit : ctx ⊢ ptsTo (curPtr + 1#64) .discarded litBs)
    (hx2 : rb_m.x2 = curPtr) (hx8 : rb_m.x8 = BitVec.zeroExtend 64 (BitVec.ofNat 8 litBs.length))
    (hregs : FmtBytesRegs vt rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = (curPtr + 1#64) + BitVec.ofNat 64 litBs.length →
      FmtBytesRegs vt rb rb_n dataPtr argsPtr idx →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ FmtBytesFrame vt rb cap invRes dataPtr (s ++ litBs) false)
        (FmtBytesPost vt rb cap invRes dataPtr targetBs)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
      (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  have hsp_sub : (rb.sp - 112#64).toNat = rb.sp.toNat - 112 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have hb7_1 := (bit7_lt128_false hlen_hi).1
  have hb7_2 := (bit7_lt128_false hlen_hi).2
  rw [show rb_m =
      { rb_m with x2 := curPtr, x8 := BitVec.zeroExtend 64 (BitVec.ofNat 8 litBs.length),
                  x20 := dataPtr, x24 := vt.writeStrFn, sp := rb.sp - 112#64 } by
    have e1 := hx2; have e2 := hx8; have e3 := hregs.x20_eq; have e4 := hregs.x24_eq; have e5 := hregs.sp_eq
    cases rb_m; dsimp only at e1 e2 e3 e4 e5; subst e1 e2 e3 e4 e5; rfl]
  sym_step; sym_branch htbnz7; sym_steps 4; rw [mov_w_u8_eq litBs.length (by omega)]
  apply Reaches.with_ctx_ptsTo_discarded hlit
  refine step_atom_call_blr (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x8c)
    (rn := .gpr 24#5) (entry := vt.writeStrFn)
    (R := ptsToUninit (rb.sp - 112#64) 32 ∗ FmtBytesCallee vt rb ∗ invRes) (cap := cap - 112)
    (fmtWriteStrSpec_frameX30 vt.stackNeed vt.recv vt.onWrite dataPtr (curPtr + 1#64) .discarded litBs s)
    ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega) hcap_vt
    (vt.hwrite_str dataPtr (curPtr + 1#64) .discarded litBs s) ?_
  · dsimp only [FmtBytesFrame, fmtWriteStrSpec]
    exact intro_pure_in_tail_pre ⟨rfl, rfl, rfl, hlit_bnd⟩ (by sep_perm)
  · intro rb2 hcs2; dsimp only [fmtWriteStrSpec]
    rcases hcs2 with ⟨hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, _, hsp2,
      hd8_2, hd9_2, hd10_2, hd11_2, hd12_2, hd13_2, hd14_2, hd15_2⟩
    dsimp only at hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hsp2
    dsimp only at hd8_2 hd9_2 hd10_2 hd11_2 hd12_2 hd13_2 hd14_2 hd15_2
    refine reaches_drop_discarded (curPtr + 1#64) litBs
      (R := (∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
          ⌜vt.onWrite s litBs s' failed ∧ rb2.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed) ∗
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) (cap - 112) ∗
          ptsToUninit (rb.sp - 112#64) 32 ∗ FmtBytesCallee vt rb ∗ invRes)) (by sep_perm) ?_
    refine Reaches.mono_pre (P' :=
      ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
        ⌜vt.onWrite s litBs s' failed ∧ rb2.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        (ctx ∗ regsOwn rb2 ∗ FmtBytesFrame vt rb cap invRes dataPtr s' failed))
      (by
        rw [sepExists_sepConj_left]; refine sepExists_mono fun _ => ?_
        rw [sepExists_sepConj_left]; refine sepExists_mono fun _ => by dsimp only [FmtBytesFrame]; sep_perm) ?_
    refine Reaches.exists_left fun failed => Reaches.exists_left fun s' =>
      Reaches.pure_left fun ⟨hw, hw0_2⟩ => ?_
    have hregs2 : FmtBytesRegs vt rb rb2 dataPtr argsPtr idx :=
      ⟨hsp2, hx19_2.trans hregs.x19_eq, hx20_2, hx21_2.trans hregs.x21_eq, hx24_2,
       hx25_2.trans hregs.x25_eq, hx26_2.trans hregs.x26_eq, hx27_2.trans hregs.x27_eq,
       hx28_2.trans hregs.x28_eq, hd8_2.trans hregs.d8_eq, hd9_2.trans hregs.d9_eq,
       hd10_2.trans hregs.d10_eq, hd11_2.trans hregs.d11_eq, hd12_2.trans hregs.d12_eq,
       hd13_2.trans hregs.d13_eq, hd14_2.trans hregs.d14_eq, hd15_2.trans hregs.d15_eq⟩
    cases failed
    · have hs'_eq : s' = s ++ litBs := happend s litBs s' hw
      subst hs'_eq
      sym_branch htbnz_ok
      · exfalso; simp only [(bit0_false_of_trunc32_zero hw0_2).2] at htbnz_ok; cases htbnz_ok
      · sym_steps 2; refine hk _ ?_ ?_
        · dsimp only; rw [hx22_2, hx23_2]
        · exact hregs2.step
    · sym_branch htbnz_err
      · sym_steps 1; norm_regs
        refine fmt_bytes_at_198 vt rb _ cap invRes dataPtr argsPtr s' targetBs idx true hsp hsp_bound hcap112 hcode ?_ ?_ ?_
        · exact hregs2.step
        · intro h; cases h
        · rfl
      · exfalso; simp only [(bit0_true_of_trunc32_one hw0_2).2] at htbnz_err; cases htbnz_err

set_option maxRecDepth 4000 in
/-- Step a `0xc0` default-placeholder argument from `+0x74` (`+116`) to `+0x68` (`+104`). -/
theorem fmt_bytes_arg_at_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (rb rb_m : MachineRegs) (cap argStackNeed : Nat) (invRes argRes restRes slotRest : SepProp)
    (dataPtr argsPtr curPtr valPtr fmtFn : BitVec 64) (adq : Dfrac)
    (s targetBs argBytes : List (BitVec 8)) (idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcap_arg : argStackNeed ≤ cap - 112) (hidx_lt : 16 * idx < 2 ^ 64)
    (hslot_align : (argsPtr + BitVec.ofNat 64 (16 * idx)).toNat % 8 = 0)
    (hslot_eq : invRes =
      (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ slotRest))
    (hres_eq : invRes = (argRes ∗ restRes))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (fmtBytesArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s))
    (hx2 : rb_m.x2 = curPtr) (hx8 : rb_m.x8 = 0xc0#64)
    (hregs : FmtBytesRegs vt rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = curPtr + 1#64 →
      FmtBytesRegs vt rb rb_n dataPtr argsPtr (idx + 1) →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ FmtBytesFrame vt rb cap invRes dataPtr (s ++ argBytes) false)
        (FmtBytesPost vt rb cap invRes dataPtr targetBs)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
      (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  have hsp_sub : (rb.sp - 112#64).toNat = rb.sp.toNat - 112 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  have hfmt_toNat : ((rb.sp - 112#64) + 8#64).toNat = rb.sp.toNat - 112 + 8 := by
    rw [BitVec.toNat_add, hsp_sub, Nat.mod_eq_of_lt (by change (rb.sp.toNat - 112) + 8 < 2 ^ 64; omega)]; rfl
  rw [show rb_m =
      { rb_m with x2 := curPtr, x8 := 0xc0#64, x19 := argsPtr, x20 := dataPtr,
                  x21 := vt.vtablePtr, x25 := BitVec.ofNat 64 idx, x26 := 0x60000020#64, sp := rb.sp - 112#64 } by
    have e1 := hx2; have e2 := hx8; have e3 := hregs.x19_eq; have e4 := hregs.x20_eq
    have e5 := hregs.x21_eq; have e6 := hregs.x25_eq; have e7 := hregs.x26_eq; have e8 := hregs.sp_eq
    cases rb_m; dsimp only at e1 e2 e3 e4 e5 e6 e7 e8; subst e1 e2 e3 e4 e5 e6 e7 e8; rfl]
  sym_step; sym_branch htbnz7; sym_step; sym_branch hbeq80; sym_step; sym_branch hbeqc0
  (conv => arg 3; dsimp only [FmtBytesFrame]; rw [hslot_eq])
  sym_steps 4; rw [shl4_ofNat64 hidx_lt]; sym_step
  refine step_atom_call_blr (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x5c)
    (rn := .gpr 8#5) (entry := fmtFn)
    (R := ptsToUninit (rb.sp - 112#64) 8 ∗ FmtBytesCallee vt rb ∗ restRes) (cap := cap - 112)
    (fmtBytesArgSpec_frameX30 vt argStackNeed argRes argBytes valPtr ((rb.sp - 112#64) + 8#64) dataPtr s)
    ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega) hcap_arg
    (hfmt_fn ((rb.sp - 112#64) + 8#64) (by omega) (by omega)) ?_
  · dsimp only [fmtBytesArgSpec]; rw [← merge_stack_formatter (rb.sp - 112#64) dataPtr vt.vtablePtr]
    refine intro_pure_in_tail_pre ⟨rfl, rfl⟩ ?_
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ slotRest) ∗ _) ?_
    rw [← hslot_eq, hres_eq]; sep_perm
  · intro rb1 hcs1; dsimp only [fmtBytesArgSpec]
    refine step_reclaim_formatter (rb.sp - 112#64) dataPtr vt.vtablePtr
      (StackBelow (rb.sp - 112#64) (cap - 112) ∗ invRes ∗
        (∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
          ⌜(failed = false → s' = s ++ argBytes) ∧
            rb1.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed) ∗ FmtBytesCallee vt rb)
      (by rw [hres_eq]; sep_perm) ?_
    rcases hcs1 with ⟨hx19_1, hx20_1, hx21_1, hx22_1, _, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1, _, hsp1,
      hd8_1, hd9_1, hd10_1, hd11_1, hd12_1, hd13_1, hd14_1, hd15_1⟩
    dsimp only at hx19_1 hx20_1 hx21_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hsp1
    dsimp only at hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1
    refine Reaches.mono_pre (P' :=
      ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
        ⌜(failed = false → s' = s ++ argBytes) ∧
          rb1.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ FmtBytesFrame vt rb cap invRes dataPtr s' failed))
      (by
        refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ (∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
          ⌜(failed = false → s' = s ++ argBytes) ∧
            rb1.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed) ∗ _) ?_
        rw [sepExists_sepConj_left]; refine sepExists_mono fun _ => ?_
        rw [sepExists_sepConj_left]; refine sepExists_mono fun _ => by dsimp only [FmtBytesFrame]; sep_perm) ?_
    refine Reaches.exists_left fun failed => Reaches.exists_left fun s' =>
      Reaches.pure_left fun ⟨hs'_ok, hw0_1⟩ => ?_
    have hregs1 : FmtBytesRegs vt rb rb1 dataPtr argsPtr idx :=
      ⟨hsp1, hx19_1, hx20_1, hx21_1, hx24_1.trans hregs.x24_eq, hx25_1, hx26_1,
       hx27_1.trans hregs.x27_eq, hx28_1.trans hregs.x28_eq, hd8_1.trans hregs.d8_eq,
       hd9_1.trans hregs.d9_eq, hd10_1.trans hregs.d10_eq, hd11_1.trans hregs.d11_eq,
       hd12_1.trans hregs.d12_eq, hd13_1.trans hregs.d13_eq, hd14_1.trans hregs.d14_eq,
       hd15_1.trans hregs.d15_eq⟩
    cases failed
    · have hs'_eq : s' = s ++ argBytes := hs'_ok rfl
      subst hs'_eq
      sym_branch htbnz_ok
      · exfalso; simp only [(bit0_false_of_trunc32_zero hw0_1).2] at htbnz_ok; cases htbnz_ok
      · sym_step; refine hk _ ?_ ?_
        · dsimp only; exact hx22_1
        · exact ⟨hsp1, hx19_1, hx20_1, hx21_1, hx24_1.trans hregs.x24_eq,
            by dsimp only; rw [hx25_1, ← BitVec.ofNat_add], hx26_1, hx27_1.trans hregs.x27_eq,
            hx28_1.trans hregs.x28_eq, hd8_1.trans hregs.d8_eq, hd9_1.trans hregs.d9_eq,
            hd10_1.trans hregs.d10_eq, hd11_1.trans hregs.d11_eq, hd12_1.trans hregs.d12_eq,
            hd13_1.trans hregs.d13_eq, hd14_1.trans hregs.d14_eq, hd15_1.trans hregs.d15_eq⟩
    · sym_branch htbnz_err
      · sym_steps 1; norm_regs
        refine fmt_bytes_at_198 vt rb _ cap invRes dataPtr argsPtr s' targetBs idx true hsp hsp_bound hcap112 hcode ?_ ?_ ?_
        · exact hregs1.step
        · intro h; cases h
        · rfl
      · exfalso; simp only [(bit0_true_of_trunc32_one hw0_1).2] at htbnz_err; cases htbnz_err

/-- Read a non-zero tag byte at `+0x68` (`+104`) and advance to `+0x74` (`+116`). -/
theorem fmt_bytes_step_68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (rb rb_m : MachineRegs) (cap : Nat) (invRes : SepProp) (dataPtr argsPtr : BitVec 64)
    (s targetBs : List (BitVec 8))
    (atom : ObjDataAtom) (off idx : Nat) (tag : BitVec 8) (htag_ne : tag ≠ 0#8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (htag : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [tag])
    (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (hregs : FmtBytesRegs vt rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x2 = pl.atomAddr atom.id + BitVec.ofNat 64 off →
      rb_n.x8 = BitVec.zeroExtend 64 tag → FmtBytesRegs vt rb rb_n dataPtr argsPtr idx →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
        (ctx ∗ regsOwn rb_n ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
        (FmtBytesPost vt rb cap invRes dataPtr targetBs)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  apply Reaches.with_ctx_ptsTo_discarded htag
  rw [show rb_m = { rb_m with x22 := pl.atomAddr atom.id + BitVec.ofNat 64 off } by
    have e1 := hx22; cases rb_m; dsimp only at e1; subst e1; rfl]
  sym_steps 2; sym_branch hcbz
  · exfalso
    have ht := congrArg BitVec.toNat (eq_of_beq hcbz)
    simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
      Nat.mod_eq_of_lt (by have := tag.isLt; omega : tag.toNat < 2 ^ 64)] at ht
    exact htag_ne (BitVec.eq_of_toNat_eq ht)
  · refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _))) ?_
    exact hk _ rfl rfl (by exact hregs.step)

/-- Read the terminating `0x00#8` tag at `+0x68` (`+104`) and return `w0 = 0` via `+0x198`. -/
theorem fmt_bytes_end_68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (rb rb_m : MachineRegs) (cap : Nat) (invRes : SepProp) (dataPtr argsPtr : BitVec 64)
    (s targetBs : List (BitVec 8)) (hfinal : s = targetBs)
    (atom : ObjDataAtom) (off idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hnul : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [0x00#8])
    (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (hregs : FmtBytesRegs vt rb rb_m dataPtr argsPtr idx) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  apply Reaches.with_ctx_ptsTo_discarded hnul
  rw [show rb_m = { rb_m with x22 := pl.atomAddr atom.id + BitVec.ofNat 64 off } by
    have e1 := hx22; cases rb_m; dsimp only at e1; subst e1; rfl]
  sym_steps 2; sym_branch hcbz; sym_steps 2; norm_regs
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _))) ?_
  refine fmt_bytes_at_198 vt rb _ cap invRes dataPtr argsPtr s targetBs idx false hsp hsp_bound hcap112 hcode ?_ ?_ ?_
  · exact hregs.step
  · intro _; exact hfinal
  · rfl

/-- Enter `core::fmt::write` on a multi-argument template whose first tag byte is `firstTag ≠ 0`. -/
theorem fmt_bytes_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (rb : MachineRegs) (cap : Nat) (invRes : SepProp) (dataPtr tplPtr argsPtr : BitVec 64)
    (s targetBs : List (BitVec 8))
    (firstTag : BitVec 8) (hsp : rb.sp.toNat % 16 = 0) (hcap112 : 112 ≤ cap)
    (hargs_align : argsPtr.toNat % 8 = 0) (htag_ne : firstTag ≠ 0#8)
    (hx0 : rb.x0 = dataPtr) (hx1 : rb.x1 = vt.vtablePtr) (hx2 : rb.x2 = tplPtr) (hx3 : rb.x3 = argsPtr)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (htag : ctx ⊢ ptsTo tplPtr .discarded [firstTag])
    (hk : ∀ (rb_m : MachineRegs), 112 ≤ rb.sp.toNat →
      rb_m.x2 = tplPtr → rb_m.x8 = BitVec.zeroExtend 64 firstTag →
      FmtBytesRegs vt rb rb_m dataPtr argsPtr 0 →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
        (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
        (FmtBytesPost vt rb cap invRes dataPtr targetBs)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ vt.recv dataPtr s false)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  sym_stack_alloc 112; sym_steps 10; simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  sym_branch htbnz_align
  · exfalso; simp only [bit0_b64_false_of_align8 hargs_align] at htbnz_align; cases htbnz_align
  · have hvt_slot_align : (vt.vtablePtr + 24#64).toNat % 8 = 0 := vt.slot_align
    apply Reaches.with_ctx_ptsTo_discarded vt.hvtable_slot; apply Reaches.with_ctx_ptsTo_discarded htag
    sym_steps 1; sym_branch hcbz0
    · exfalso
      have ht := congrArg BitVec.toNat (eq_of_beq hcbz0)
      simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
        Nat.mod_eq_of_lt (by have := firstTag.isLt; omega : firstTag.toNat < 2 ^ 64)] at ht
      exact htag_ne (BitVec.eq_of_toNat_eq ht)
    · sym_steps 5
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) &&& 0xffffffff0000ffff#64 ||| 0x60000000#64)) =
        0x60000020#64 by decide]
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        (hk _ hsp_bound rfl rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      dsimp only [FmtBytesFrame, FmtBytesCallee, CalleeSlots5]
      exact Entails.trans (by sep_perm : _ ⊢ ptsTo tplPtr .discarded [firstTag] ∗ _) (sepConj_elim_right _ _)

/-! ## 4. `core::panic::Location` Unpacking -/

/-- Persistent `.discarded` contents of a `core::panic::Location` at `locPtr`. -/
@[expose] def locDataRes (locPtr filePtr : BitVec 64) (fileBytes : List (BitVec 8)) (line col : BitVec 32) : SepProp :=
  ptsTo locPtr .discarded (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) ∗
  ptsToU32 (locPtr + 16#64) .discarded line ∗ ptsToU32 (locPtr + 20#64) .discarded col ∗ ptsTo filePtr .discarded fileBytes

/-- Unpack `PanicLocationAt locPtr fileBytes line col` into pure alignment/bounds and `locDataRes`. -/
theorem panicLocationAt_unpack (locPtr : BitVec 64) (fileBytes : List (BitVec 8)) (line col : BitVec 32) :
    PanicLocationAt locPtr fileBytes line col ⊢
      ∃ₛ filePtr : BitVec 64,
        ⌜locPtr ≠ 0#64 ∧ locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧
          filePtr ≠ 0#64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ fileBytes.length < 2 ^ 31⌝ ∗
        locDataRes locPtr filePtr fileBytes line col := by
  unfold PanicLocationAt locDataRes
  refine sepExists_mono fun fp => ?_
  have happ : ptsTo locPtr .discarded (leBytes64 fp ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) =
      (ptsToU64 locPtr .discarded fp ∗ ptsToU64 (locPtr + 8#64) .discarded (BitVec.ofNat 64 fileBytes.length)) :=
    ptsTo_append (addr := locPtr) (dq := .discarded) (bs1 := leBytes64 fp)
      (bs2 := leBytes64 (BitVec.ofNat 64 fileBytes.length)) (by change 8 + 8 ≤ 2 ^ 64; decide)
  rw [happ]; sep_perm

end LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3
