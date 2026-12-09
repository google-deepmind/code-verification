/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv

/-!
# Compositional Non-Failing `core::fmt::write` Loop (`Cli.LinkExtProtocol2c`)

Specializes the `core::fmt::write` bytecode loop (`rNvNtCs2kXltWtc1W_4core3fmt5writeAtom`) to
non-failing receiver transitions (`preRecv → midRecv → postRecv`, `w0 = 0#32`) under
`directWriteStrSpec` and `directFmtArgSpec` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r ptsTo ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_right sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.RustStd (
  defaultFmtFlags formatterBytes formatterBytes_length rNvNtCs2kXltWtc1W_4core3fmt5writeAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (reaches_drop_discarded)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (intro_pure_in_tail_pre step_atom_call_blr)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (CalleeSlots5)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  directWriteStrSpec directWriteStrSpec_frameX16 directWriteStrSpec_frameX30
  directFmtArgSpec directFmtArgSpec_frameX16 directFmtArgSpec_frameX30
)

attribute [local simp] directWriteStrSpec_frameX16 directWriteStrSpec_frameX30
  directFmtArgSpec_frameX16 directFmtArgSpec_frameX30

/-! ## 1. Low-Level Bit & Stack-Formatter Helpers -/

private theorem fw_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

private theorem bit0_b64_false_of_align8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    p.getLsbD 0 = false := by
  simp [BitVec.getLsbD, Nat.testBit_zero]; omega

private theorem bit0_false_of_trunc32_zero {x : BitVec 64} (h : x.truncate 32 = 0#32) :
    (x.truncate 32).getLsbD 0 = false ∧ x.getLsbD 0 = false := by
  have h1 : (x.truncate 32).getLsbD 0 = false := by rw [h]; decide
  exact ⟨h1, by rwa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at h1⟩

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
  simp [BitVec.truncate_eq_setWidth, Nat.mod_eq_of_lt hn]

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
      ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16)) ⊢
      |==> ptsToUninit s 32 := by
    refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_l _ _) ?_)
    rw [formatterBytes_length, ← ptsToUninit_add (by decide : 8 + 24 ≤ 2 ^ 64)]; exact Entails.rfl
  refine Reaches.bupd_left (Q := C ∗ Regs ∗ ptsToUninit s 32 ∗ Rest) ?_ hcont
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) ?_
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs ?_))
    (Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _))
  rw [← sepConj_assoc]; exact Entails.trans (sepConj_mono_left Rest h24) (bupd_frame_r _ _)

/-! ## 2. Non-Failing Loop Register & Spatial Invariants -/

/-- Loop register invariant across `core::fmt::write` format-template steps. -/
structure DirectFmtRegs (vtablePtr writeStrFn : BitVec 64) (rb rb_m : MachineRegs)
    (dataPtr argsPtr : BitVec 64) (idx : Nat) : Prop where
  sp_eq : rb_m.sp = rb.sp - 112#64
  x19_eq : rb_m.x19 = argsPtr
  x20_eq : rb_m.x20 = dataPtr
  x21_eq : rb_m.x21 = vtablePtr
  x24_eq : rb_m.x24 = writeStrFn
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

/-- Step helper preserving `DirectFmtRegs` across non-clobbering instructions. -/
theorem DirectFmtRegs.step {vtablePtr writeStrFn : BitVec 64} {rb r1 r2 : MachineRegs}
    {dataPtr argsPtr : BitVec 64} {idx : Nat}
    (h : DirectFmtRegs vtablePtr writeStrFn rb r1 dataPtr argsPtr idx)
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
    DirectFmtRegs vtablePtr writeStrFn rb r2 dataPtr argsPtr idx :=
  ⟨hsp.trans h.sp_eq, h19.trans h.x19_eq, h20.trans h.x20_eq, h21.trans h.x21_eq, h24.trans h.x24_eq,
   h25.trans h.x25_eq, h26.trans h.x26_eq, h27.trans h.x27_eq, h28.trans h.x28_eq, hd8.trans h.d8_eq,
   hd9.trans h.d9_eq, hd10.trans h.d10_eq, hd11.trans h.d11_eq, hd12.trans h.d12_eq,
   hd13.trans h.d13_eq, hd14.trans h.d14_eq, hd15.trans h.d15_eq⟩

/-- Saved callee registers + vtable slot inside `core::fmt::write`. -/
abbrev DirectFmtCallee (vtablePtr writeStrFn : BitVec 64) (rb : MachineRegs) : SepProp :=
  CalleeSlots5 rb ∗ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn)

/-- Spatial frame across `core::fmt::write` loop iterations with current receiver `curRecv`. -/
abbrev DirectFmtFrame (vtablePtr writeStrFn : BitVec 64) (rb : MachineRegs) (cap : Nat)
    (invRes curRecv : SepProp) : SepProp :=
  StackBelow (rb.sp - 112#64) (cap - 112) ∗ ptsToUninit (rb.sp - 112#64) 32 ∗
  DirectFmtCallee vtablePtr writeStrFn rb ∗ invRes ∗ curRecv

/-- Return postcondition of non-failing `core::fmt::write` (`w0 = 0#32`). -/
abbrev DirectFmtPost (rb : MachineRegs) (cap : Nat) (invRes postRecv : SepProp) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp cap ∗ invRes ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

/-! ## 3. Epilogue, Literal, Argument, & Dispatch Combinators -/

private theorem direct_fmt_at_198 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap : Nat) (invRes postRecv : SepProp) (dataPtr argsPtr : BitVec 64)
    (idx : Nat) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hcap112 : 112 ≤ cap) (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx)
    (hw0 : rb_m.x0.truncate 32 = 0#32) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 408#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes postRecv)
      (DirectFmtPost rb cap invRes postRecv) := by
  have _ := hsp; have _ := hcode
  rcases hregs with ⟨hsp_m, _, _, _, _, _, _, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hpack : (ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗ postRecv) ⊢
      ⌜rb_m.x0.truncate 32 = 0#32⌝ ∗ postRecv :=
    Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left hw0 Entails.rfl)
  rcases rb_m with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20,
    x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9,
     v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only [DirectFmtFrame, DirectFmtCallee, DirectFmtPost] at hsp_m hx27 hx28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hpack ⊢
  subst hsp_m hx27 hx28
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (Q2 :=
    StackBelow (rb.sp - 112#64) (cap - 112) ∗ ptsToUninit (rb.sp - 112#64) 32 ∗ CalleeSlots5 rb ∗ invRes ∗
    (⌜x0.truncate 32 = 0#32⌝ ∗ postRecv)) ?_)) ?_
  · refine Entails.trans (by sep_perm : _ ⊢ StackBelow (rb.sp - 112#64) (cap - 112) ∗
      ptsToUninit (rb.sp - 112#64) 32 ∗ CalleeSlots5 rb ∗ invRes ∗
      (ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗ postRecv)) ?_
    sep_cancel
  · dsimp only [CalleeSlots5]; sym_steps 6; norm_regs; sym_stack_free; sym_ret

set_option maxRecDepth 4000 in
/-- Step a `< 0x80` literal run from `+0x74` (`+116`) to `+0x68` (`+104`) in `core::fmt::write`. -/
theorem direct_fmt_lit_at_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap wsStackNeed : Nat) (invRes preRecv midRecv postRecv : SepProp)
    (dataPtr argsPtr curPtr : BitVec 64) (litBs : List (BitVec 8)) (idx : Nat)
    (_hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (_hcap112 : 112 ≤ cap)
    (hcap_ws : wsStackNeed ≤ cap - 112)
    (hlen_hi : litBs.length < 128) (hlit_bnd : (curPtr + 1#64).toNat + litBs.length ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hlit : ctx ⊢ ptsTo (curPtr + 1#64) .discarded litBs)
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv midRecv dataPtr (curPtr + 1#64) .discarded litBs))
    (hx2 : rb_m.x2 = curPtr) (hx8 : rb_m.x8 = BitVec.zeroExtend 64 (BitVec.ofNat 8 litBs.length))
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = (curPtr + 1#64) + BitVec.ofNat 64 litBs.length →
      DirectFmtRegs vtablePtr writeStrFn rb rb_n dataPtr argsPtr idx →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes preRecv)
      (DirectFmtPost rb cap invRes postRecv) := by
  have hsp_sub : (rb.sp - 112#64).toNat = rb.sp.toNat - 112 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have _hb7_1 := (bit7_lt128_false hlen_hi).1
  have _hb7_2 := (bit7_lt128_false hlen_hi).2
  rw [show rb_m =
      { rb_m with x2 := curPtr, x8 := BitVec.zeroExtend 64 (BitVec.ofNat 8 litBs.length),
                  x20 := dataPtr, x24 := writeStrFn, sp := rb.sp - 112#64 } by
    have e1 := hx2; have e2 := hx8; have e3 := hregs.x20_eq; have e4 := hregs.x24_eq; have e5 := hregs.sp_eq
    cases rb_m; dsimp only at e1 e2 e3 e4 e5; subst e1 e2 e3 e4 e5; rfl]
  sym_step; sym_branch _htbnz7; sym_steps 4; rw [mov_w_u8_eq litBs.length (by omega)]
  apply Reaches.with_ctx_ptsTo_discarded hlit
  refine step_atom_call_blr (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x8c)
    (rn := .gpr 24#5) (entry := writeStrFn)
    (R := ptsToUninit (rb.sp - 112#64) 32 ∗ DirectFmtCallee vtablePtr writeStrFn rb ∗ invRes)
    (cap := cap - 112)
    (directWriteStrSpec_frameX30 wsStackNeed preRecv midRecv dataPtr (curPtr + 1#64) .discarded litBs)
    ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega) hcap_ws hws ?_
  · dsimp only [DirectFmtFrame, directWriteStrSpec]
    exact intro_pure_in_tail_pre ⟨rfl, rfl, rfl, hlit_bnd⟩ (by sep_perm)
  · intro rb2 hcs2; dsimp only [directWriteStrSpec]
    rcases hcs2 with ⟨hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, _, hsp2,
      hd8_2, hd9_2, hd10_2, hd11_2, hd12_2, hd13_2, hd14_2, hd15_2⟩
    dsimp only at hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hsp2
    dsimp only at hd8_2 hd9_2 hd10_2 hd11_2 hd12_2 hd13_2 hd14_2 hd15_2
    refine reaches_drop_discarded (curPtr + 1#64) litBs
      (R := ⌜rb2.x0.truncate 32 = 0#32⌝ ∗
        (ctx ∗ regsOwn rb2 ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv))
      (by dsimp only [DirectFmtFrame]; sep_perm) ?_
    refine Reaches.pure_left fun hw0_2 => ?_
    have hregs2 : DirectFmtRegs vtablePtr writeStrFn rb rb2 dataPtr argsPtr idx :=
      ⟨hsp2, hx19_2.trans hregs.x19_eq, hx20_2, hx21_2.trans hregs.x21_eq, hx24_2,
       hx25_2.trans hregs.x25_eq, hx26_2.trans hregs.x26_eq, hx27_2.trans hregs.x27_eq,
       hx28_2.trans hregs.x28_eq, hd8_2.trans hregs.d8_eq, hd9_2.trans hregs.d9_eq,
       hd10_2.trans hregs.d10_eq, hd11_2.trans hregs.d11_eq, hd12_2.trans hregs.d12_eq,
       hd13_2.trans hregs.d13_eq, hd14_2.trans hregs.d14_eq, hd15_2.trans hregs.d15_eq⟩
    sym_branch htbnz_ok
    · exfalso; simp only [(bit0_false_of_trunc32_zero hw0_2).2] at htbnz_ok; cases htbnz_ok
    · sym_steps 2; refine hk _ ?_ ?_
      · dsimp only; rw [hx22_2, hx23_2]
      · exact hregs2.step

set_option maxRecDepth 4000 in
/-- Step a `0xc0` default-placeholder argument from `+0x74` (`+116`) to `+0x68` (`+104`). -/
theorem direct_fmt_arg_at_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap argStackNeed : Nat)
    (invRes argRes restRes slotRest preRecv midRecv postRecv : SepProp)
    (dataPtr argsPtr curPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (idx : Nat)
    (_hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (_hcap112 : 112 ≤ cap)
    (hcap_arg : argStackNeed ≤ cap - 112) (hidx_lt : 16 * idx < 2 ^ 64)
    (_hslot_align : (argsPtr + BitVec.ofNat 64 (16 * idx)).toNat % 8 = 0)
    (hslot_eq : invRes =
      (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ slotRest))
    (hres_eq : invRes = (argRes ∗ restRes))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (directFmtArgSpec argStackNeed argRes preRecv midRecv valPtr fmtPtr dataPtr vtablePtr))
    (hx2 : rb_m.x2 = curPtr) (hx8 : rb_m.x8 = 0xc0#64)
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = curPtr + 1#64 →
      DirectFmtRegs vtablePtr writeStrFn rb rb_n dataPtr argsPtr (idx + 1) →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes preRecv)
      (DirectFmtPost rb cap invRes postRecv) := by
  have hsp_sub : (rb.sp - 112#64).toNat = rb.sp.toNat - 112 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have _hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  have _hfmt_toNat : ((rb.sp - 112#64) + 8#64).toNat = rb.sp.toNat - 112 + 8 := by
    rw [BitVec.toNat_add, hsp_sub, Nat.mod_eq_of_lt (by change (rb.sp.toNat - 112) + 8 < 2 ^ 64; omega)]; rfl
  rw [show rb_m =
      { rb_m with x2 := curPtr, x8 := 0xc0#64, x19 := argsPtr, x20 := dataPtr,
                  x21 := vtablePtr, x25 := BitVec.ofNat 64 idx, x26 := 0x60000020#64, sp := rb.sp - 112#64 } by
    have e1 := hx2; have e2 := hx8; have e3 := hregs.x19_eq; have e4 := hregs.x20_eq
    have e5 := hregs.x21_eq; have e6 := hregs.x25_eq; have e7 := hregs.x26_eq; have e8 := hregs.sp_eq
    cases rb_m; dsimp only at e1 e2 e3 e4 e5 e6 e7 e8; subst e1 e2 e3 e4 e5 e6 e7 e8; rfl]
  sym_step; sym_branch _htbnz7; sym_step; sym_branch _hbeq80; sym_step; sym_branch _hbeqc0
  (conv => arg 3; dsimp only [DirectFmtFrame]; rw [hslot_eq])
  sym_steps 4; rw [shl4_ofNat64 hidx_lt]; sym_step
  refine step_atom_call_blr (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom) (pl := pl) (off := 0x5c)
    (rn := .gpr 8#5) (entry := fmtFn)
    (R := ptsToUninit (rb.sp - 112#64) 8 ∗ DirectFmtCallee vtablePtr writeStrFn rb ∗ restRes)
    (cap := cap - 112)
    (directFmtArgSpec_frameX30 argStackNeed argRes preRecv midRecv valPtr
      ((rb.sp - 112#64) + 8#64) dataPtr vtablePtr)
    ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega) hcap_arg
    (hfmt_fn ((rb.sp - 112#64) + 8#64) (by omega) (by omega)) ?_
  · dsimp only [directFmtArgSpec]; rw [← merge_stack_formatter (rb.sp - 112#64) dataPtr vtablePtr]
    refine intro_pure_in_tail_pre ⟨rfl, rfl⟩ ?_
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ slotRest) ∗ _) ?_
    rw [← hslot_eq, hres_eq]; sep_perm
  · intro rb1 hcs1; dsimp only [directFmtArgSpec]
    refine step_reclaim_formatter (rb.sp - 112#64) dataPtr vtablePtr
      (StackBelow (rb.sp - 112#64) (cap - 112) ∗ invRes ∗
        ⌜rb1.x0.truncate 32 = 0#32⌝ ∗ midRecv ∗ DirectFmtCallee vtablePtr writeStrFn rb)
      (by rw [hres_eq]; sep_perm) ?_
    rcases hcs1 with ⟨hx19_1, hx20_1, hx21_1, hx22_1, _, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1, _, hsp1,
      hd8_1, hd9_1, hd10_1, hd11_1, hd12_1, hd13_1, hd14_1, hd15_1⟩
    dsimp only at hx19_1 hx20_1 hx21_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hsp1
    dsimp only at hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1
    refine Reaches.mono_pre (P' :=
      ⌜rb1.x0.truncate 32 = 0#32⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes midRecv))
      (by dsimp only [DirectFmtFrame]; sep_perm) ?_
    refine Reaches.pure_left fun hw0_1 => ?_
    sym_branch htbnz_ok
    · exfalso; simp only [(bit0_false_of_trunc32_zero hw0_1).2] at htbnz_ok; cases htbnz_ok
    · sym_step; refine hk _ ?_ ?_
      · dsimp only; exact hx22_1
      · exact ⟨hsp1, hx19_1, hx20_1, hx21_1, hx24_1.trans hregs.x24_eq,
          by dsimp only; rw [hx25_1, ← BitVec.ofNat_add], hx26_1, hx27_1.trans hregs.x27_eq,
          hx28_1.trans hregs.x28_eq, hd8_1.trans hregs.d8_eq, hd9_1.trans hregs.d9_eq,
          hd10_1.trans hregs.d10_eq, hd11_1.trans hregs.d11_eq, hd12_1.trans hregs.d12_eq,
          hd13_1.trans hregs.d13_eq, hd14_1.trans hregs.d14_eq, hd15_1.trans hregs.d15_eq⟩

/-- Read a non-zero tag byte at `+0x68` (`+104`) and advance to `+0x74` (`+116`). -/
theorem direct_fmt_step_68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap : Nat) (invRes curRecv postRecv : SepProp)
    (dataPtr argsPtr : BitVec 64) (atom : ObjDataAtom) (off idx : Nat)
    (tag : BitVec 8) (htag_ne : tag ≠ 0#8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (htag : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [tag])
    (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x2 = pl.atomAddr atom.id + BitVec.ofNat 64 off →
      rb_n.x8 = BitVec.zeroExtend 64 tag →
      DirectFmtRegs vtablePtr writeStrFn rb rb_n dataPtr argsPtr idx →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
        (ctx ∗ regsOwn rb_n ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes curRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes curRecv)
      (DirectFmtPost rb cap invRes postRecv) := by
  have _ := hcode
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
theorem direct_fmt_end_68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb rb_m : MachineRegs) (cap : Nat) (invRes postRecv : SepProp)
    (dataPtr argsPtr : BitVec 64) (atom : ObjDataAtom) (off idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hnul : ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [0x00#8])
    (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (hregs : DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr idx) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes postRecv)
      (DirectFmtPost rb cap invRes postRecv) := by
  apply Reaches.with_ctx_ptsTo_discarded hnul
  rw [show rb_m = { rb_m with x22 := pl.atomAddr atom.id + BitVec.ofNat 64 off } by
    have e1 := hx22; cases rb_m; dsimp only at e1; subst e1; rfl]
  sym_steps 2; sym_branch _hcbz; sym_steps 2; norm_regs
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _))) ?_
  refine direct_fmt_at_198 vtablePtr writeStrFn rb _ cap invRes postRecv dataPtr argsPtr idx
    hsp hsp_bound hcap112 hcode ?_ ?_
  · exact hregs.step
  · rfl

/-- Enter `core::fmt::write` on a multi-argument template whose first tag byte is `firstTag ≠ 0`. -/
theorem direct_fmt_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vtablePtr writeStrFn : BitVec 64)
    (rb : MachineRegs) (cap : Nat) (invRes preRecv postRecv : SepProp)
    (dataPtr tplPtr argsPtr : BitVec 64) (firstTag : BitVec 8)
    (hsp : rb.sp.toNat % 16 = 0) (hcap112 : 112 ≤ cap)
    (hargs_align : argsPtr.toNat % 8 = 0) (htag_ne : firstTag ≠ 0#8)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hx0 : rb.x0 = dataPtr) (hx1 : rb.x1 = vtablePtr) (hx2 : rb.x2 = tplPtr) (hx3 : rb.x3 = argsPtr)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (htag : ctx ⊢ ptsTo tplPtr .discarded [firstTag])
    (hk : ∀ (rb_m : MachineRegs), 112 ≤ rb.sp.toNat →
      rb_m.x2 = tplPtr → rb_m.x8 = BitVec.zeroExtend 64 firstTag →
      DirectFmtRegs vtablePtr writeStrFn rb rb_m dataPtr argsPtr 0 →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 116#64)
        (ctx ∗ regsOwn rb_m ∗ DirectFmtFrame vtablePtr writeStrFn rb cap invRes preRecv)
        (DirectFmtPost rb cap invRes postRecv)) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ preRecv)
      (DirectFmtPost rb cap invRes postRecv) := by
  have _ := hsp; have _ := hvt_align
  sym_stack_alloc 112; sym_steps 10; simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  sym_branch htbnz_align
  · exfalso; simp only [bit0_b64_false_of_align8 hargs_align] at htbnz_align; cases htbnz_align
  · apply Reaches.with_ctx_ptsTo_discarded hvt_slot; apply Reaches.with_ctx_ptsTo_discarded htag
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
      dsimp only [DirectFmtFrame, DirectFmtCallee, CalleeSlots5]
      exact Entails.trans (by sep_perm : _ ⊢ ptsTo tplPtr .discarded [firstTag] ∗ _) (sepConj_elim_right _ _)

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2c
