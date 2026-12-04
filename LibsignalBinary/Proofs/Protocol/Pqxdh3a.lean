/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `<Pqxdh as Handshake>::accept` Shared Epilogue & Error Paths (`LibsignalBinary.Proofs.Protocol.Pqxdh3a`)

Shared stack/heap budget constants, `4944`-byte frame epilogue & `192`-byte secret-buffer
deallocation helpers, and early-return error-branch proofs (`not_canonical`, `dh1..4 == 0`) for
`<Pqxdh as Handshake>::accept` (`P122`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_zero
  sepExists_intro pure_sepConj_elim_left
  sepConj_assoc emp_sepConj sepConj_mono_right
  pers_dup
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag isSpeStringTag messageTypeByte
  RustVecU8Own SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptAtom PqxdhAcceptResultOwn
  simdCsEq_trans_csp reaches_split_uninit dealloc_no_refund_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq pure_eq_emp reaches_contradict_false reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  ptsToU64_pair_eq simdCsEq_v8_15
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
  cst16_off4d0Atom
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Stack/Heap Budgets & Pure Bitvector Lemmas -/

@[expose] def pqxdhAcceptPhysNeed : Nat := mallocPhysCost 192 + 5 * mallocPhysCost 32

@[expose] def pqxdhAcceptSlotsNeed : Nat := mallocSlotsCost 192 + 5 * mallocSlotsCost 32

@[expose] def pqxdhAcceptSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  max 65536 (max (4256 + m.mallocStackNeed) (max (160 + m.reallocStackNeed) m.freeStackNeed))

theorem malloc28_le_pqxdhAcceptNeed :
    mallocPhysCost 28 ≤ pqxdhAcceptPhysNeed ∧ mallocSlotsCost 28 ≤ pqxdhAcceptSlotsNeed := by
  decide

theorem orr_one_of_align16 (p : BitVec 64) (h : p.toNat % 16 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hp_lt := p.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rcases i with _ | i
  · rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (p.toNat + 1) % 2 = 1 := by omega
    simp [h1]
  · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hd : (p.toNat + 1) / 2 = p.toNat / 2 := by omega
    simp [hd]

theorem word64_head_byte_eq (b : BitVec 8) (rest : List (BitVec 8)) (h : rest.length = 7) :
    (word64OfBytesLE (b :: rest) 0).truncate 8 = b := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at h; done)
  have hle : leBytes64 (word64OfBytesLE [b, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b, b1, b2, b3, b4, b5, b6, b7] :=
    Carbon.Pure.leBytes64_word64OfBytesLE (xs := [b, b1, b2, b3, b4, b5, b6, b7]) (off := 0) (by simp)
  have hh : (leBytes64 (word64OfBytesLE [b, b1, b2, b3, b4, b5, b6, b7] 0)).head? =
      some ((word64OfBytesLE [b, b1, b2, b3, b4, b5, b6, b7] 0).truncate 8) := by
    simp only [leBytes64, List.head?_cons, Option.some.injEq]
    ext i hi; simp
  rw [hle] at hh
  exact Option.some.inj hh.symm

private theorem mask_ff_w64_bit (k : Fin 32) :
    (1095216660735#64 : BitVec 64).getLsbD k.1 = decide (k.1 < 8) := by
  revert k; decide

theorem and32_ff_word64_head3 (rest : List (BitVec 8)) (h : rest.length = 7) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (word64OfBytesLE (3#8 :: rest) 0)) &&&
        1095216660735#64) = 3#32 := by
  have hb := word64_head_byte_eq 3#8 rest h
  have hmask : ∀ w : BitVec 64,
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&& 1095216660735#64) =
        BitVec.zeroExtend 32 (BitVec.truncate 8 w) := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm := mask_ff_w64_bit ⟨i, hi⟩
    have hi64 : i < 64 := by omega
    change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 w) &&& 1095216660735#64)).getLsbD i =
      (BitVec.setWidth 32 (BitVec.setWidth 8 w)).getLsbD i
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, hi64, decide_true, Bool.true_and, hm]
    by_cases h8 : i < 8 <;> simp [h8]
  rw [hmask, hb]
  rfl

/-! ## 2. Saved Callee-Saved Registers & Shared Epilogue (`+0x5e0` / `+0x5e4` / `+0x5ec`) -/

@[expose] def AcceptSavedRegs (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp + 4864#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp + 4880#64) .full (leBytes64 rb0.x28) ∗
  ptsToUninit (sp + 4888#64) 8 ∗
  ptsTo (sp + 4896#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp + 4912#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp + 4928#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

theorem pers_drop_left {P Q : SepProp} [SepPersistent P] : P ∗ Q ⊢ Q := by
  sep_cancel

theorem reaches_merge_uninit' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (m n mn : Nat) (hmn : m + n = mn)
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit addr mn ∗ Frame) post)
    (hbnd : mn ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc P post := by
  subst hmn
  exact reaches_merge_uninit addr m n hbnd hperm hk

theorem pqxdh_accept_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r5ec : MachineRegs}
    (rb0 : MachineRegs) (subStack : Nat)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hpre : P ⊢ ctx ∗ regsOwn r5ec ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 4864 ∗ AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗ R)
    (hr_sp : r5ec.sp = rb0.sp - 4944#64)
    (hr25 : r5ec.x25 = rb0.x25) (hr26 : r5ec.x26 = rb0.x26) (hr27 : r5ec.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r5ec) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x5ec#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + subStack) ∗ R) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  dsimp only [AcceptSavedRegs]
  have hr_eq : r5ec =
      { r5ec with sp := rb0.sp - 4944#64, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27 } := by
    cases r5ec; subst hr_sp hr25 hr26 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_steps to 0x608
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4864#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4880#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4896#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4912#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4928#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 4864 16 4880 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 4880 8 4888 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 4888 8 4896 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 4896 16 4912 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 4912 16 4928 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 4928 16 4944 rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret

theorem pqxdh_accept_dealloc_5e4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r5e4 : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (secBuf : BitVec 64) (pa sa subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsecNe : secBuf ≠ 0#64)
    (hpre : P ⊢ ctx ∗ regsOwn r5e4 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 4864 ∗ AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ R)
    (hr_sp : r5e4.sp = rb0.sp - 4944#64)
    (hr0 : r5e4.x0 = secBuf) (hr1 : r5e4.x1 = 192#64)
    (hr25 : r5e4.x25 = rb0.x25) (hr26 : r5e4.x26 = rb0.x26) (hr27 : r5e4.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r5e4) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x5e4#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + subStack) ∗ (m.Heap pa sa ∗ R)) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have v5e8 := hpl.no_veneers pqxdhAcceptAtom.id 0x5e8
  have hr_eq : r5e4 =
      { r5e4 with sp := rb0.sp - 4944#64, x0 := secBuf, x1 := 192#64,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27 } := by
    cases r5e4; subst hr_sp hr0 hr1 hr25 hr26 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_step
  have hdealloc := dealloc_no_refund_ok m secBuf 192 pa sa hpl hrt hm
  sym_call hdealloc
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  apply pqxdh_accept_epilogue_ok rb0 subStack hrat hsp0 hsp_bound (R := m.Heap pa sa ∗ R)
  · sep_cancel
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hs1

theorem pqxdh_accept_dealloc_5e0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r5e0 : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (secBuf : BitVec 64) (pa sa subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsecNe : secBuf ≠ 0#64)
    (hpre : P ⊢ ctx ∗ regsOwn r5e0 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 16 ∗ ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 24#64) 4840 ∗ AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ R)
    (hr_sp : r5e0.sp = rb0.sp - 4944#64) (hr1 : r5e0.x1 = 192#64)
    (hr25 : r5e0.x25 = rb0.x25) (hr26 : r5e0.x26 = rb0.x26) (hr27 : r5e0.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r5e0) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x5e0#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + subStack) ∗ (m.Heap pa sa ∗ R)) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hr_eq : r5e0 =
      { r5e0 with sp := rb0.sp - 4944#64, x1 := 192#64,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27 } := by
    cases r5e0; subst hr_sp hr1 hr25 hr26 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_step
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 16#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 16 8 24 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 24 4840 4864 rfl
    (by sep_frame; exact Entails.rfl) ?_
  apply pqxdh_accept_dealloc_5e4_ok m rb0 secBuf pa sa subStack
    hpl hrat hrt hm hfree hsp0 hsp_bound hsecNe (R := R)
  · sep_cancel
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact simdCsEq_v8_15 hsimd

/-! ## 3. Copy-Variant `SignalProtocolError` Result Packer & `DH == 0` Error Paths -/

theorem pack_pqxdh_copy_err (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (tag : Nat) (u1 : BitVec 32) (w0 w1 : BitVec 64)
    (pad4 mid32 tail48 : List (BitVec 8)) (err : SignalProtocolError)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) (hmid32 : mid32.length = 32) (htail48 : tail48.length = 48)
    (hu1 : u1 = 1#32)
    (hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hcopy : isSpeCopyTag tag = true)
    (hmatch : ∀ rv : SpeRuntimeVal, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hne23 : tag ≠ 23) :
    (ptsTo sretPtr .full (leBytes32 u1) ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full mid32 ∗
      ptsTo (sretPtr + 56#64) .full tail48) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.error err) := by
  subst hu1 hw0
  dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail48)
  rw [pure_eq_emp ⟨hsret104, hpad4, htail48⟩, emp_sepConj]
  have hspe :
      (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w1) ∗
        ptsTo (sretPtr + 24#64) .full mid32) ⊢
      ∃ₛ rv : SpeRuntimeVal,
        ⌜SpeMatchesModel rv err⌝ ∗
        SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv := by
    refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w1 ++ mid32)))
    have hnv23 : ∀ pl40, SpeRuntimeVal.copy tag (leBytes64 w1 ++ mid32) ≠ .copy 23 pl40 := by
      intro pl40 heq; cases heq; exact hne23 rfl
    dsimp only [SignalProtocolErrorValOwn, ptsToU64]
    rw [pure_eq_emp (hmatch _ hnv23), emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hcopy, by simp [hmid32]⟩, emp_sepConj,
        ptsTo_append (addr := sretPtr + 8#64) (bs1 := leBytes64 _) (bs2 := leBytes64 w1) (by simp),
        show (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)).length = 8 by simp,
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega,
        ptsTo_append (addr := sretPtr + 16#64) (bs1 := leBytes64 w1) (bs2 := mid32) (by simp [hmid32]),
        show (leBytes64 w1).length = 8 by simp,
        show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega]
    sep_frame
  dsimp only [ptsToU32]
  rw [show sretPtr + 56#64 = sretPtr + 0x38#64 from rfl]
  sep_rw [hspe]
  sep_frame

theorem split_sret104_copy_err (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗
        ptsToUninit (sretPtr + 4#64) 4 ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗
        ptsToUninit (sretPtr + 24#64) 32 ∗
        ptsToUninit (sretPtr + 56#64) 48) := by
  rw [Carbon.ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64) (m := 4) (n := 96) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 4#64) (m := 16) (n := 80) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 4#64 + 16#64) (m := 32) (n := 48) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 65536 in
private theorem word23c_loaded {pl : LinkPlacement} :
    CodeAtomLoaded pqxdhAcceptAtom pl ⊢
      ⌜(pl.atomAddr pqxdhAcceptAtom.id + 0x23c#64).toNat % 4 = 0⌝ ∗
        Carbon.codeAt (pl.atomAddr pqxdhAcceptAtom.id + 0x23c#64) (leBytes32 0x92401fea#32) := by
  have hw := Carbon.ObjLink.codeAtomLoaded_word_noReloc
    (atom := pqxdhAcceptAtom) (pl := pl) (off := 0x23c)
    (by decide) (by decide) (by decide) (by decide)
  have hword : Arm64.word32OfBytesLE pqxdhAcceptAtom.bytes 0x23c = 0x92401fea#32 := by decide
  dsimp only at hw
  rwa [hword] at hw

private theorem eval_word23c (pc : BitVec 64) (rb : MachineRegs) :
    ∃ inst, Arm64.decode 0x92401fea#32 = some inst ∧
      Carbon.evalPureInstr? pc inst rb = some (pc + 4#64, { rb with x10 := 0#64 }) := by
  refine ⟨.logicalImm .W64 .AND .x10 .xzr 255#64, by decide, ?_⟩
  change some (pc + 4#64, { rb with x10 := 0#64 &&& 255#64 }) =
    some (pc + 4#64, { rb with x10 := 0#64 })
  have hand : (0#64 &&& 255#64 : BitVec 64) = 0#64 := by decide
  rw [hand]

theorem pqxdh_accept_dh123_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r1a0 : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr secBuf : BitVec 64) (p7 : List (BitVec 8))
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfree : m.freeStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64) (hp7 : p7.length = 7)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hpre : P ⊢ ctx ∗ regsOwn r1a0 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 8 ∗ ptsTo ((rb0.sp - 4944#64) + 8#64) .full (leBytes64 192#64) ∗
      ptsTo ((rb0.sp - 4944#64) + 16#64) .full (leBytes64 secBuf) ∗
      ptsToUninit ((rb0.sp - 4944#64) + 24#64) 4840 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ R)
    (hr_sp : r1a0.sp = rb0.sp - 4944#64) (hr19 : r1a0.x19 = sretPtr)
    (hr24 : r1a0.x24 = word64OfBytesLE (3#8 :: p7) 0)
    (hr25 : r1a0.x25 = rb0.x25) (hr26 : r1a0.x26 = rb0.x26) (hr27 : r1a0.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r1a0) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x1a0#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + subStack) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn m.Block sretPtr .full (.error .invalidKeyAgreement) ∗
          R ∗ m.Heap pa' sa')) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  rw [split_sret104_copy_err sretPtr]
  have hr_eq : r1a0 =
      { r1a0 with sp := rb0.sp - 4944#64, x19 := sretPtr,
                  x24 := word64OfBytesLE (3#8 :: p7) 0,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27 } := by
    cases r1a0; subst hr_sp hr19 hr24 hr25 hr26 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_steps to 0x1a8
  rw [and32_ff_word64_head3 p7 hp7]
  sym_branch hbr_gt
  sym_steps to 0x1dc
  sym_branch hbr_ne2
  sym_steps to 0x23c
  have hw23c := Entails.trans hcode word23c_loaded
  obtain ⟨inst23c, hdec23c, heval23c⟩ :=
    eval_word23c (pl.atomAddr pqxdhAcceptAtom.id + 0x23c#64) _
  refine Reaches.assert_pure
    (Entails.trans (Carbon.sepConj_elim_left ctx _) (Entails.trans hw23c (Carbon.sepConj_elim_left _ _)))
    fun halign23c => ?_
  refine Reaches.step_pure_in_ctx (Entails.trans hw23c (Carbon.sepConj_elim_right _ _))
    halign23c hdec23c heval23c ?_
  rw [show (pl.atomAddr pqxdhAcceptAtom.id + 0x23c#64) + 4#64 =
      pl.atomAddr pqxdhAcceptAtom.id + 0x240#64 by bv_omega]
  sym_steps to 0x258
  sym_branch hbr_nz
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 8#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 4944#64) 8 8 16 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  refine reaches_mat_uninit (sretPtr + 24#64) 32 (by sep_frame; exact Entails.rfl) fun mid32 hmid32 => ?_
  refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_frame; exact Entails.rfl) fun tail48 htail48 => ?_
  conv in (ptsTo sretPtr .full _) => arg 3; change leBytes32 1#32
  conv in (ptsTo (sretPtr + 8#64) .full _) =>
    arg 3; change leBytes64 (speTagBaseWord + BitVec.ofNat 64 10) ++ leBytes64 0#64
  have hpack := pack_pqxdh_copy_err m.Block sretPtr 10 1#32
    (speTagBaseWord + BitVec.ofNat 64 10) 0#64 pad4 mid32 tail48
    .invalidKeyAgreement hsret104 hpad4 hmid32 htail48 rfl rfl (by decide) (fun _ h => h) (by decide)
  apply Reaches.mono_post; swap
  · apply pqxdh_accept_dealloc_5e0_ok m rb0 secBuf pa sa subStack
      hpl hrat hrt hm hfree hsp0 hsp_bound hsecNe
      (R := PqxdhAcceptResultOwn m.Block sretPtr .full (.error .invalidKeyAgreement) ∗ R)
    · sep_rw [hpack]; sep_cancel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact simdCsEq_v8_15 hsimd
  · intro _
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]
    sep_frame

/-! ## 4. `is_canonical(theirEk) == false` Error Path (`+0xc4 .. +0x114`) -/

theorem intro_ro_invalidBaseKey {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64 ∧
        (pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded cst16_off4d0Atom.bytes) := by
  let a1 := lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
  let a2 := cst16_off4d0Atom
  have hro1 : ctx ⊢ RODataAtomLoaded a1 pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hro2 : ctx ⊢ RODataAtomLoaded a2 pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hb1 : RODataAtomLoaded a1 pl ⊢
      ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a1.id) .discarded a1.bytes := by
    have hp1 : RODataAtomLoaded a1 pl ⊢ ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ :=
      Entails.trans (roDataAtomLoaded_bounds a1 pl)
        (by rw [← Carbon.sepConj_emp ⌜_⌝]
            exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
              rw [pure_eq_emp (by have : a1.size = 28 := rfl; omega)]; exact Entails.rfl)
    exact Entails.trans (Carbon.assert_pure_left hp1)
      (sepConj_mono_right _ (roDataAtomLoaded_noRelocs (atom := a1) (pl := pl) rfl rfl))
  have hb2 : RODataAtomLoaded a2 pl ⊢
      ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes := by
    have hp2 : RODataAtomLoaded a2 pl ⊢ ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ :=
      Entails.trans (roDataAtomLoaded_bounds a2 pl)
        (by rw [← Carbon.sepConj_emp ⌜_⌝]
            exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
              rw [pure_eq_emp (by have : a2.size = 16 := rfl; omega)]; exact Entails.rfl)
    exact Entails.trans (Carbon.assert_pure_left hp2)
      (sepConj_mono_right _ (roDataAtomLoaded_noRelocs (atom := a2) (pl := pl) rfl rfl))
  have h12 : ctx ⊢ (⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes) ∗
      (⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (Carbon.sepConj_mono (Entails.trans hro1 hb1) (Entails.trans hro2 hb2))
  refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans h12 ?_))
  have hperm :
      (⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a1.id) .discarded a1.bytes) ∗
      (⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) ⊢
      ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64 ∧ (pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗
      ptsTo (pl.atomAddr a2.id) .discarded a2.bytes := by
    have hmid :
        (⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a1.id) .discarded a1.bytes) ∗
        (⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) ⊢
        ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗ ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗
        ptsTo (pl.atomAddr a2.id) .discarded a2.bytes := by
      sep_perm
    refine Entails.trans hmid ?_
    refine pure_sepConj_elim_left fun hp1 => pure_sepConj_elim_left fun hp2 => ?_
    rw [pure_eq_emp ⟨hp1, hp2⟩, emp_sepConj]; exact Entails.rfl
  exact hperm

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_not_canonical_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r0c4 : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr : BitVec 64) (physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (halloc_sn : 16 + m.mallocStackNeed ≤ subStack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hp28 : mallocPhysCost 28 ≤ physNeed) (hs28 : mallocSlotsCost 28 ≤ slotsNeed)
    (hpa0 : physNeed ≤ physAvail) (hsa0 : slotsNeed ≤ slotsAvail)
    (hpre : P ⊢ ctx ∗ regsOwn r0c4 ∗ StackBelow (rb0.sp - 4944#64) subStack ∗
      ptsToUninit (rb0.sp - 4944#64) 4864 ∗ AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗ m.Heap physAvail slotsAvail ∗ R)
    (hr_sp : r0c4.sp = rb0.sp - 4944#64) (hr19 : r0c4.x19 = sretPtr)
    (hr25 : r0c4.x25 = rb0.x25) (hr26 : r0c4.x26 = rb0.x26) (hr27 : r0c4.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r0c4) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0xc4#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + subStack) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn m.Block sretPtr .full
            (.error (.invalidMessage .preKey .decryptionFailed)) ∗
          R ∗ m.Heap pa' sa')) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have vc4 := hpl.no_veneers pqxdhAcceptAtom.id 0xc4
  have vd4 := hpl.no_veneers pqxdhAcceptAtom.id 0xd4
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hr_eq : r0c4 =
      { r0c4 with sp := rb0.sp - 4944#64, x19 := sretPtr,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27 } := by
    cases r0c4; subst hr_sp hr19 hr25 hr26 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_call hshim
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  sym_steps to 0xd4
  have hpure_alloc28 : 1 ≤ (28#64 : BitVec 64).toNat ∧ (28#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (28#64 : BitVec 64).toNat ∧
      mallocPhysCost (28#64 : BitVec 64).toNat ≤ physAvail ∧
      mallocSlotsCost (28#64 : BitVec 64).toNat ≤ slotsAvail := by
    change 1 ≤ 28 ∧ 28 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 28 ∧
      mallocPhysCost 28 ≤ physAvail ∧ mallocSlotsCost 28 ≤ slotsAvail
    exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
  sym_call halloc
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  sym_branch hoom
  · simp only [beq_iff_eq] at hoom
    simp only [hoom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let buf28 := rb_ret.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 28#64)).toNat = 28 from rfl]
    refine reaches_strip_alloc_pure (o := buf28) (n := 28) (by sep_frame; exact Entails.rfl)
      fun hbufNe _ hbufBnd => ?_
    have hsplit_sret :
        ptsToUninit sretPtr 104 =
          (ptsToUninit sretPtr 4 ∗
            ptsToUninit (sretPtr + 4#64) 4 ∗
            ptsToUninit (sretPtr + 8#64) 16 ∗
            ptsToUninit (sretPtr + 24#64) 16 ∗
            ptsToUninit (sretPtr + 40#64) 1 ∗
            ptsToUninit (sretPtr + 41#64) 15 ∗
            ptsToUninit (sretPtr + 56#64) 48) := by
      rw [Carbon.ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
          Carbon.ptsToUninit_add (addr := sretPtr + 4#64) (m := 4) (n := 96) (by decide),
          Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 4#64) (m := 16) (n := 80) (by decide),
          Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 4#64 + 16#64) (m := 16) (n := 64) (by decide),
          Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 4#64 + 16#64 + 16#64) (m := 1) (n := 63) (by decide),
          Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 4#64 + 16#64 + 16#64 + 1#64) (m := 15) (n := 48) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hsplit_sret]
    refine Reaches.mono_pre (by sep_rw [intro_ro_invalidBaseKey hrat hcodecs]; exact Entails.rfl) ?_
    sym_open_inv as ⟨hro1Bnd, hro2Bnd⟩
    have hcode_ro :
        ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
          ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded cst16_off4d0Atom.bytes ⊢
        CodeAtomLoaded pqxdhAcceptAtom pl :=
      Entails.trans (Carbon.sepConj_mono hcode Entails.rfl) (by sep_cancel)
    rw [Carbon.ptsToUninit_add (addr := buf28) (m := 16) (n := 12) (by decide)]
    sym_steps to 0x108
    set w0 := word128OfBytesLE
      (Carbon.Pure.readSlice lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 0 16) 0
    set w1 := word128OfBytesLE
      (Carbon.Pure.readSlice lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 12 16) 0
    have hsplit16 :
        ptsTo buf28 .full (leBytes128 w0) =
          (ptsTo buf28 .full ((leBytes128 w0).take 12) ∗
            ptsTo (buf28 + 12#64) .full ((leBytes128 w0).drop 12)) := by
      conv_lhs => rw [← List.take_append_drop 12 (leBytes128 w0)]
      rw [ptsTo_append (addr := buf28) (bs1 := (leBytes128 w0).take 12)
            (bs2 := (leBytes128 w0).drop 12)
            (by rw [List.length_take, List.length_drop, Carbon.Pure.leBytes128_length]; decide),
          show ((leBytes128 w0).take 12).length = 12 by
            rw [List.length_take, Carbon.Pure.leBytes128_length]; decide]
    rw [hsplit16]
    refine reaches_forget_ptsTo (buf28 + 12#64) 4 (by sep_frame; exact Entails.rfl)
      (by rw [List.length_drop, Carbon.Pure.leBytes128_length]) ?_
    refine reaches_merge_uninit' (buf28 + 12#64) 4 12 16 rfl
      (by rw [show (buf28 + 12#64) + 4#64 = buf28 + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x5ec
    refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
    refine reaches_mat_uninit (sretPtr + 41#64) 15 (by sep_frame; exact Entails.rfl) fun tail15 htail15 => ?_
    refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_frame; exact Entails.rfl) fun tail48 htail48 => ?_
    have hcst4d0 :
        leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) =
          leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64 := by
      decide
    set strBs := (leBytes128 w0).take 12 ++ leBytes128 w1
    have hstr28 : strBs.length = 28 := by
      dsimp only [strBs]
      rw [List.length_append, List.length_take, Carbon.Pure.leBytes128_length,
          Carbon.Pure.leBytes128_length]
      decide
    have hmerge28 :
        (ptsTo buf28 .full ((leBytes128 w0).take 12) ∗
          ptsTo (buf28 + 12#64) .full (leBytes128 w1)) =
        ptsTo buf28 .full strBs := by
      dsimp only [strBs]
      rw [ptsTo_append (addr := buf28) (bs1 := (leBytes128 w0).take 12) (bs2 := leBytes128 w1)
            (by rw [List.length_take, Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes128_length]; omega),
          show ((leBytes128 w0).take 12).length = 12 by
            rw [List.length_take, Carbon.Pure.leBytes128_length]; decide]
    have hpack :
        (ptsTo sretPtr .full (leBytes32 1#32) ∗
          ptsTo (sretPtr + 4#64) .full pad4 ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64) ∗
          ptsTo (sretPtr + 24#64) .full (leBytes64 buf28 ++ leBytes64 28#64) ∗
          ptsTo (sretPtr + 40#64) .full [3#8] ∗
          ptsTo (sretPtr + 41#64) .full tail15 ∗
          ptsTo (sretPtr + 56#64) .full tail48 ∗
          ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
        PqxdhAcceptResultOwn m.Block sretPtr .full
          (.error (.invalidMessage .preKey .decryptionFailed)) := by
      dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      refine Entails.trans ?_ (sepExists_intro _ tail48)
      rw [pure_eq_emp ⟨hsret104, hpad4, htail48⟩, emp_sepConj]
      have hspe :
          (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64) ∗
            ptsTo (sretPtr + 24#64) .full (leBytes64 buf28 ++ leBytes64 28#64) ∗
            ptsTo (sretPtr + 40#64) .full [3#8] ∗
            ptsTo (sretPtr + 41#64) .full tail15 ∗
            ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
          ∃ₛ rv : SpeRuntimeVal,
            ⌜SpeMatchesModel rv (.invalidMessage .preKey .decryptionFailed)⌝ ∗
            SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv := by
        refine Entails.trans ?_ (sepExists_intro _ (.withString 24 strBs (3#8 :: tail15)))
        have hm : SpeMatchesModel (.withString 24 strBs (3#8 :: tail15))
            (.invalidMessage .preKey .decryptionFailed) :=
          ⟨strBs, tail15, htail15, rfl⟩
        dsimp only [SignalProtocolErrorValOwn]
        rw [pure_eq_emp hm, emp_sepConj,
            pure_eq_emp ⟨by bv_omega, by decide, by simp [htail15]⟩, emp_sepConj]
        have hvec :
            (ptsToU64 (sretPtr + 16#64) .full 28#64 ∗
              ptsToU64 (sretPtr + 24#64) .full buf28 ∗
              ptsToU64 (sretPtr + 32#64) .full 28#64 ∗
              ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
            RustVecU8Own m.Block ((sretPtr + 8#64) + 8#64) .full strBs := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro _ 28)
          refine Entails.trans ?_ (sepExists_intro _ buf28)
          simp only [hstr28, show ¬(28 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero,
            BitVec.add_assoc, BitVec.reduceAdd]
          rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 28, by decide, hbufNe, hbufBnd⟩, emp_sepConj]
          sep_perm
        rw [ptsTo_append (addr := sretPtr + 8#64) (bs1 := leBytes64 _) (bs2 := leBytes64 28#64) (by simp),
            show (leBytes64 (speTagBaseWord + 24#64)).length = 8 by simp,
            show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega,
            ← ptsToU64_pair_eq (sretPtr + 24#64) buf28 28#64,
            show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega,
            show (3#8 :: tail15) = [3#8] ++ tail15 from rfl,
            ptsTo_append (addr := (sretPtr + 8#64) + 32#64) (bs1 := [3#8]) (bs2 := tail15) (by simp [htail15]),
            show ([3#8] : List (BitVec 8)).length = 1 from rfl,
            show (sretPtr + 8#64) + 32#64 = sretPtr + 40#64 by bv_omega,
            show (sretPtr + 40#64) + 1#64 = sretPtr + 41#64 by bv_omega]
        change (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
            ptsToU64 (sretPtr + 16#64) .full 28#64) ∗ _ ⊢ _
        rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at hvec
        sep_rw [hvec]
        sep_frame
      dsimp only [ptsToU32]
      rw [show sretPtr + 56#64 = sretPtr + 0x38#64 from rfl]
      sep_rw [hspe]
      sep_frame
    rw [hcst4d0]
    apply Reaches.mono_post; swap
    · apply pqxdh_accept_epilogue_ok rb0 subStack hrat hsp0 hsp_bound
        (R := PqxdhAcceptResultOwn m.Block sretPtr .full
          (.error (.invalidMessage .preKey .decryptionFailed)) ∗
          m.Heap (physAvail - mallocPhysCost 28) (slotsAvail - mallocSlotsCost 28) ∗ R)
      · sep_rw [Entails.of_eq hmerge28]; sep_rw [hpack]; sep_cancel
      · rfl
      · rfl
      · rfl
      · rfl
      · exact simdCsEq_v8_15 hs2
    · intro _
      refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 28))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 28))
      rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
      sep_frame

end LibsignalBinary.Proofs.Protocol.Pqxdh3a
