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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbOk -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Uniform Arm Entry, Cloned `Vec`, & Shared Exits (`StatesFromPbEntry`)

Defines the uniform arm-entry register/bound contracts, `ClonedVecBuf` join combinators for inline
`Vec<u8>` clones, `OkStage` stack split/materialization helpers, and shared exit blocks (`0x07d4`,
`0x07d8`, `0x07e8`, `0x07fc`, `0x19f0`, `0x20b8`, `0x20bc`) across the 11 jump-table arms in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbEntry

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro
  ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error V1State States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesResultOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom V1StateAuthMaxOk SpqrStatesFromPbDeps
  DropVecSlot add_ofNat_bound ptsTo_leBytes64_pair
  pack_byteVec_hdr spqrByteVecOwn_to_dropVecSlot
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  forget_u64 jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step
  spqrErrWitness_stateDecode pack_spqrErr_3u64
  exec_err_286c
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  SretWritten SretBelow378 SretBelow230 OkStageOwn OkStageGaps exec_ok_26d0
)

/-! ## 1. Uniform Arm Entry Register & Bound Contracts -/

/-- Uniform GPR equalities established at `0x7c: br x11` for all 11 jump-table arms. -/
structure ArmEntryRegs (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) : Prop where
  csF  : CsStatesFrame rb0 rb
  hsp  : rb.sp = rb0.sp - 0x980#64
  hx13 : rb.x13 = (rb0.sp - 0x980#64) + 0x500#64
  hx19 : rb.x19 = sretPtr
  hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64
  hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64
  hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64
  hx28 : rb.x28 = pbPtr
  hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64

/-- Uniform alignment, address-space, and heap-budget bounds at `States::from_pb` arm entry. -/
structure ArmEntryBounds {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) : Prop where
  hsp0      : rb0.sp.toNat % 16 = 0
  hsp980    : 0x980 ≤ rb0.sp.toNat
  hpb_bnd   : pbPtr.toNat + 0xe0 ≤ 2 ^ 64
  hpb_al    : pbPtr.toNat % 8 = 0
  hsret_bnd : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64
  hsret_al  : sretPtr.toNat % 8 = 0
  hphys     : statesFromPbPhysNeed deps pb ≤ physAvail
  hslots    : statesFromPbSlotsNeed deps pb ≤ slotsAvail
  hmax      : V1StateAuthMaxOk pb

theorem ArmEntryBounds.sp0_align16 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m}
    {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {physAvail slotsAvail : Nat}
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail) :
    (rb0.sp - 0x980#64).toNat % 16 = 0 := by
  have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hb.hsp980
  rw [BitVec.toNat_sub_of_le hbv]
  have := hb.hsp0
  change (rb0.sp.toNat - 0x980) % 16 = 0; omega

theorem ArmEntryBounds.sp0_bound {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m}
    {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {physAvail slotsAvail : Nat}
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail) :
    (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64 := by
  have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hb.hsp980
  rw [BitVec.toNat_sub_of_le hbv]
  have := rb0.sp.isLt
  change rb0.sp.toNat - 0x980 + 0x980 ≤ 2 ^ 64; omega

theorem merge_pb_uninit (pbPtr : BitVec 64) (payLen tailLen : Nat)
    (h : payLen + tailLen = 0xd8 := by decide) :
    (ptsToUninit pbPtr 8 ∗
      ptsToUninit (pbPtr + 8#64) payLen ∗
      ptsToUninit (pbPtr + BitVec.ofNat 64 (8 + payLen)) tailLen) =
      ptsToUninit pbPtr 0xe0 := by
  have h1 : (ptsToUninit (pbPtr + 8#64) payLen ∗
      ptsToUninit (pbPtr + BitVec.ofNat 64 (8 + payLen)) tailLen) =
      ptsToUninit (pbPtr + 8#64) 0xd8 := by
    have hadd : (pbPtr + 8#64) + BitVec.ofNat 64 payLen = pbPtr + BitVec.ofNat 64 (8 + payLen) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [← hadd, ← ptsToUninit_add (addr := pbPtr + 8#64) (m := payLen) (n := tailLen) (by omega), h]
  rw [h1, ← ptsToUninit_add (addr := pbPtr) (m := 8) (n := 0xd8) (by decide)]

/-! ## 2. `ClonedVecBuf` Join & Cleanup Combinators for Inline `Vec<u8>` Clones -/

/-- Branch-joined ownership of a freshly cloned `Vec<u8>` backing buffer (`cap = bs.length`),
covering both `bs.length = 0` (`dstPtr = 1#64`) and `bs.length > 0` (`__rust_alloc` + `memcpy`). -/
@[expose] def ClonedVecBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dstPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜dstPtr ≠ 0#64 ∧ dstPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
  if bs.length = 0 then emp
  else ptsTo dstPtr .full bs ∗ m.Block dstPtr bs.length

theorem clonedVecBuf_empty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bs : List (BitVec 8)) (h0 : bs.length = 0) :
    emp ⊢ ClonedVecBuf m 1#64 bs := by
  unfold ClonedVecBuf
  simp only [h0, ↓reduceIte, Nat.add_zero]
  exact pure_sepConj_intro_left ⟨by decide, by decide, by decide⟩ Entails.rfl

theorem clonedVecBuf_nonempty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dstPtr : BitVec 64) (bs : List (BitVec 8))
    (hne0 : bs.length ≠ 0) (hptr : dstPtr ≠ 0#64)
    (hbnd : dstPtr.toNat + bs.length ≤ 2 ^ 64) (h63 : bs.length < 2 ^ 63) :
    (ptsTo dstPtr .full bs ∗ m.Block dstPtr bs.length) ⊢ ClonedVecBuf m dstPtr bs := by
  unfold ClonedVecBuf
  simp only [hne0, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hptr, hbnd, h63⟩ Entails.rfl

theorem pack_cloned_byteVec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr dstPtr : BitVec 64) (bs : List (BitVec 8))
    (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full dstPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ClonedVecBuf m dstPtr bs) ⊢
      SpqrByteVecOwn m.Block hdrPtr .full bs := by
  unfold ClonedVecBuf
  refine Entails.trans
    (show _ ⊢
      ⌜dstPtr ≠ 0#64 ∧ dstPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (hdrPtr + 8#64) .full dstPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          if bs.length = 0 then emp else ptsTo dstPtr .full bs ∗ m.Block dstPtr bs.length) by
      sep_perm) ?_
  apply pure_sepConj_elim_left
  rintro ⟨hptr, hbnd, h63⟩
  have hpack := pack_byteVec_hdr m hdrPtr bs bs.length dstPtr h24 (Nat.le_refl _) h63 hptr hbnd
  by_cases h0 : bs.length = 0
  · simp only [h0, ↓reduceIte] at hpack ⊢; exact hpack
  · simp only [h0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj] at hpack ⊢; exact hpack

theorem clonedVecBuf_to_dropSlot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr dstPtr : BitVec 64) (bs : List (BitVec 8))
    (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full dstPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ClonedVecBuf m dstPtr bs) ⊢
      |==> DropVecSlot m hdrPtr :=
  Entails.trans (pack_cloned_byteVec m hdrPtr dstPtr bs h24)
    (spqrByteVecOwn_to_dropVecSlot m hdrPtr bs)

theorem reclaim_clonedVecBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dstPtr : BitVec 64) (bs : List (BitVec 8)) :
    ClonedVecBuf m dstPtr bs ⊢
      |==> (⌜dstPtr ≠ 0#64 ∧ dstPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
        if bs.length = 0 then emp
        else ptsToUninit dstPtr bs.length ∗ m.Block dstPtr bs.length) := by
  unfold ClonedVecBuf
  apply pure_sepConj_elim_left
  rintro ⟨hptr, hbnd, h63⟩
  by_cases h0 : bs.length = 0
  · rw [h0] at hbnd
    simp only [h0, ↓reduceIte]
    exact Entails.trans (pure_sepConj_intro_left ⟨hptr, hbnd, by decide⟩ Entails.rfl) (bupd_intro _)
  · simp only [h0, ↓reduceIte]
    have hrec := m.reclaim_vec_prefix (ptr := dstPtr) (bs := bs) (req := bs.length)
      (Nat.le_refl _) (by omega)
    simp only [Nat.sub_self, ptsToUninit_zero, emp_sepConj] at hrec
    exact Entails.trans (pure_sepConj_intro_left ⟨hptr, hbnd, h63⟩ hrec) (Carbon.bupd_frame_l _ _)

/-! ## 3. `OkStage` Stack Split & `ptsToUninit` Materialization Combinators -/

/-- Exact decomposition of `ptsToUninit sp0 0x910` into `OkStageGaps sp0` and the 10 stack slots
below `sp0 + 0x910` read by `exec_ok_26d0`. -/
theorem split_stack_okStage (sp0 : BitVec 64) :
    ptsToUninit sp0 0x910 =
      (OkStageGaps sp0 ∗
        ptsToUninit (sp0 + 0x94#64) 4 ∗
        ptsToUninit (sp0 + 0xa8#64) 8 ∗
        ptsToUninit (sp0 + 0xbc#64) 4 ∗
        ptsToUninit (sp0 + 0xc0#64) 8 ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x148 ∗
        ptsToUninit (sp0 + 0x250#64) 0x108 ∗
        ptsToUninit (sp0 + 0x360#64) 0x30 ∗
        ptsToUninit (sp0 + 0x770#64) 0x28) := by
  dsimp only [OkStageGaps]
  rw [ptsToUninit_add (addr := sp0) (m := 0x94) (n := 0x87c) (by decide),
    ptsToUninit_add (addr := sp0 + 0x94#64) (m := 4) (n := 0x878) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x94#64) + 4#64) (m := 0x10) (n := 0x868) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0x94#64) + 4#64) + 0x10#64) (m := 8) (n := 0x860) (by decide),
    ptsToUninit_add (addr := (((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) (m := 0x0c) (n := 0x854) (by decide),
    ptsToUninit_add (addr := ((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) (m := 4) (n := 0x850) (by decide),
    ptsToUninit_add (addr := (((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) (m := 8) (n := 0x848) (by decide),
    ptsToUninit_add (addr := ((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) (m := 0x10) (n := 0x838) (by decide),
    ptsToUninit_add (addr := (((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) (m := 8) (n := 0x830) (by decide),
    ptsToUninit_add (addr := ((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) (m := 0x10) (n := 0x820) (by decide),
    ptsToUninit_add (addr := (((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) (m := 8) (n := 0x818) (by decide),
    ptsToUninit_add (addr := ((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) (m := 8) (n := 0x810) (by decide),
    ptsToUninit_add (addr := (((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) + 8#64) (m := 0x148) (n := 0x6c8) (by decide),
    ptsToUninit_add (addr := ((((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x148#64) (m := 8) (n := 0x6c0) (by decide),
    ptsToUninit_add (addr := (((((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x148#64) + 8#64) (m := 0x108) (n := 0x5b8) (by decide),
    ptsToUninit_add (addr := ((((((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x148#64) + 8#64) + 0x108#64) (m := 8) (n := 0x5b0) (by decide),
    ptsToUninit_add (addr := (((((((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x148#64) + 8#64) + 0x108#64) + 8#64) (m := 0x30) (n := 0x580) (by decide),
    ptsToUninit_add (addr := ((((((((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x148#64) + 8#64) + 0x108#64) + 8#64) + 0x30#64) (m := 0x3e0) (n := 0x1a0) (by decide),
    ptsToUninit_add (addr := (((((((((((((((((sp0 + 0x94#64) + 4#64) + 0x10#64) + 8#64) + 0x0c#64) + 4#64) + 8#64) + 0x10#64) + 8#64) + 0x10#64) + 8#64) + 8#64) + 0x148#64) + 8#64) + 0x108#64) + 8#64) + 0x30#64) + 0x3e0#64) (m := 0x28) (n := 0x178) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

theorem materialize_bytes_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {state rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (n : Nat)
    (hsplit : state ⊢ ptsToUninit addr n ∗ rest)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc state post :=
  Reaches.mono_pre hsplit (Reaches.materialize_uninit addr n hk)

theorem materialize_u64_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {state rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64)
    (hsplit : state ⊢ ptsToUninit addr 8 ∗ rest)
    (hk : ∀ w : BitVec 64, Reaches onExit pc (ptsToU64 addr .full w ∗ rest) post) :
    Reaches onExit pc state post := by
  refine Reaches.mono_pre hsplit (Reaches.materialize_uninit addr 8 fun bs hbs => ?_)
  have heq : ptsTo addr .full bs = ptsToU64 addr .full (word64OfBytesLE bs 0) := by
    unfold ptsToU64
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hbs)]
  rw [heq]
  exact hk (word64OfBytesLE bs 0)

/-! ## 4. Shared Error Exits (`0x07d4`, `0x07d8`, `0x07e8`, `0x07fc`, `0x20b8`, `0x20bc`) & `0x19f0` -/

/-- Shared error exit `0x07d8..0x07e4 -> 0x286c` (`mov x8, #-1; str x9, [x19, #8];
stp x8, x28, [x19, #0x10]; b 0x286c`). -/
theorem exec_err_07d8 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x07d8#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x9 vecNoneNicheWord rb.x28 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  sym_steps to 0x286c
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) rb.x9 vecNoneNicheWord rb.x28 err
    (add_ofNat_bound hsret (by decide))
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc] at hpack ⊢
  refine reaches_rw_in hpack (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 hsret herr ?_ rfl rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcs _

/-- Shared `.stateDecode` error exit `0x07d4..0x07e4 -> 0x286c` (`mov x9, xzr` + `0x07d8`). -/
theorem exec_err_07d4 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x07d4#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  sym_steps to 0x07d8
  have hwit := spqrErrWitness_stateDecode vecNoneNicheWord rb.x28
  refine jump_join
    (exec_err_07d8 m rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail physNeed slotsNeed
      subSN pa sa hcode hsp0 hsp980 hsret herr ?_ hsp hx19 hpa hsa)
    (by sep_rw [hwit]; sep_frame)
  exact csStatesFrame_step hcs _

/-- Shared error exit `0x07fc..0x0808 -> 0x286c` (`mov x8, #-1; str x21, [x19, #8];
stp x8, x20, [x19, #0x10]; b 0x286c`). -/
theorem exec_err_07fc {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x07fc#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x21 vecNoneNicheWord rb.x20 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  sym_steps to 0x286c
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) rb.x21 vecNoneNicheWord rb.x20 err
    (add_ofNat_bound hsret (by decide))
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc] at hpack ⊢
  refine reaches_rw_in hpack (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 hsret herr ?_ rfl rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcs _

/-- Shared error exit `0x20bc..0x20c4 -> 0x286c` (`mov x8, #-1; str x26, [x19, #8]; b 0x286c`),
where `[sretPtr + 0x10..0x20)` already holds `(w1, w2)`. -/
theorem exec_err_20bc {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w1 w2 : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x20bc#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x10 ∗
        ptsToU64 (sretPtr + 0x10#64) .full w1 ∗
        ptsToU64 (sretPtr + 0x18#64) .full w2 ∗
        ptsToUninit (sretPtr + 0x20#64) 0x380 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x26 w1 w2 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x286c
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) rb.x26 w1 w2 err
    (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc] at hpack ⊢
  refine reaches_rw_in hpack (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 hsret herr ?_ rfl rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcs _

/-- Shared error exit `0x20b8..0x20c4 -> 0x286c` (`stp x24, x27, [x19, #0x10]` + `0x20bc`). -/
theorem exec_err_20b8 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x20b8#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x26 rb.x24 rb.x27 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  sym_steps to 0x20bc
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc]
  refine jump_join
    (exec_err_20bc m rb0 _ pbPtr sretPtr rb.x24 rb.x27 pb err physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcs _

/-- Shared `Ok` pre-epilogue `0x19f0..0x19fc -> 0x26d0` (`ldr x14, [sp, #0xe8]; ldr x10, [sp, #0xd0];
ldr x17, [sp, #0x78]; b 0x26d0`), shared between Arm 1 (`keysSampled`) and Arm 8
(`ekReceivedCt1Sampled`). -/
theorem exec_ok_19f0 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (w78 wd0 we8 : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (R_heap : SepProp)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x27e8 = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hpack :
      (SretWritten sretPtr { rb with x10 := wd0, x14 := we8, x17 := w78 }
        b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_heap) ⊢
        StatesResultOwn (F := F) m.Block sretPtr .full
          (States.from_pb spqrPolyApi (spqrAuthApi F) pb)) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x19f0#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x78 ∗
        ptsToU64 (sp0 + 0x78#64) .full w78 ∗
        ptsToUninit (sp0 + 0x80#64) 0x14 ∗
        ptsToUninit (sp0 + 0x98#64) 0x10 ∗
        ptsToUninit (sp0 + 0xb0#64) 0x0c ∗
        ptsToUninit (sp0 + 0xc8#64) 8 ∗
        ptsToU64 (sp0 + 0xd0#64) .full wd0 ∗
        ptsToUninit (sp0 + 0xe0#64) 8 ∗
        ptsToU64 (sp0 + 0xe8#64) .full we8 ∗
        ptsToUninit (sp0 + 0xf8#64) 8 ∗
        ptsToUninit (sp0 + 0x248#64) 8 ∗
        ptsToUninit (sp0 + 0x358#64) 8 ∗
        ptsToUninit (sp0 + 0x390#64) 0x3e0 ∗
        ptsToUninit (sp0 + 0x798#64) 0x178 ∗
        OkStageOwn sp0 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        R_heap ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]
    have := rb0.sp.isLt; change rb0.sp.toNat - 0x980 + 0x980 ≤ 2 ^ 64; omega
  have h78_bnd : ((rb0.sp - 0x980#64) + 0x78#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hd0_bnd : ((rb0.sp - 0x980#64) + 0xd0#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have he8_bnd : ((rb0.sp - 0x980#64) + 0xe8#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64 } := by cases rb; subst hsp; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x26d0
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x78#64) w78) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xd0#64) wd0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe8#64) we8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x80 0x14 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hc8 : (ptsToUninit ((rb0.sp - 0x980#64) + 0xc8#64) 8 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0xd0#64) 8) =
      ptsToUninit ((rb0.sp - 0x980#64) + 0xc8#64) 0x10 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xc8#64) (m := 8) (n := 8) (by decide),
      BitVec.add_assoc]; rfl
  have he0 : (ptsToUninit ((rb0.sp - 0x980#64) + 0xe0#64) 8 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0xe8#64) 8) =
      ptsToUninit ((rb0.sp - 0x980#64) + 0xe0#64) 0x10 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xe0#64) (m := 8) (n := 8) (by decide),
      BitVec.add_assoc]; rfl
  refine reaches_rw_in (Entails.of_eq hc8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq he0) (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_ok_26d0 deps rb0 _ pbPtr sretPtr pb b94 wa8 bbc wc0 wd8 wf0
      s100 s250 s360 s770 w918 R_heap physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hven hsp0 hsp980 hsret_al hsret hb94 hbbc hs100 hs250 hs360 hs770
      ?_ rfl hx19 hx23 hx25 hx29 hpa hsa ?_)
    (by dsimp only [OkStageGaps]; sep_perm)
  · exact csStatesFrame_step hcsF _
  · exact hpack

end LibsignalBinary.Proofs.Spqr.StatesFromPbEntry
