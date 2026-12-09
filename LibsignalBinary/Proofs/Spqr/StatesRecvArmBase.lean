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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` Shared Prologue, Jump Table, & Epilogues (`StatesRecvArmBase`)

Shared saved-frame ownership, jump-table prologue dispatch (`0x0000..0x0084`), `Ok` epilogue
(`0x2ccc..0x2db0`), and `Err` epilogues (`0x1788..0x1798` and `0x2d84..0x2db0`) for
`statesRecvAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pers_dup ptsTo_append stackBelow_free_uninit
  sepConj_elim_left sepConj_mono sepConj_mono_right
  bupd_intro bupd_mono bupd_frame_l
)
open AtomSep.Pure (readSlice)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error MlKem)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrErrorOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (statesRecvJtAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_toNat sp_sub_add_bnd_al8
  leBytes64_length leBytes128_length leBytes128_word128_exact leBytes128_pair_32
  bs_words1 bs_words4 ptsTo_merge_zero ptsTo_merge_off
  reaches_mat_uninit_focus reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_pair64
  bupd_uninit_join_zero bupd_uninit_join_off pack_err_result
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none checkSubCodeAtom reaches_with_subAtom
)

export LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Saved Frame (`0x1000..0x10a0`) & Epilogue Staging Zone (`0x1b0..0x3a0`) -/

theorem spF_mod16 {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ sp.toNat) :
    (sp - 0x10a0#64).toNat % 16 = 0 := by
  have hsub := sp_sub_toNat (sp := sp) (frame := 0x10a0) hsp_bnd (by decide)
  change (sp - BitVec.ofNat 64 0x10a0).toNat % 16 = 0
  rw [hsub]; omega

/-- Saved callee-saved SIMD (`d8..d15`) and GPR (`x19..x30`) slots (`0xa0` B) at
`[(rb.sp - 0x10a0) + 0x1000 .. rb.sp)`. -/
@[expose] def SavedRegsOwn (rb : MachineRegs) : SepProp :=
  ptsTo ((rb.sp - 0x10a0#64) + 0x1000#64) .full
    (leBytes64 (rb.simd.v15.truncate 64) ++ leBytes64 (rb.simd.v14.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1010#64) .full
    (leBytes64 (rb.simd.v13.truncate 64) ++ leBytes64 (rb.simd.v12.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1020#64) .full
    (leBytes64 (rb.simd.v11.truncate 64) ++ leBytes64 (rb.simd.v10.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1030#64) .full
    (leBytes64 (rb.simd.v9.truncate 64) ++ leBytes64 (rb.simd.v8.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1040#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1050#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1060#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1070#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1080#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1090#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-- Saved callee-saved slots plus `StackBelow (rb.sp - 0x10a0) (stackNeed - 0x10a0)`. -/
@[expose] def FrameSavedOwn (rb : MachineRegs) (stackNeed : Nat) : SepProp :=
  SavedRegsOwn rb ∗ StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0)

/-- Staging stack zone `[spF + 0x1b0 .. spF + 0x3a0)` (`496` B) read by `0x2ccc..0x2d80`. -/
@[expose] def EpilogueStageOwn (spF w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64)
    (b210 b390 : List (BitVec 8)) : SepProp :=
  ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗
  ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
  ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗
  ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
  ptsTo (spF + 0x1d0#64) .full b1d0 ∗
  ptsTo (spF + 0x1e0#64) .full b1e0 ∗
  ptsToU64 (spF + 0x200#64) .full w200 ∗
  ptsToUninit (spF + 0x208#64) 8 ∗
  ptsTo (spF + 0x210#64) .full b210 ∗
  ptsToUninit (spF + 0x388#64) 8 ∗
  ptsTo (spF + 0x390#64) .full b390

theorem epilogueStage_reclaim (spF w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (h1d0 : b1d0.length = 16) (h1e0 : b1e0.length = 32)
    (h210 : b210.length = 376) (h390 : b390.length = 16) :
    EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ⊢
      |==> ptsToUninit (spF + 0x1b0#64) 496 := by
  unfold EpilogueStageOwn
  have h16 := bupd_uninit_join_off spF (o1 := 0x1b0) (o2 := 0x1b8) (n := 16)
    (bupd_uninit_u64 (spF + 0x1b0#64) w1b0) (bupd_uninit_u64 (spF + 0x1b8#64) w1b8)
  have h24 := bupd_uninit_join_off spF (o2 := 0x1c0) (n := 24)
    h16 (bupd_uninit_u64 (spF + 0x1c0#64) w1c0)
  have h32 := bupd_uninit_join_off spF (o2 := 0x1c8) (n := 32)
    h24 (bupd_uninit_u64 (spF + 0x1c8#64) w1c8)
  have h48 := bupd_uninit_join_off spF (o2 := 0x1d0) (n := 48)
    h32 (bupd_uninit_ptsTo (spF + 0x1d0#64) b1d0 h1d0)
  have h80 := bupd_uninit_join_off spF (o2 := 0x1e0) (n := 80)
    h48 (bupd_uninit_ptsTo (spF + 0x1e0#64) b1e0 h1e0)
  have h88 := bupd_uninit_join_off spF (o2 := 0x200) (n := 88)
    h80 (bupd_uninit_u64 (spF + 0x200#64) w200)
  have h96 := bupd_uninit_join_off spF (o2 := 0x208) (n := 96)
    h88 (bupd_intro (ptsToUninit (spF + 0x208#64) 8))
  have h472 := bupd_uninit_join_off spF (o2 := 0x210) (n := 472)
    h96 (bupd_uninit_ptsTo (spF + 0x210#64) b210 h210)
  have h480 := bupd_uninit_join_off spF (o2 := 0x388) (n := 480)
    h472 (bupd_intro (ptsToUninit (spF + 0x388#64) 8))
  have h496 := bupd_uninit_join_off spF (o2 := 0x390) (n := 496)
    h480 (bupd_uninit_ptsTo (spF + 0x390#64) b390 h390)
  exact Entails.trans (by sep_perm) h496

theorem frameSaved_reclaim (rb : MachineRegs) (stackNeed : Nat)
    (hsp : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed) :
    (ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗ FrameSavedOwn rb stackNeed) ⊢
      |==> StackBelow rb.sp stackNeed := by
  let spF := rb.sp - 0x10a0#64
  have s1 := bupd_uninit_join_off spF (o1 := 0x1000) (o2 := 0x1010) (n := 32)
    (bupd_uninit_pair64 (spF + 0x1000#64) (rb.simd.v15.truncate 64) (rb.simd.v14.truncate 64))
    (bupd_uninit_pair64 (spF + 0x1010#64) (rb.simd.v13.truncate 64) (rb.simd.v12.truncate 64))
  have s2 := bupd_uninit_join_off spF (o2 := 0x1020) (n := 48) s1
    (bupd_uninit_pair64 (spF + 0x1020#64) (rb.simd.v11.truncate 64) (rb.simd.v10.truncate 64))
  have s3 := bupd_uninit_join_off spF (o2 := 0x1030) (n := 64) s2
    (bupd_uninit_pair64 (spF + 0x1030#64) (rb.simd.v9.truncate 64) (rb.simd.v8.truncate 64))
  have s4 := bupd_uninit_join_off spF (o2 := 0x1040) (n := 80) s3
    (bupd_uninit_pair64 (spF + 0x1040#64) rb.x29 rb.x30)
  have s5 := bupd_uninit_join_off spF (o2 := 0x1050) (n := 96) s4
    (bupd_uninit_pair64 (spF + 0x1050#64) rb.x28 rb.x27)
  have s6 := bupd_uninit_join_off spF (o2 := 0x1060) (n := 112) s5
    (bupd_uninit_pair64 (spF + 0x1060#64) rb.x26 rb.x25)
  have s7 := bupd_uninit_join_off spF (o2 := 0x1070) (n := 128) s6
    (bupd_uninit_pair64 (spF + 0x1070#64) rb.x24 rb.x23)
  have s8 := bupd_uninit_join_off spF (o2 := 0x1080) (n := 144) s7
    (bupd_uninit_pair64 (spF + 0x1080#64) rb.x22 rb.x21)
  have s9 := bupd_uninit_join_off spF (o2 := 0x1090) (n := 160) s8
    (bupd_uninit_pair64 (spF + 0x1090#64) rb.x20 rb.x19)
  have sAll := bupd_uninit_join_zero spF (n := 0x10a0)
    (bupd_intro (ptsToUninit spF 0x1000)) s9
  have hall : (ptsToUninit spF 0x1000 ∗ FrameSavedOwn rb stackNeed) ⊢
      |==> (StackBelow spF (stackNeed - 0x10a0) ∗ ptsToUninit spF 0x10a0) := by
    unfold FrameSavedOwn SavedRegsOwn; dsimp only [spF] at sAll ⊢
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_right (StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0)) sAll)
        (bupd_frame_l (StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0))
          (ptsToUninit (rb.sp - 0x10a0#64) 0x10a0)))
  refine Entails.trans hall (bupd_mono (Entails.of_eq ?_))
  change (StackBelow (rb.sp - BitVec.ofNat 64 0x10a0) (stackNeed - 0x10a0) ∗
    ptsToUninit (rb.sp - BitVec.ofNat 64 0x10a0) 0x10a0) = StackBelow rb.sp stackNeed
  rw [stackBelow_free_uninit hsp, Nat.sub_add_cancel hstk]

/-! ## 2. Prologue Jump-Table Dispatch (`0x0000..0x0084`) -/

private theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

theorem reaches_with_jt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded statesRecvAtom pl) →
      (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc
        (state ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) post) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr statesRecvJtAtom.id).toNat % Nat.max statesRecvJtAtom.align 1 = 0 ∧
      (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hjt (roDataAtomLoaded_bounds statesRecvJtAtom pl))
        (Entails.trans hjt (roData_ptsTo_full (atom := statesRecvJtAtom))))
  have hpre : state ⊢
      (⌜(pl.atomAddr statesRecvJtAtom.id).toNat % Nat.max statesRecvJtAtom.align 1 = 0 ∧
        (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  have hlen : statesRecvJtAtom.bytes.length = statesRecvJtAtom.size := rfl
  exact hk hsub (Entails.trans hsub hcode) (by omega)

private theorem jt_off_0 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 0 2) 0) <<< 2 = 0x0088#64 := by decide
private theorem jt_off_1 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 2 2) 0) <<< 2 = 0x053c#64 := by decide
private theorem jt_off_2 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 4 2) 0) <<< 2 = 0x02ac#64 := by decide
private theorem jt_off_3 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 6 2) 0) <<< 2 = 0x0388#64 := by decide
private theorem jt_off_4 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 8 2) 0) <<< 2 = 0x0118#64 := by decide
private theorem jt_off_5 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 10 2) 0) <<< 2 = 0x05f0#64 := by decide
private theorem jt_off_6 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 12 2) 0) <<< 2 = 0x0674#64 := by decide
private theorem jt_off_7 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 14 2) 0) <<< 2 = 0x0424#64 := by decide
private theorem jt_off_8 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 16 2) 0) <<< 2 = 0x0964#64 := by decide
private theorem jt_off_9 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 18 2) 0) <<< 2 = 0x01e8#64 := by decide
private theorem jt_off_10 : 0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 20 2) 0) <<< 2 = 0x06f8#64 := by decide

/-- Valid `(tagWord, branchEntryOff)` pairs dispatched by the 11-way jump table of `States::recv`. -/
@[expose] def ValidRecvTagEntry (tagWord entryOff : BitVec 64) : Prop :=
  (tagWord = 0#64 ∧ entryOff = 0x0424#64) ∨ (tagWord = 1#64 ∧ entryOff = 0x0424#64) ∨
  (tagWord = 2#64 ∧ entryOff = 0x0088#64) ∨ (tagWord = 3#64 ∧ entryOff = 0x053c#64) ∨
  (tagWord = 4#64 ∧ entryOff = 0x02ac#64) ∨ (tagWord = 5#64 ∧ entryOff = 0x0388#64) ∨
  (tagWord = 6#64 ∧ entryOff = 0x0118#64) ∨ (tagWord = 7#64 ∧ entryOff = 0x05f0#64) ∨
  (tagWord = 8#64 ∧ entryOff = 0x0674#64) ∨ (tagWord = 10#64 ∧ entryOff = 0x0964#64) ∨
  (tagWord = 11#64 ∧ entryOff = 0x01e8#64) ∨ (tagWord = 12#64 ∧ entryOff = 0x06f8#64)

private theorem prologue_save_0x34 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackNeed : Nat) {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstk : 0x10a0 ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hk : 0x10a0 ≤ rb.sp.toNat →
      Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x34#64)
        (ctx ∗ regsOwn { rb with x29 := (rb.sp - 0x10a0#64) + 0x1040#64, sp := rb.sp - 0x10a0#64 } ∗
         ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64) ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 8#64) 4088 ∗
         FrameSavedOwn rb stackNeed ∗ rest) post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ rest) post := by
  sym_stack_alloc 0x10a0
  sym_steps 6
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 7
  have hspF_sp : rb.sp - 160#64 - 4096#64 = rb.sp - 0x10a0#64 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hspF_x29 : (rb.sp - 160#64) + 64#64 = (rb.sp - 0x10a0#64) + 0x1040#64 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hspF_s0 : rb.sp - 160#64 = (rb.sp - 0x10a0#64) + 0x1000#64 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hspF_sp, hspF_x29]
  try rw [hspF_s0]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ← AtomSep.SimdRegs.eta_eq rb.simd]
  refine Reaches.mono_pre ?_ (hk hsp_bound)
  unfold FrameSavedOwn SavedRegsOwn; sep_perm

private theorem prologue_to_0x70 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackNeed : Nat) (tagWord : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstk : 0x10a0 ≤ stackNeed)
    (_hself_bnd : rb.x1.toNat + 0x3a0 ≤ 2 ^ 64) (_hself_al : rb.x1.toNat % 8 = 0)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl)
    (hk :
      let spF := rb.sp - 0x10a0#64
      ∀ (spill424 : List (BitVec 8)) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
        (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8)),
        spill424.length = 424 → b1d0.length = 16 → b1e0.length = 32 →
        b210.length = 376 → b390.length = 16 → 0x10a0 ≤ rb.sp.toNat →
        (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.bytes.length ≤ 2 ^ 64 →
        Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x70#64)
          (ctx ∗
           regsOwn
             { rb with
               x8 := if decide (1#64 < tagWord) = true then tagWord - 2#64 else 7#64,
               x9 := pl.atomAddr statesRecvJtAtom.id,
               x10 := pl.atomAddr statesRecvAtom.id + 0x88#64,
               x12 := rb.x0 + 0x108#64, x21 := tagWord,
               x22 := spF + 0x710#64, x24 := spF + 0xee0#64, x25 := spF + 0x3a0#64,
               x26 := spF + 0x818#64, x27 := spF + 0xa90#64,
               x28 := rb.x1 + 0x108#64, x29 := spF + 0x1040#64, sp := spF,
               pstate := AtomSep.subPState tagWord 1#64 } ∗
           ptsTo spF .full (leBytes64 0#64 ++ spill424) ∗
           EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
           ptsToUninit (spF + 0x3a0#64) 0x370 ∗
           ptsToUninit (spF + 0x710#64) 0x380 ∗
           ptsToUninit (spF + 0xa90#64) 0x570 ∗
           FrameSavedOwn rb stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest ∗
           ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes)
          post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest)
      post := by
  refine prologue_save_0x34 rb stackNeed hsp hstk hcode fun hsp_bound => ?_
  refine reaches_with_jt (by sep_rw [Entails.of_eq (pers_dup ctx)]; sep_perm)
    hcode hjt fun hsub hcode' hjtBd => ?_
  let spF := rb.sp - 0x10a0#64
  refine reaches_split_uninit_focus (spF + 8#64) 424 3664 ?_
  refine reaches_split_uninit_focus ((spF + 8#64) + 424#64) 496 3168 ?_
  refine reaches_split_uninit_focus (((spF + 8#64) + 424#64) + 496#64) 880 2288 ?_
  refine reaches_split_uninit_focus ((((spF + 8#64) + 424#64) + 496#64) + 880#64) 896 1392 ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 432#64) 32 464 ?_
  refine reaches_split_uninit_focus ((spF + 432#64) + 32#64) 16 448 ?_
  refine reaches_split_uninit_focus (((spF + 432#64) + 32#64) + 16#64) 32 416 ?_
  refine reaches_split_uninit_focus ((((spF + 432#64) + 32#64) + 16#64) + 32#64) 8 408 ?_
  refine reaches_split_uninit_focus (((((spF + 432#64) + 32#64) + 16#64) + 32#64) + 8#64) 8 400 ?_
  refine reaches_split_uninit_focus ((((((spF + 432#64) + 32#64) + 16#64) + 32#64) + 8#64) + 8#64) 376 24 ?_
  refine reaches_split_uninit_focus (((((((spF + 432#64) + 32#64) + 16#64) + 32#64) + 8#64) + 8#64) + 376#64) 8 16 ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 8#64) 424 fun spill424 hsp424 => ?_
  sep_rw [Entails.of_eq (ptsTo_merge_zero spF 8 (leBytes64 0#64) spill424 rfl (by simp [hsp424]))]
  refine reaches_mat_uninit_focus (spF + 432#64) 32 fun bs32 hbs32 => ?_
  rcases bs_words4 hbs32 with ⟨w1b0, w1b8, w1c0, w1c8, rfl⟩
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 464#64) 16 fun b1d0 hb1d0 => ?_
  refine reaches_mat_uninit_focus (spF + 480#64) 32 fun b1e0 hb1e0 => ?_
  refine reaches_mat_uninit_focus (spF + 512#64) 8 fun bs8 hbs8 => ?_
  rcases bs_words1 hbs8 with ⟨w200, rfl⟩
  refine reaches_mat_uninit_focus (spF + 528#64) 376 fun b210 hb210 => ?_
  refine reaches_mat_uninit_focus (spF + 912#64) 16 fun b390 hb390 => ?_
  sym_steps 15
  have hz7 : BitVec.zeroExtend 64 (BitVec.truncate 32 7#64) = 7#64 := rfl
  simp only [hz7, ← AtomSep.SimdRegs.eta_eq rb.simd]
  refine Reaches.mono_pre ?_
    (hk spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
      hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound hjtBd)
  unfold EpilogueStageOwn; dsimp only [spF, statesRecvJtAtom]; sep_perm

/-- Shared prologue + jump-table dispatch (`0x0000..0x0084`) for all 11 `States::recv` arms. -/
theorem prologue_dispatch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackNeed : Nat) (tagWord entryOff : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstk : 0x10a0 ≤ stackNeed)
    (hself_bnd : rb.x1.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : rb.x1.toNat % 8 = 0)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl)
    (htag : ValidRecvTagEntry tagWord entryOff)
    (hk :
      let spF := rb.sp - 0x10a0#64
      ∀ (w8 w9 w10 w11 : BitVec 64) (ps0 : PState) (spill424 : List (BitVec 8))
        (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
        (w200 : BitVec 64) (b210 b390 : List (BitVec 8)),
        spill424.length = 424 → b1d0.length = 16 → b1e0.length = 32 →
        b210.length = 376 → b390.length = 16 → 0x10a0 ≤ rb.sp.toNat →
        Reaches onExit (pl.atomAddr statesRecvAtom.id + entryOff)
          (ctx ∗
           regsOwn
             { rb with
               x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := rb.x0 + 0x108#64,
               x19 := rb.x0, x20 := spF + 0x4a8#64, x21 := tagWord, x22 := spF + 0x710#64,
               x23 := rb.x2, x24 := spF + 0xee0#64, x25 := spF + 0x3a0#64,
               x26 := spF + 0x818#64, x27 := spF + 0xa90#64, x28 := rb.x1 + 0x108#64,
               x29 := spF + 0x1040#64, sp := spF, pstate := ps0 } ∗
           ptsTo spF .full (leBytes64 0#64 ++ spill424) ∗
           EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
           ptsToUninit (spF + 0x3a0#64) 0x370 ∗
           ptsToUninit (spF + 0x710#64) 0x380 ∗
           ptsToUninit (spF + 0xa90#64) 0x570 ∗
           FrameSavedOwn rb stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest)
          post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest)
      post := by
  refine prologue_to_0x70 rb stackNeed tagWord hsp hstk hself_bnd hself_al hcode hjt
    fun spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
      hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound hjtBd => ?_
  have hcode' : (ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) ⊢
      CodeAtomLoaded statesRecvAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  rcases htag with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sym_steps
    simp only [BitVec.add_assoc,
      jt_off_0, jt_off_1, jt_off_2, jt_off_3, jt_off_4, jt_off_5,
      jt_off_6, jt_off_7, jt_off_8, jt_off_9, jt_off_10, ← AtomSep.SimdRegs.eta_eq rb.simd]
    exact Reaches.mono_pre (by sep_cancel)
      (hk _ _ _ _ _ spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound)

/-! ## 3. Shared `ret`, `Err`, & `Ok` Epilogues (`0x2d84..0x2db0`, `0x1788..0x1798`, `0x2ccc..0x2db0`) -/

/-- `232`-byte (`58`-instruction) sub-atom covering `0x2ccc..0x2db4` of `statesRecvAtom`. -/
@[expose] def statesRecvEpilogueSubAtom : AtomSep.ObjLink.CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2ccc }, align := 4
    bytes := [
      0xe9#8, 0x23#8, 0x5c#8, 0xa9#8, 0x60#8, 0x02#8, 0x08#8, 0x91#8, 0xe0#8, 0xe7#8, 0xc0#8, 0x3d#8, 0x62#8, 0xfe#8, 0x00#8, 0xf9#8, 0xe1#8, 0x43#8, 0x08#8, 0x91#8, 0x68#8, 0x3a#8, 0x01#8, 0xa9#8,
      0xe8#8, 0x2b#8, 0x5b#8, 0xa9#8, 0x02#8, 0x2f#8, 0x80#8, 0x52#8, 0x75#8, 0x3e#8, 0x00#8, 0xa9#8, 0x6a#8, 0x2a#8, 0x00#8, 0xf9#8, 0x71#8, 0x12#8, 0x00#8, 0xf9#8, 0x69#8, 0xa2#8, 0x1c#8, 0xa9#8,
      0x68#8, 0xa2#8, 0x07#8, 0x91#8, 0x69#8, 0x82#8, 0x82#8, 0x3c#8, 0x70#8, 0x1e#8, 0x00#8, 0xf9#8, 0x6a#8, 0x12#8, 0x80#8, 0x3d#8, 0x6b#8, 0x82#8, 0x85#8, 0x3c#8, 0x72#8, 0x36#8, 0x00#8, 0xf9#8,
      0x6c#8, 0x1e#8, 0x80#8, 0x3d#8, 0x7a#8, 0x42#8, 0x00#8, 0xf9#8, 0x6d#8, 0x82#8, 0x88#8, 0x3c#8, 0x6e#8, 0x82#8, 0x89#8, 0x3c#8, 0x6f#8, 0x82#8, 0x8a#8, 0x3c#8, 0x68#8, 0x82#8, 0x8b#8, 0x3c#8,
      0x74#8, 0x82#8, 0x8c#8, 0x3c#8, 0x75#8, 0x82#8, 0x8d#8, 0x3c#8, 0x76#8, 0x82#8, 0x8e#8, 0x3c#8, 0x77#8, 0x82#8, 0x8f#8, 0x3c#8, 0x9a#8, 0x41#8, 0x00#8, 0xad#8, 0x9b#8, 0x45#8, 0x01#8, 0xad#8,
      0x9c#8, 0x49#8, 0x02#8, 0xad#8, 0x9d#8, 0x4d#8, 0x03#8, 0xad#8, 0x9e#8, 0x09#8, 0x04#8, 0xad#8, 0x9f#8, 0x0d#8, 0x05#8, 0xad#8, 0x7c#8, 0xd2#8, 0x1d#8, 0xa9#8, 0x00#8, 0x01#8, 0x80#8, 0x3d#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x07#8, 0x4f#8, 0xad#8, 0x68#8, 0xe2#8, 0x0d#8, 0x91#8, 0xe9#8, 0x03#8, 0x41#8, 0xf9#8, 0x76#8, 0xd2#8, 0x01#8, 0xf9#8, 0x74#8, 0xd6#8, 0x01#8, 0xf9#8,
      0x00#8, 0x05#8, 0x00#8, 0xad#8, 0xe0#8, 0x77#8, 0xc0#8, 0x3d#8, 0x69#8, 0xce#8, 0x01#8, 0xf9#8, 0x60#8, 0xee#8, 0x80#8, 0x3d#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x49#8, 0xa9#8,
      0xf6#8, 0x57#8, 0x48#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x47#8, 0xa9#8, 0xfa#8, 0x67#8, 0x46#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x45#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x44#8, 0xa9#8, 0xe9#8, 0x23#8, 0x43#8, 0x6d#8,
      0xeb#8, 0x2b#8, 0x42#8, 0x6d#8, 0xed#8, 0x33#8, 0x41#8, 0x6d#8, 0xef#8, 0x3b#8, 0xca#8, 0x6c#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8 ]
    relocs := [{ offset := 0x90, kind := .call26, target := .sym Defs.extMemcpySym false, addend := 0 }] }

set_option maxRecDepth 80000 in
private theorem statesRecvEpilogueSubAtom_ok :
    checkSubCodeAtom statesRecvAtom statesRecvEpilogueSubAtom 0x2ccc = true := by decide

/-- Shared frame-pop + `ret` epilogue at `0x2d84..0x2db0`. -/
theorem states_recv_ret_0x2d84 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx postOut : SepProp} [SepPersistent ctx]
    (rb r : MachineRegs) (stackNeed : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hrsp : r.sp = rb.sp - 0x10a0#64)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2d84#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
       FrameSavedOwn rb stackNeed ∗ postOut)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  refine reaches_with_subAtom statesRecvAtom statesRecvEpilogueSubAtom 0x2ccc 0xb8 hcode rfl
    statesRecvEpilogueSubAtom_ok fun hsub _ _ => ?_
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hal_saved : ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 8 = 0 ∧
      ((rb.sp - 0x10a0#64) + 0x1000#64).toNat + 0xa0 ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 16 = 0 := by
    have hb := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x1000) (sz := 0xa0)
      (by decide) (by decide) (by decide) (by decide)
    have hsub_sp := sp_sub_toNat (sp := rb.sp) (frame := 0x10a0) hsp_bnd (by decide)
    have h4096 : (0x1000#64 : BitVec 64).toNat = 4096 := rfl
    have hlt : (rb.sp - 0x10a0#64).toNat + 4096 < 2 ^ 64 := by
      rw [hsub_sp]; have := rb.sp.isLt; omega
    have hadd16 : ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt hlt, hsub_sp]; omega
    exact ⟨hb.2, hb.1, hadd16⟩
  have hr : r = { r with sp := rb.sp - 0x10a0#64 } := by cases r; simp at hrsp; simp [hrsp]
  rw [hr]
  unfold FrameSavedOwn SavedRegsOwn
  sym_steps 12
  refine reaches_bupd_focus (frameSaved_reclaim rb stackNeed hsp_bnd hstk) ?_
    (hperm := by unfold FrameSavedOwn SavedRegsOwn; sep_frame; exact Entails.rfl)
  sym_ret

/-- Spatial-focus wrapper around `states_recv_ret_0x2d84` that infers `r` from `regsOwn r` in `P`. -/
theorem states_recv_apply_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P postOut : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hperm : P ⊢ ctx ∗ regsOwn r ∗ ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
      FrameSavedOwn rb stackNeed ∗ postOut)
    (hrsp : r.sp = rb.sp - 0x10a0#64) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2d84#64) P
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) :=
  Reaches.mono_pre hperm (states_recv_ret_0x2d84 rb r stackNeed hsp16 hsp_bnd hstk hrsp hcode)

/-- Shared `Err` epilogue at `0x1788..0x1798 -> 0x2d84..0x2db0`. -/
theorem states_recv_err_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx postRest : SepProp} [SepPersistent ctx] {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (rb r : MachineRegs) (stackNeed : Nat)
    (outPtr w1c8 : BitVec 64) (err : Error) (Herr : SepProp)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hrsp : r.sp = rb.sp - 0x10a0#64)
    (hx19 : r.x19 = outPtr) (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (herr_rec : (ptsTo (outPtr + 8#64) .full
        (leBytes64 r.x15 ++ (leBytes64 w1c8 ++ leBytes64 r.x14)) ∗ Herr) ⊢
      SpqrErrorOwn (outPtr + 8#64) .full err) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1788#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
       ptsToUninit spF 0x1c8 ∗ ptsToUninit (spF + 0x1d0#64) 0xe30 ∗
       FrameSavedOwn rb stackNeed ∗ Herr ∗ postRest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (StatesRecvResultOwn (F := F) block outPtr .full (.error (.err err)) ∗ postRest)) := by
  dsimp only
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have h1c8 := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x1c8) (sz := 8)
    (by decide) (by decide) (by decide) (by decide)
  refine reaches_split_uninit_focus outPtr 32 928 ?_
  refine reaches_mat_uninit_focus (outPtr + 32#64) 928 fun tail928 ht928 => ?_
  have hr : r = { r with sp := rb.sp - 0x10a0#64, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx19 ⊢; subst hrsp; subst hx19; rfl
  rw [hr]
  sym_steps 5
  have hsplit0 := ptsTo_merge_zero outPtr 8 (leBytes64 (-1#64)) (leBytes64 r.x15) rfl
    (by simp only [leBytes64_length]; decide)
  sep_rw [Entails.of_eq hsplit0.symm]
  have hm1 := ptsTo_merge_off outPtr 8 16 (leBytes64 r.x15) (leBytes64 w1c8 ++ leBytes64 r.x14) rfl
    (by simp only [List.length_append, leBytes64_length]; decide)
  sep_rw [Entails.of_eq hm1]
  have hpack : (ptsTo outPtr .full (leBytes64 (-1#64)) ∗
      (ptsTo (outPtr + 8#64) .full (leBytes64 r.x15 ++ (leBytes64 w1c8 ++ leBytes64 r.x14)) ∗ Herr) ∗
      ptsTo (outPtr + 32#64) .full tail928) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full (.error (.err err)) :=
    Entails.trans (sepConj_mono Entails.rfl (sepConj_mono herr_rec Entails.rfl))
      (Entails.trans (by sep_perm) (pack_err_result block outPtr err tail928 hout_bnd ht928))
  let spF := rb.sp - 0x10a0#64
  have hstk_reclaim : (ptsToUninit spF 0x1c8 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      ptsToUninit (spF + 0x1d0#64) 0xe30) ⊢ |==> ptsToUninit spF 0x1000 := by
    have hb := bupd_uninit_join_off spF (o1 := 0x1c8) (o2 := 0x1d0) (n1 := 8) (n2 := 0xe30) (n := 0xe38)
      (bupd_uninit_u64 (spF + 0x1c8#64) w1c8) (bupd_intro (ptsToUninit (spF + 0x1d0#64) 0xe30))
    exact bupd_uninit_join_zero spF (n1 := 0x1c8) (n2 := 0xe38) (n := 0x1000)
      (bupd_intro (ptsToUninit spF 0x1c8)) hb
  refine reaches_bupd_focus hstk_reclaim ?_
  exact states_recv_apply_ret rb stackNeed hsp16 hsp_bnd hstk hcode
    (postOut := StatesRecvResultOwn (F := F) block outPtr .full (.error (.err err)) ∗ postRest)
    (by sep_rw [hpack]; sep_frame) rfl

/-- Complete `928`-byte (`0x3a0` B) state image assembled at `outPtr` by `0x2ccc..0x2d80`
(right-associated `++` chain matching the merged `ptsTo` sequence). -/
@[expose] def epilogueStateBytes (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) : List (BitVec 8) :=
  (leBytes64 r.x21 ++ leBytes64 r.x15) ++
  ((leBytes64 w1c8 ++ leBytes64 r.x14) ++
  (leBytes64 r.x17 ++ (leBytes128 r.simd.v9 ++ (leBytes64 r.x16 ++ (leBytes128 r.simd.v10 ++
  (leBytes64 w1b8 ++ (leBytes128 r.simd.v11 ++ (leBytes64 r.x18 ++ (leBytes128 r.simd.v12 ++
  (leBytes64 r.x26 ++ (leBytes128 r.simd.v13 ++ (leBytes128 r.simd.v14 ++ (leBytes128 r.simd.v15 ++
  (leBytes128 r.simd.v8 ++ (leBytes128 r.simd.v20 ++ (leBytes128 r.simd.v21 ++ (leBytes128 r.simd.v22 ++
  (leBytes128 r.simd.v23 ++ ((leBytes128 r.simd.v26 ++ leBytes128 r.simd.v16) ++
  ((leBytes128 r.simd.v27 ++ leBytes128 r.simd.v17) ++
  ((leBytes128 r.simd.v28 ++ leBytes128 r.simd.v18) ++
  ((leBytes128 r.simd.v29 ++ leBytes128 r.simd.v19) ++
  ((leBytes128 r.simd.v30 ++ leBytes128 r.simd.v2) ++
  ((leBytes128 r.simd.v31 ++ leBytes128 r.simd.v3) ++
  ((leBytes64 w1c0 ++ leBytes64 w1b0) ++
  ((leBytes64 r.x28 ++ leBytes64 r.x20) ++
  (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200))))))))))))))))))))))))))))))

theorem epilogueStateBytes_length (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (h1e0 : b1e0.length = 32) (h210 : b210.length = 376) (h390 : b390.length = 16) :
    List.length (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390) = 928 := by
  unfold epilogueStateBytes
  simp only [List.length_append, leBytes64_length, leBytes128_length, h1e0, h210, h390, Nat.reduceAdd]

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem merge_z {base : BitVec 64} {n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo base .full b1 ∗ ptsTo (base + BitVec.ofNat 64 n1) .full acc) =
      ptsTo base .full (b1 ++ acc) :=
  ptsTo_merge_zero base n1 b1 acc hb1 (by omega)

private theorem pair64_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

private theorem epilogue_merge_hi (outPtr : BitVec 64) (r : MachineRegs)
    (w1b0 w1c0 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (h1e0 : b1e0.length = 32) (h210 : b210.length = 376) (h390 : b390.length = 16) :
    let hiBytes :=
      (leBytes128 r.simd.v26 ++ leBytes128 r.simd.v16) ++
      ((leBytes128 r.simd.v27 ++ leBytes128 r.simd.v17) ++
      ((leBytes128 r.simd.v28 ++ leBytes128 r.simd.v18) ++
      ((leBytes128 r.simd.v29 ++ leBytes128 r.simd.v19) ++
      ((leBytes128 r.simd.v30 ++ leBytes128 r.simd.v2) ++
      ((leBytes128 r.simd.v31 ++ leBytes128 r.simd.v3) ++
      ((leBytes64 w1c0 ++ leBytes64 w1b0) ++
      ((leBytes64 r.x28 ++ leBytes64 r.x20) ++
      (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))))))))
    (ptsTo (outPtr + 0x108#64) .full (leBytes128 r.simd.v26 ++ leBytes128 r.simd.v16) ∗
     ptsTo (outPtr + 0x128#64) .full (leBytes128 r.simd.v27 ++ leBytes128 r.simd.v17) ∗
     ptsTo (outPtr + 0x148#64) .full (leBytes128 r.simd.v28 ++ leBytes128 r.simd.v18) ∗
     ptsTo (outPtr + 0x168#64) .full (leBytes128 r.simd.v29 ++ leBytes128 r.simd.v19) ∗
     ptsTo (outPtr + 0x188#64) .full (leBytes128 r.simd.v30 ++ leBytes128 r.simd.v2) ∗
     ptsTo (outPtr + 0x1a8#64) .full (leBytes128 r.simd.v31 ++ leBytes128 r.simd.v3) ∗
     ptsTo (outPtr + 0x1c8#64) .full (leBytes64 w1c0 ++ leBytes64 w1b0) ∗
     ptsTo (outPtr + 0x1d8#64) .full (leBytes64 r.x28 ++ leBytes64 r.x20) ∗
     ptsTo (outPtr + 0x1e8#64) .full b390 ∗
     ptsTo (outPtr + 0x1f8#64) .full (leBytes64 r.x2) ∗
     ptsTo (outPtr + 0x200#64) .full b210 ∗
     ptsTo (outPtr + 0x378#64) .full b1e0 ∗
     ptsTo (outPtr + 0x398#64) .full (leBytes64 w200)) =
      ptsTo (outPtr + 0x108#64) .full hiBytes ∧
    hiBytes.length = 664 := by
  dsimp only
  rcases merge_r (base := outPtr) (o1 := 0x378) (o2 := 0x398) h1e0 (leBytes64_length w200) with ⟨e1, l1⟩
  rcases merge_r (base := outPtr) (o1 := 0x200) (o2 := 0x378) h210 l1 with ⟨e2, l2⟩
  rcases merge_r (base := outPtr) (o1 := 0x1f8) (o2 := 0x200) (leBytes64_length r.x2) l2 with ⟨e3, l3⟩
  rcases merge_r (base := outPtr) (o1 := 0x1e8) (o2 := 0x1f8) h390 l3 with ⟨e4, l4⟩
  rcases merge_r (base := outPtr) (o1 := 0x1d8) (o2 := 0x1e8) (pair64_len r.x28 r.x20) l4 with ⟨e5, l5⟩
  rcases merge_r (base := outPtr) (o1 := 0x1c8) (o2 := 0x1d8) (pair64_len w1c0 w1b0) l5 with ⟨e6, l6⟩
  rcases merge_r (base := outPtr) (o1 := 0x1a8) (o2 := 0x1c8) (pair128_len r.simd.v31 r.simd.v3) l6 with ⟨e7, l7⟩
  rcases merge_r (base := outPtr) (o1 := 0x188) (o2 := 0x1a8) (pair128_len r.simd.v30 r.simd.v2) l7 with ⟨e8, l8⟩
  rcases merge_r (base := outPtr) (o1 := 0x168) (o2 := 0x188) (pair128_len r.simd.v29 r.simd.v19) l8 with ⟨e9, l9⟩
  rcases merge_r (base := outPtr) (o1 := 0x148) (o2 := 0x168) (pair128_len r.simd.v28 r.simd.v18) l9 with ⟨e10, l10⟩
  rcases merge_r (base := outPtr) (o1 := 0x128) (o2 := 0x148) (pair128_len r.simd.v27 r.simd.v17) l10 with ⟨e11, l11⟩
  rcases merge_r (base := outPtr) (o1 := 0x108) (o2 := 0x128) (pair128_len r.simd.v26 r.simd.v16) l11 with ⟨e12, l12⟩
  refine ⟨?_, l12⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

private abbrev epilogueRawStateOwn (outPtr : BitVec 64) (r : MachineRegs)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) : SepProp :=
  ptsTo outPtr .full (leBytes64 r.x21 ++ leBytes64 r.x15) ∗
  ptsTo (outPtr + 0x10#64) .full (leBytes64 w1c8 ++ leBytes64 r.x14) ∗
  ptsTo (outPtr + 0x20#64) .full (leBytes64 r.x17) ∗ ptsTo (outPtr + 0x28#64) .full (leBytes128 r.simd.v9) ∗
  ptsTo (outPtr + 0x38#64) .full (leBytes64 r.x16) ∗ ptsTo (outPtr + 0x40#64) .full (leBytes128 r.simd.v10) ∗
  ptsTo (outPtr + 0x50#64) .full (leBytes64 w1b8) ∗ ptsTo (outPtr + 0x58#64) .full (leBytes128 r.simd.v11) ∗
  ptsTo (outPtr + 0x68#64) .full (leBytes64 r.x18) ∗ ptsTo (outPtr + 0x70#64) .full (leBytes128 r.simd.v12) ∗
  ptsTo (outPtr + 0x80#64) .full (leBytes64 r.x26) ∗ ptsTo (outPtr + 0x88#64) .full (leBytes128 r.simd.v13) ∗
  ptsTo (outPtr + 0x98#64) .full (leBytes128 r.simd.v14) ∗ ptsTo (outPtr + 0xa8#64) .full (leBytes128 r.simd.v15) ∗
  ptsTo (outPtr + 0xb8#64) .full (leBytes128 r.simd.v8) ∗ ptsTo (outPtr + 0xc8#64) .full (leBytes128 r.simd.v20) ∗
  ptsTo (outPtr + 0xd8#64) .full (leBytes128 r.simd.v21) ∗ ptsTo (outPtr + 0xe8#64) .full (leBytes128 r.simd.v22) ∗
  ptsTo (outPtr + 0xf8#64) .full (leBytes128 r.simd.v23) ∗
  ptsTo (outPtr + 0x108#64) .full (leBytes128 r.simd.v26 ++ leBytes128 r.simd.v16) ∗
  ptsTo (outPtr + 0x128#64) .full (leBytes128 r.simd.v27 ++ leBytes128 r.simd.v17) ∗
  ptsTo (outPtr + 0x148#64) .full (leBytes128 r.simd.v28 ++ leBytes128 r.simd.v18) ∗
  ptsTo (outPtr + 0x168#64) .full (leBytes128 r.simd.v29 ++ leBytes128 r.simd.v19) ∗
  ptsTo (outPtr + 0x188#64) .full (leBytes128 r.simd.v30 ++ leBytes128 r.simd.v2) ∗
  ptsTo (outPtr + 0x1a8#64) .full (leBytes128 r.simd.v31 ++ leBytes128 r.simd.v3) ∗
  ptsTo (outPtr + 0x1c8#64) .full (leBytes64 w1c0 ++ leBytes64 w1b0) ∗
  ptsTo (outPtr + 0x1d8#64) .full (leBytes64 r.x28 ++ leBytes64 r.x20) ∗
  ptsTo (outPtr + 0x1e8#64) .full b390 ∗ ptsTo (outPtr + 0x1f8#64) .full (leBytes64 r.x2) ∗
  ptsTo (outPtr + 0x200#64) .full b210 ∗ ptsTo (outPtr + 0x378#64) .full b1e0 ∗
  ptsTo (outPtr + 0x398#64) .full (leBytes64 w200)

/-- O(1)-per-slot right-to-left merge of the `ptsTo` writes at `[outPtr .. outPtr + 0x3a0)`. -/
private theorem epilogue_merge_state (outPtr : BitVec 64) (r : MachineRegs)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (h1e0 : b1e0.length = 32) (h210 : b210.length = 376) (h390 : b390.length = 16) :
    epilogueRawStateOwn outPtr r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
      ptsTo outPtr .full (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390) := by
  dsimp only [epilogueRawStateOwn]
  rcases epilogue_merge_hi outPtr r w1b0 w1c0 b1e0 w200 b210 b390 h1e0 h210 h390 with ⟨ehi, l12⟩
  rw [ehi]
  rcases merge_r (base := outPtr) (o1 := 0x0f8) (o2 := 0x108) (leBytes128_length r.simd.v23) l12 with ⟨e13, l13⟩
  rcases merge_r (base := outPtr) (o1 := 0x0e8) (o2 := 0x0f8) (leBytes128_length r.simd.v22) l13 with ⟨e14, l14⟩
  rcases merge_r (base := outPtr) (o1 := 0x0d8) (o2 := 0x0e8) (leBytes128_length r.simd.v21) l14 with ⟨e15, l15⟩
  rcases merge_r (base := outPtr) (o1 := 0x0c8) (o2 := 0x0d8) (leBytes128_length r.simd.v20) l15 with ⟨e16, l16⟩
  rcases merge_r (base := outPtr) (o1 := 0x0b8) (o2 := 0x0c8) (leBytes128_length r.simd.v8) l16 with ⟨e17, l17⟩
  rcases merge_r (base := outPtr) (o1 := 0x0a8) (o2 := 0x0b8) (leBytes128_length r.simd.v15) l17 with ⟨e18, l18⟩
  rcases merge_r (base := outPtr) (o1 := 0x098) (o2 := 0x0a8) (leBytes128_length r.simd.v14) l18 with ⟨e19, l19⟩
  rcases merge_r (base := outPtr) (o1 := 0x088) (o2 := 0x098) (leBytes128_length r.simd.v13) l19 with ⟨e20, l20⟩
  rcases merge_r (base := outPtr) (o1 := 0x080) (o2 := 0x088) (leBytes64_length r.x26) l20 with ⟨e21, l21⟩
  rcases merge_r (base := outPtr) (o1 := 0x070) (o2 := 0x080) (leBytes128_length r.simd.v12) l21 with ⟨e22, l22⟩
  rcases merge_r (base := outPtr) (o1 := 0x068) (o2 := 0x070) (leBytes64_length r.x18) l22 with ⟨e23, l23⟩
  rcases merge_r (base := outPtr) (o1 := 0x058) (o2 := 0x068) (leBytes128_length r.simd.v11) l23 with ⟨e24, l24⟩
  rcases merge_r (base := outPtr) (o1 := 0x050) (o2 := 0x058) (leBytes64_length w1b8) l24 with ⟨e25, l25⟩
  rcases merge_r (base := outPtr) (o1 := 0x040) (o2 := 0x050) (leBytes128_length r.simd.v10) l25 with ⟨e26, l26⟩
  rcases merge_r (base := outPtr) (o1 := 0x038) (o2 := 0x040) (leBytes64_length r.x16) l26 with ⟨e27, l27⟩
  rcases merge_r (base := outPtr) (o1 := 0x028) (o2 := 0x038) (leBytes128_length r.simd.v9) l27 with ⟨e28, l28⟩
  rcases merge_r (base := outPtr) (o1 := 0x020) (o2 := 0x028) (leBytes64_length r.x17) l28 with ⟨e29, l29⟩
  rcases merge_r (base := outPtr) (o1 := 0x010) (o2 := 0x020) (pair64_len w1c8 r.x14) l29 with ⟨e30, l30⟩
  have e31 := merge_z (base := outPtr) (pair64_len r.x21 r.x15) l30
  rw [e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31]
  rfl

private theorem epilogue_merge_optSec (outPtr w22 w20 : BitVec 64) (b1d0 : List (BitVec 8))
    (hb1d0 : b1d0.length = 16) :
    (ptsTo (outPtr + 0x3a0#64) .full (leBytes64 w22) ∗
     ptsTo (outPtr + 0x3a8#64) .full (leBytes64 w20) ∗
     ptsTo (outPtr + 0x3b0#64) .full b1d0) =
      ptsTo (outPtr + 0x3a0#64) .full (leBytes64 w22 ++ (leBytes64 w20 ++ b1d0)) := by
  rcases merge_r (base := outPtr) (o1 := 0x3a8) (o2 := 0x3b0) (leBytes64_length w20) hb1d0 with ⟨e1, l1⟩
  rcases merge_r (base := outPtr) (o1 := 0x3a0) (o2 := 0x3a8) (leBytes64_length w22) l1 with ⟨e2, _⟩
  rw [e1, e2]

private theorem epilogue_pack_raw (outPtr : BitVec 64) (r : MachineRegs)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {rest postOut : SepProp}
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpack : (ptsTo outPtr .full (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390) ∗
      ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0)) ∗ rest) ⊢
      |==> postOut) :
    (epilogueRawStateOwn outPtr r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 ∗
     (ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22) ∗
      ptsTo (outPtr + 0x3a8#64) .full (leBytes64 r.x20) ∗
      ptsTo (outPtr + 0x3b0#64) .full b1d0) ∗ rest) ⊢ |==> postOut := by
  rw [epilogue_merge_state outPtr r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 hb1e0 hb210 hb390,
      epilogue_merge_optSec outPtr r.x22 r.x20 b1d0 hb1d0]
  exact hpack

/-- Shared `Ok` epilogue (`0x2ccc..0x2db0`, 58 instructions including `bl memcpy` at `0x2d5c`). -/
theorem states_recv_ok_epilogue {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r : MachineRegs) (stackNeed : Nat) (outPtr : BitVec 64)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {rest postOut : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hrsp : r.sp = rb.sp - 0x10a0#64)
    (hx19 : r.x19 = outPtr) (hx12 : r.x12 = outPtr + 0x108#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hpack :
      (ptsTo outPtr .full (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390) ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0)) ∗
       rest) ⊢ |==> postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2ccc#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x3a0#64) 0xc60 ∗
       FrameSavedOwn rb stackNeed ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom statesRecvEpilogueSubAtom 0x2ccc 0 hcode rfl
    statesRecvEpilogueSubAtom_ok fun hsub liftSym _ => ?_
  have hvenSub : (shiftAtomPl pl statesRecvAtom.id statesRecvEpilogueSubAtom.id 0x2ccc).veneerAt
      statesRecvEpilogueSubAtom.id 0x90 = none :=
    shiftAtomPl_veneer_none rfl hven
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hstg := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x1b0) (sz := 496)
    (by decide) (by decide) (by decide) (by decide)
  have h210_bnd : ((rb.sp - 0x10a0#64) + 0x210#64).toNat + 376 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x210) (sz := 376)
      (by decide) (by decide) (by decide) (by decide)).1
  have hout200_bnd : (outPtr + 0x200#64).toNat + 376 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x200) (n2 := 376) (by omega)
  refine reaches_split_uninit_focus outPtr 264 696 ?_
  refine reaches_split_uninit_focus (outPtr + 264#64) 192 504 ?_
  refine reaches_split_uninit_focus ((outPtr + 264#64) + 192#64) 56 448 ?_
  refine reaches_split_uninit_focus (((outPtr + 264#64) + 192#64) + 56#64) 376 72 ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hr : r = { r with sp := rb.sp - 0x10a0#64, x19 := outPtr, x12 := outPtr + 0x108#64 } := by
    cases r; dsimp only at hrsp hx19 hx12 ⊢; subst hrsp; subst hx19; subst hx12; rfl
  rw [hr]
  unfold EpilogueStageOwn FrameSavedOwn
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10
  sym_call (liftSym (deps.memcpy_ok .full b210))
  sym_steps 9
  rw [leBytes128_word128_exact hb390, leBytes128_pair_32 hb1e0, leBytes128_word128_exact hb1d0]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_bupd_focus
    (epilogue_pack_raw outPtr r w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
      hb1d0 hb1e0 hb210 hb390 hpack) ?_
    (hperm := by unfold epilogueRawStateOwn; sep_frame; exact Entails.rfl)
  let spF := rb.sp - 0x10a0#64
  have hstk_reclaim : (ptsToUninit spF 0x1b0 ∗
      EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit (spF + 0x3a0#64) 0xc60) ⊢ |==> ptsToUninit spF 0x1000 := by
    have hb := bupd_uninit_join_off spF (o1 := 0x1b0) (o2 := 0x3a0) (n1 := 496) (n2 := 0xc60) (n := 0xe50)
      (epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390)
      (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0xc60))
    exact bupd_uninit_join_zero spF (n1 := 0x1b0) (n2 := 0xe50) (n := 0x1000)
      (bupd_intro (ptsToUninit spF 0x1b0)) hb
  refine reaches_bupd_focus hstk_reclaim ?_
    (hperm := by unfold EpilogueStageOwn; sep_frame; exact Entails.rfl)
  have hpc_ret : (shiftAtomPl pl statesRecvAtom.id statesRecvEpilogueSubAtom.id 0x2ccc).atomAddr
      statesRecvEpilogueSubAtom.id + 0xb8#64 = pl.atomAddr statesRecvAtom.id + 0x2d84#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]
    rfl
  rw [hpc_ret]
  exact states_recv_apply_ret rb stackNeed hsp16 hsp_bnd hstk hcode
    (postOut := postOut) (by unfold FrameSavedOwn; sep_frame) rfl

end LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
