/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge4a

/-!
# Shared Pure, Layout & `ProtoMergeEnv` Helpers for `SessionStructure::merge_field` (`SessionMerge4VDecBase`)

Provides separation-logic layout split/pack lemmas, pure bitvector/varint/cost lemmas, and
`ProtoMergeEnv` error-path callee wrappers used by the ProofLib V5 proof of
`<SessionStructure as Message>::merge_field` (`P029`) in `SessionMerge`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk StackBelow SepProp SepPersistent Dfrac Entails Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  length_leBytes64 length_leBytes32 bupd_mono bupd_frame_r bupd_trans bupd_intro
  pure_sepConj_intro_left pure_sepConj_elim_left emp_sepConj
  sepExists_intro sepExists_elim sepExists_mono sepConj_mono_left sepConj_mono_right
  sepConj_assoc sepConj_elim_left sepConj_elim_right)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  decodeErrorFromKindSym decodeErrorPushSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData
  VecProtoMessageKeyOwn VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoChainData ProtoChainOwn ProtoPendingPreKeyData ProtoPendingKyberData
  ProtoSessionData SessionStructureOwn ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn prostDecodeErrorFromCallSpec
  prostDecodeErrorPushCallSpec ProstPushBudgetOk prostPushCapAfter prostPushPhysAfter
  prostPushSlotsAfter prostGrowPhysAfter prostGrowSlotsAfter prostRawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueVecMkAtom dropGlueVecMkSpec
  freeBlockNoRefundSpec drop_glue_vec_message_key_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (emptyChain skipUnknownAt
  decodeSubmessageLoop mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (add_off_bound)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (ChainCapMode ProtoChainModeOwn
  pack_empty_chain_fresh genLoopCost genDelimitedCost ProtoMergeEnv)

/-! ## 1. Stack, `ptsTo`, & `ptsToUninit` Splitting / Forgetting Helpers -/

theorem ptsTo_forget_u64 (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (leBytes64 v)
  rw [length_leBytes64] at h; exact h

theorem ptsTo_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← h]; exact ptsTo_uninit_of_full p bs

theorem uninit16_split_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) = ptsToUninit p 16 :=
  (ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)).symm

theorem forget_slice16_pair (sp a b : BitVec 64) :
    (ptsTo sp .full (leBytes64 a) ∗ ptsTo (sp + 8#64) .full (leBytes64 b)) ⊢
      |==> ptsToUninit sp 16 := by
  have h0 := ptsTo_forget_u64 sp a
  have h1 := ptsTo_forget_u64 (sp + 8#64) b
  dsimp only [ptsToU64] at h0 h1
  refine Entails.trans (sepConj_mono_left _ h0)
    (Entails.trans (sepConj_mono_right _ h1)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)))
  rw [uninit16_split_8_8]; exact Entails.rfl

theorem ptsTo_forget_cursor (bp sp dp : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bp sp dp bs ⊢ |==> (ptsToU64 bp .full sp ∗ ptsToUninit sp 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (sepConj_mono_right _ (forget_slice16_pair sp dp (BitVec.ofNat 64 bs.length))) ?_
  exact AtomSep.bupd_frame_l _ _

theorem ptsTo_forget_sliceRef (sp dp : BitVec 64) (len : Nat) :
    SliceRefOwn sp dp len ⊢ |==> ptsToUninit sp 16 := by
  dsimp only [SliceRefOwn, ptsToU64]
  exact forget_slice16_pair sp dp (BitVec.ofNat 64 len)

theorem ptsToU64_zero_split (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  rw [length_leBytes32] at h; rw [← h]; rfl

theorem ptsToU64_one_split (p : BitVec 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32) (by decide)
  rw [length_leBytes32] at h; rw [← h]; rfl

theorem uninit160_split_8_152 (p : BitVec 64) :
    ptsToUninit p 160 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 152) :=
  ptsToUninit_add (addr := p) (m := 8) (n := 152) (by decide)

theorem uninit152_split_8_144 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 144) :=
  ptsToUninit_add (addr := p) (m := 8) (n := 144) (by decide)

theorem uninit152_split_48_104 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 48 ∗ ptsToUninit (p + 48#64) 104) :=
  ptsToUninit_add (addr := p) (m := 48) (n := 104) (by decide)

theorem uninit152_split_104_48 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 104 ∗ ptsToUninit (p + 104#64) 48) :=
  ptsToUninit_add (addr := p) (m := 104) (n := 48) (by decide)

theorem uninit152_split_24_128 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 128) :=
  ptsToUninit_add (addr := p) (m := 24) (n := 128) (by decide)

theorem uninit152_split_8_8_8_128 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 128) =
      ptsToUninit p 152 := by
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 128) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]; simp only [sepConj_assoc]

theorem uninit48_split_8_8_32 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]; simp only [sepConj_assoc]

theorem uninit48_split_8_1_1_38 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by
  rw [ptsToUninit_add (addr := p) (m := 10) (n := 38) (by decide),
      ptsToUninit_add (addr := p) (m := 9) (n := 1) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 1) (by decide)]; simp only [sepConj_assoc]

theorem uninit48_split_8_2_38 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 38) := by
  rw [ptsToUninit_add (addr := p) (m := 10) (n := 38) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 2) (by decide)]; simp only [sepConj_assoc]

theorem prostDecodeErrLe_of_inner0 (block : BitVec 64 → Nat → SepProp) (k : Nat) (p : BitVec 64)
    (kb : List (BitVec 8)) (hno : ProstKindNonOwning kb) :
    ProstDecodeErrorInnerOwn block p kb 0 [] ⊢ ProstDecodeErrLeOwn block k p := by
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ [])
  exact pure_sepConj_intro_left ⟨hno, Nat.zero_le k, fun _ => rfl, fun h => False.elim (h rfl)⟩ Entails.rfl

theorem ptsTo_join_word_pad40 (p w : BitVec 64) (pad : List (BitVec 8)) (hp : pad.length = 40) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full pad) = ptsTo p .full (leBytes64 w ++ pad) := by
  rw [ptsTo_append (by rw [length_leBytes64, hp]; decide), length_leBytes64]; rfl

theorem ptsTo_join_pair_pad32 (p w0 w1 : BitVec 64) (pad : List (BitVec 8)) (hp : pad.length = 32) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsTo (p + 16#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ pad) := by
  have h1 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsTo (p + 16#64) .full pad) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ pad) := by
    rw [ptsTo_append (by rw [length_leBytes64, hp]; decide), length_leBytes64,
        show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]; rfl
  have h2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0)
    (bs2 := leBytes64 w1 ++ pad) (by simp [hp])).symm
  rw [length_leBytes64] at h2
  rw [h1]; change (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ pad)) = _
  rw [h2, List.append_assoc]

theorem ptsTo_join_wt_pad38 (p w : BitVec 64) (b0 b1 : BitVec 8) (pad : List (BitVec 8))
    (hp : pad.length = 38) :
    (ptsToU64 p .full w ∗ ptsToU8 (p + 8#64) .full b0 ∗ ptsToU8 (p + 9#64) .full b1 ∗
      ptsTo (p + 10#64) .full pad) =
      ptsTo p .full (leBytes64 w ++ [b0, b1] ++ pad) := by
  have h1 := (ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := pad) (by simp [hp])).symm
  have h2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1] ++ pad) (by simp [hp])).symm
  have h3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := [b0] ++ ([b1] ++ pad)) (by simp [hp])).symm
  rw [List.length_singleton, show (p + 9#64) + 1#64 = p + 10#64 by bv_omega] at h1
  rw [List.length_singleton, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at h2
  rw [length_leBytes64] at h3
  change (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1] ∗
    ptsTo (p + 10#64) .full pad) = _
  rw [h1, h2, h3]; simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem ptsTo_join_u16_pad38 (p w : BitVec 64) (u : BitVec 16) (pad : List (BitVec 8))
    (hp : pad.length = 38) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full (leBytes16 u) ∗ ptsTo (p + 10#64) .full pad) =
      ptsTo p .full (leBytes64 w ++ leBytes16 u ++ pad) := by
  have h1 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes16 u) (bs2 := pad) (by simp [hp])).symm
  rw [show (leBytes16 u).length = 2 from rfl, show (p + 8#64) + 2#64 = p + 10#64 by bv_omega] at h1
  have h2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := leBytes16 u ++ pad) (by simp [hp])).symm
  rw [length_leBytes64] at h2
  change (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full (leBytes16 u) ∗ ptsTo (p + 10#64) .full pad) = _
  rw [h1, h2, List.append_assoc]

theorem ptsTo_join_u32_pad4 (p : BitVec 64) (v : BitVec 32) (pad : List (BitVec 8))
    (hp : pad.length = 4) :
    (ptsToU32 p .full v ∗ ptsTo (p + 4#64) .full pad) = ptsTo p .full (leBytes32 v ++ pad) := by
  dsimp only [ptsToU32]; rw [ptsTo_append (by simp [hp]), length_leBytes32]

theorem forget_res24_ok_152 (p val adv : BitVec 64) :
    (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 val) ∗ ptsTo (p + 16#64) .full (leBytes64 adv) ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  have h0 : (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) ⊢ |==> ptsToUninit p 8 := by
    rw [show (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) = ptsToU64 p .full 0#64 from (ptsToU64_zero_split p).symm]
    exact ptsTo_forget_u64 p 0#64
  have h8 : ptsTo (p + 8#64) .full (leBytes64 val) ⊢ |==> ptsToUninit (p + 8#64) 8 := ptsTo_forget_u64 (p + 8#64) val
  have h16 : ptsTo (p + 16#64) .full (leBytes64 adv) ⊢ |==> ptsToUninit (p + 16#64) 8 := ptsTo_forget_u64 (p + 16#64) adv
  have hjoin : (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 val) ∗ ptsTo (p + 16#64) .full (leBytes64 adv) ∗
      ptsToUninit (p + 24#64) 128) ⊢
      ((ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) ∗
       ptsTo (p + 8#64) .full (leBytes64 val) ∗ ptsTo (p + 16#64) .full (leBytes64 adv) ∗
       ptsToUninit (p + 24#64) 128) := by sep_perm
  refine Entails.trans hjoin ?_
  refine Entails.trans (sepConj_mono_left _ h0) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h8)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ h16))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
  rw [← uninit152_split_8_8_8_128 p]; sep_perm

theorem forget_res24_err_152 (p boxPtr : BitVec 64) {pad8 : List (BitVec 8)} (hp8 : pad8.length = 8) :
    (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 boxPtr) ∗ ptsTo (p + 16#64) .full pad8 ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  have h0 : (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) ⊢ |==> ptsToUninit p 8 := by
    rw [show (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) = ptsToU64 p .full 1#64 from (ptsToU64_one_split p).symm]
    exact ptsTo_forget_u64 p 1#64
  have h8 : ptsTo (p + 8#64) .full (leBytes64 boxPtr) ⊢ |==> ptsToUninit (p + 8#64) 8 := ptsTo_forget_u64 (p + 8#64) boxPtr
  have h16 : ptsTo (p + 16#64) .full pad8 ⊢ |==> ptsToUninit (p + 16#64) 8 := ptsTo_forget_bytes (p + 16#64) pad8 8 hp8
  have hjoin : (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 boxPtr) ∗ ptsTo (p + 16#64) .full pad8 ∗
      ptsToUninit (p + 24#64) 128) ⊢
      ((ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) ∗
       ptsTo (p + 8#64) .full (leBytes64 boxPtr) ∗ ptsTo (p + 16#64) .full pad8 ∗
       ptsToUninit (p + 24#64) 128) := by sep_perm
  refine Entails.trans hjoin ?_
  refine Entails.trans (sepConj_mono_left _ h0) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h8)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ h16))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
  rw [← uninit152_split_8_8_8_128 p]; sep_perm

private theorem inner_peek_nz (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (kb : List (BitVec 8)) :
    ProstDecodeErrorInnerOwn block p kb 0 [] ⊢
      ⌜p ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block p kb 0 [] := by
  dsimp only [ProstDecodeErrorInnerOwn,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorBoxOwn]
  exact sepExists_elim fun sp => pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h.1 (Entails.trans (pure_sepConj_intro_left h Entails.rfl)
      (sepExists_intro (fun sp => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 72 ≤ Arm64.USER_VA_LIMIT ∧
        p.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗ ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full sp ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ([] : List ProstStackEntry).length) ∗
        ptsTo (p + 24#64) .full kb ∗ block p 72 ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 sp []) sp))

theorem err0_peek_nz (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    ProstDecodeErr0Own block p ⊢ ⌜p ≠ 0#64⌝ ∗ ProstDecodeErr0Own block p := by
  dsimp only [ProstDecodeErr0Own]
  exact sepExists_elim fun kb => pure_sepConj_elim_left fun hno =>
    Entails.trans (inner_peek_nz block p kb)
      (pure_sepConj_elim_left fun hnz =>
        pure_sepConj_intro_left hnz
          (Entails.trans (pure_sepConj_intro_left hno Entails.rfl)
            (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗ ProstDecodeErrorInnerOwn block p kb 0 []) kb)))

theorem cursor_peek_bnd (bp sp dp : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bp sp dp bs ⊢ ⌜dp.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ProstBufCursorOwn bp sp dp bs := by
  dsimp only [ProstBufCursorOwn]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
    pure_sepConj_intro_left h3 (pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)

/-! ## 2. Pure BitVec, Tag, Jump-Table & Cost Helpers -/

theorem bv_zext32_trunc8 (v : BitVec 64) {wt : WireType}
    (h : v.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    (BitVec.zeroExtend 64 (v.truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat := by
  rw [← h]; bv_solve

theorem bv_zext32_trunc32 (v : BitVec 64) {d : Nat}
    (h : v.truncate 32 = BitVec.ofNat 32 d) :
    (BitVec.zeroExtend 64 (v.truncate 32)).truncate 32 = BitVec.ofNat 32 d := by
  rw [← h]; bv_solve

theorem sub_w32_one (x4 : BitVec 64) {d : Nat} (hd2 : 2 ≤ d) (hd32 : d < 2 ^ 32)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 d) :
    (BitVec.zeroExtend 64 (x4.truncate 32 - 1#32)).truncate 32 = BitVec.ofNat 32 (d - 1) := by
  have htr : (BitVec.zeroExtend 64 (x4.truncate 32 - 1#32)).truncate 32 = x4.truncate 32 - 1#32 := by bv_solve
  rw [htr, hx4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  omega

theorem tag_sub1_toNat {tag : Nat} (ht1 : 1 ≤ tag) (ht29 : tag < 2 ^ 29) :
    (BitVec.ofNat 32 tag - 1#32).toNat = tag - 1 := by
  have h32 : tag < 2 ^ 32 := by omega
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h32]

theorem tag_sub1_zext64 {x1 : BitVec 64} {tag : Nat}
    (hx1 : x1.truncate 32 = BitVec.ofNat 32 tag) (ht1 : 1 ≤ tag) (ht29 : tag < 2 ^ 29) :
    BitVec.zeroExtend 64 (x1.truncate 32 - 1#32) = BitVec.ofNat 64 (tag - 1) := by
  rw [hx1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, tag_sub1_toNat ht1 ht29, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]

theorem cap_add1_ne_zero64 (cap : Nat) (hc63 : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro h; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  omega

theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_true_eq]; omega

theorem rustVecU8Own_unfold (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block p dq bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) dq bufPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp))) := rfl

theorem lsb7_false_of_sext32_zext64_and_eq0 (b : BitVec 8)
    (h : ((b.signExtend 32).zeroExtend 64 &&& 0x80000000#64) = 0#64) : b.getLsbD 7 = false := by
  revert b h; decide

theorem lsb7_false_of_sext64_and_eq0 (b : BitVec 8)
    (h : (b.signExtend 64 &&& 0x8000000000000000#64) = 0#64) : b.getLsbD 7 = false := by
  revert b h; decide

theorem decodeVarint_fast1 (b0 : BitVec 8) (rest : List (BitVec 8))
    (h : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := by
  have hle : b0.toNat ≤ 127 := by
    have hb := b0.isLt
    have hbit : b0.toNat / 128 % 2 = 0 := by
      simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] using h
    omega
  have hand : b0.zeroExtend 64 &&& 127#64 = b0.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : b0.toNat < 128 := by omega
    have h64 : (b0.zeroExtend 64).toNat = b0.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hmod : (b0.zeroExtend 64 &&& 127#64).toNat = b0.toNat % 128 := by
      rw [BitVec.toNat_and, h64, show (127#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [hmod, h64, Nat.mod_eq_of_lt hlt]
  unfold CryptoVerification.LibsignalProtoCodec.decodeVarint
    CryptoVerification.LibsignalProtoCodec.decodeVarintAux
  simp [hle, hand]

theorem signExtend64_eq_zeroExtend64 (b0 : BitVec 8) (h : b0.getLsbD 7 = false) :
    b0.signExtend 64 = b0.zeroExtend 64 := by
  revert b0 h; decide

theorem wt_eq_lengthDelimited_of_eq2 {wt : WireType} {x2 : BitVec 64}
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (heq : (x2.truncate 32 &&& 0xff#32) = 2#32) :
    wt = .lengthDelimited := by
  have h32 : (x2.truncate 32 &&& 0xff#32) = (x2.truncate 8).zeroExtend 32 := by bv_solve
  rw [h32, hx2] at heq
  cases wt
  · exact absurd heq (by decide)
  · exact absurd heq (by decide)
  · rfl
  · exact absurd heq (by decide)
  · exact absurd heq (by decide)
  · exact absurd heq (by decide)

section GenLoopCostHelpers
variable {α : Type}
  (mf : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
  (fc : α → Nat → WireType → List (BitVec 8) → Nat) (errC : Nat)

theorem genLoopCost_err_ge (targetRem fuel : Nat) (st : α) (cur : List (BitVec 8))
    (hnot_le : ¬ cur.length ≤ targetRem) :
    errC ≤ genLoopCost mf fc errC targetRem (fuel + 1) st cur := by
  unfold genLoopCost; simp only [hnot_le, ↓reduceIte]
  cases decodeKey cur <;> dsimp only <;> omega

theorem genLoopCost_of_decodeKey_none (targetRem fuel : Nat) (st : α) (cur : List (BitVec 8))
    (hnot_le : ¬ cur.length ≤ targetRem) (hdk : decodeKey cur = none) :
    decodeSubmessageLoop mf targetRem (fuel + 1) st cur = none ∧
    genLoopCost mf fc errC targetRem (fuel + 1) st cur = errC := by
  constructor
  · rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk]
  · rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk]

theorem genLoopCost_of_decodeKey_some (targetRem fuel : Nat) (st : α) (cur cur1 : List (BitVec 8))
    (tag : Nat) (wt : WireType) (hnot_le : ¬ cur.length ≤ targetRem)
    (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    genLoopCost mf fc errC targetRem (fuel + 1) st cur =
      errC + fc st tag wt cur1 +
        match mf st tag wt cur1 with
        | none => 0
        | some (st', bs2) => genLoopCost mf fc errC targetRem fuel st' bs2 := by
  rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk]
  cases mf st tag wt cur1 <;> rfl

theorem genDelimitedCost_err_ge (wt : WireType) (st : α) (bs : List (BitVec 8)) :
    errC ≤ genDelimitedCost mf fc errC wt st bs := by
  unfold genDelimitedCost; split
  · cases decodeVarint bs with
    | none => exact Nat.le_refl _
    | some p => dsimp only; split <;> omega
  · exact Nat.le_refl _

end GenLoopCostHelpers

theorem key_tag_eq_of_sub_eq {key : BitVec 64} {tag k : Nat}
    (htag_eq32 : (key.truncate 32 >>> 3).toNat = tag) (hk : k < 2 ^ 32)
    (heq : key.truncate 32 >>> 3 = BitVec.ofNat 32 k) : tag = k := by
  have h := congrArg BitVec.toNat heq
  rw [htag_eq32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h; exact h

theorem key_tag_ne_of_sub_ne {key : BitVec 64} {tag k : Nat}
    (htag_eq32 : (key.truncate 32 >>> 3).toNat = tag)
    (hne : key.truncate 32 >>> 3 ≠ BitVec.ofNat 32 k) : tag ≠ k := fun h =>
  hne (BitVec.eq_of_toNat_eq (by rw [htag_eq32, h, BitVec.toNat_ofNat]; omega))

theorem bv64_sub_of_le {n : Nat} {subLen : BitVec 64} (hn : n < 2 ^ 64) (hge : subLen.toNat ≤ n) :
    BitVec.ofNat 64 n - subLen = BitVec.ofNat 64 (n - subLen.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hn]; exact hge),
      ofNat64_toNat hn, ofNat64_toNat (by omega)]

theorem ssMerge_ge16_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    {depth tag : Nat} {sd : ProtoSessionData} {wt : WireType} {bs : List (BitVec 8)}
    (h16 : 16 ≤ tag) :
    mergeSessionStructureField depth sd tag wt bs =
      (skipUnknownAt depth tag wt bs).map (fun r' => (sd, r')) ∧
    E.ssFieldP depth sd tag wt bs = E.errP ∧ E.ssFieldS depth sd tag wt bs = E.errS := by
  match tag, h16 with
  | n + 16, _ => exact ⟨rfl, rfl, rfl⟩

abbrev ssJtBytes : List (BitVec 8) :=
  [0x00#8, 0x83#8, 0x78#8, 0x60#8, 0x19#8, 0x32#8, 0x8e#8, 0x6e#8,
   0xb7#8, 0xd8#8, 0xcd#8, 0x6e#8, 0x0b#8, 0x4d#8, 0x24#8]

theorem ssJtBytes_focus (p : BitVec 64) (i : Nat) (hi : i < 15) :
    ptsTo p .discarded ssJtBytes ⊢
      ptsTo (p + BitVec.ofNat 64 i) .discarded [ssJtBytes[i]] := by
  have h1 : ssJtBytes = ssJtBytes.take i ++ ([ssJtBytes[i]] ++ ssJtBytes.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i ssJtBytes]
    rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl
  have hlen1 : (ssJtBytes.take i).length = i := by simp; omega
  have hp1 := ptsTo_append (addr := p) (dq := .discarded) (bs1 := ssJtBytes.take i)
    (bs2 := [ssJtBytes[i]] ++ ssJtBytes.drop (i + 1)) (by simp; omega)
  have hp2 := ptsTo_append (addr := p + BitVec.ofNat 64 i) (dq := .discarded)
    (bs1 := [ssJtBytes[i]]) (bs2 := ssJtBytes.drop (i + 1)) (by simp; omega)
  rw [hlen1] at hp1
  conv_lhs => rw [h1, hp1, hp2]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

/-! ## 3. `SessionStructure` Sub-Structure Split/Pack Helpers -/

theorem uninit104_to_init_chunks (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 24) := by
  rw [ptsToUninit_add (addr := p) (m := 80) (n := 24) (by decide),
      ptsToUninit_add (addr := p) (m := 64) (n := 16) (by decide),
      ptsToUninit_add (addr := p) (m := 48) (n := 16) (by decide),
      ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)]
  simp only [sepConj_assoc]

theorem opt_chain_none_to_init104 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 96) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 24) := by
  have h104 : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail) := by
    rw [ptsTo_append (by rw [length_leBytes64, ht]; decide), length_leBytes64]; rfl
  rw [h104]
  have hu := ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord ++ tail)
  rw [List.length_append, length_leBytes64, ht, uninit104_to_init_chunks p] at hu
  exact hu

theorem pack_empty_chain_of_u64s (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hb : p.toNat + 104 ≤ 2 ^ 64) (tail24 : List (BitVec 8)) (ht24 : tail24.length = 24) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗
     ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full 0#64 ∗
     ptsToU64 (p + 32#64) .full 1#64 ∗ ptsToU64 (p + 40#64) .full 0#64 ∗
     ptsToU64 (p + 48#64) .full 0#64 ∗ ptsToU64 (p + 56#64) .full 8#64 ∗
     ptsTo (p + 64#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + 80#64) .full tail24) ⊢
      ProtoChainModeOwn .fresh block p .full emptyChain := by
  have h1 := ptsTo_append (addr := p + 64#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by simp)
  rw [length_leBytes64, show (p + 64#64) + 8#64 = p + 72#64 by bv_omega] at h1
  rw [h1]
  have hv : ∀ (q : BitVec 64), q.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 q .full 0#64 ∗ ptsToU64 (q + 8#64) .full 1#64 ∗ ptsToU64 (q + 16#64) .full 0#64) ⊢
      RustVecU8Own block q .full [] := fun q hq => by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [↓reduceIte, List.length_nil]
    exact pure_sepConj_intro_left ⟨hq, by omega, by decide, by decide, by omega⟩ (by sep_perm)
  have hadd : ∀ off sz : Nat, off + sz ≤ 104 → 0 < sz →
      (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := fun off sz h hpos => by
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hoff : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega
  have hv2 := hv (p + 24#64) (hadd 24 24 (by decide) (by decide))
  simp only [show (p + 24#64) + 8#64 = p + 32#64 by bv_omega,
             show (p + 24#64) + 16#64 = p + 40#64 by bv_omega] at hv2
  refine Entails.trans ?_ (pack_empty_chain_fresh block p hb (hadd 48 24 (by decide) (by decide)) (hadd 72 32 (by decide) (by decide)) tail24 ht24)
  sep_rw [hv p (by omega)]; sep_rw [hv2]; sep_perm

theorem pack_empty_chain_of_v128s (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hb : p.toNat + 104 ≤ 2 ^ 64) (tail24 : List (BitVec 8)) (ht24 : tail24.length = 24) :
    (ptsTo p .full (leBytes128 0x10000000000000000#128) ∗
     ptsTo (p + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 32#64) .full (leBytes128 1#128) ∗
     ptsTo (p + 48#64) .full (leBytes128 0x80000000000000000#128) ∗
     ptsTo (p + 64#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + 80#64) .full tail24) ⊢
      ProtoChainModeOwn .fresh block p .full emptyChain := by
  have hsp : ∀ (q : BitVec 64) (v : BitVec 128) (a b : BitVec 64),
      leBytes128 v = leBytes64 a ++ leBytes64 b →
      ptsTo q .full (leBytes128 v) = (ptsToU64 q .full a ∗ ptsToU64 (q + 8#64) .full b) := fun q v a b heq => by
    rw [heq, ptsTo_append (by rw [length_leBytes64, length_leBytes64]; decide), length_leBytes64]; rfl
  rw [hsp p 0x10000000000000000#128 0#64 1#64 (by decide),
      hsp (p + 16#64) 0#128 0#64 0#64 (by decide),
      hsp (p + 32#64) 1#128 1#64 0#64 (by decide),
      hsp (p + 48#64) 0x80000000000000000#128 0#64 8#64 (by decide)]
  simp only [show (p + 16#64) + 8#64 = p + 24#64 by bv_omega,
             show (p + 32#64) + 8#64 = p + 40#64 by bv_omega,
             show (p + 48#64) + 8#64 = p + 56#64 by bv_omega]
  refine Entails.trans ?_ (pack_empty_chain_of_u64s block p hb tail24 ht24)
  sep_perm

def SsWithoutScOwn (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own Block p .full sd.localIdentityPublic ∗
  RustVecU8Own Block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own Block (p + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn Block (p + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own Block (p + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own Block (p + 0x78#64) .full sd.pqRatchetState ∗
  OptPendingPreKeyOwn Block (p + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn Block (p + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (p + 0x154#64) .full sd.localRegistrationId

theorem unpack_session_sc (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn Block p .full sd ⊢
      (⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutScOwn Block p sd ∗
        OptProtoChainOwn Block (p + 0x90#64) .full sd.senderChain) := by
  unfold SessionStructureOwn SsWithoutScOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

theorem pack_session_with_sc (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (ch : ProtoChainData) (h344 : p.toNat + 344 ≤ 2 ^ 64) :
    (SsWithoutScOwn Block p sd ∗ ProtoChainOwn Block (p + 0x90#64) .full ch) ⊢
      SessionStructureOwn Block p .full { sd with senderChain := some ch } := by
  unfold SessionStructureOwn SsWithoutScOwn OptProtoChainOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

def SsWithoutRcOwn (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own Block p .full sd.localIdentityPublic ∗
  RustVecU8Own Block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own Block (p + 0x30#64) .full sd.rootKey ∗
  RustVecU8Own Block (p + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own Block (p + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn Block (p + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn Block (p + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn Block (p + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (p + 0x154#64) .full sd.localRegistrationId

theorem unpack_session_rc (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn Block p .full sd ⊢
      (⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutRcOwn Block p sd ∗
        VecProtoChainOwn Block (p + 0x48#64) .full sd.receiverChains) := by
  unfold SessionStructureOwn SsWithoutRcOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

theorem pack_session_with_rc (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (rcs : List ProtoChainData) (h344 : p.toNat + 344 ≤ 2 ^ 64) :
    (SsWithoutRcOwn Block p sd ∗ VecProtoChainOwn Block (p + 0x48#64) .full rcs) ⊢
      SessionStructureOwn Block p .full { sd with receiverChains := rcs } := by
  unfold SessionStructureOwn SsWithoutRcOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

def SsWithoutPkbOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem unpack_session_pkb (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPkbOwn block ptr sd ∗
        OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey := by
  unfold SessionStructureOwn SsWithoutPkbOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

theorem pack_session_with_pkb (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (pad : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (SsWithoutPkbOwn block selfPtr sd ∗
     RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
     ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
     ptsTo (selfPtr + 0x144#64) .full pad) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingKyberPreKey := some pkb } := by
  have hpkb32 := add_off_bound h344 (off := 0x128) (sz := 32) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
      ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
      ptsTo (selfPtr + 0x144#64) .full pad) ⊢
      OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some pkb) := by
    unfold OptPendingKyberOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    simp only [show (selfPtr + 0x128#64) + 24#64 = selfPtr + 0x140#64 by bv_omega,
               show (selfPtr + 0x128#64) + 28#64 = selfPtr + 0x144#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hpkb32, hpad4⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPkbOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

theorem opt_pkb_none_to_init (p : BitVec 64) (tail : List (BitVec 8)) (ht24 : tail.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 4 ∗ ptsTo (p + 28#64) .full (tail.drop 20)) := by
  have ht20 : (tail.take 20).length = 20 := by simp [ht24]
  have h1 : ptsTo (p + 8#64) .full tail =
      (ptsTo (p + 8#64) .full (tail.take 20) ∗ ptsTo (p + 28#64) .full (tail.drop 20)) := by
    conv_lhs => rw [(List.take_append_drop 20 tail).symm]
    rw [ptsTo_append (by simp [ht24]), ht20, show (p + 8#64) + 20#64 = p + 28#64 by bv_omega]
  have h2 : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full (tail.take 20)) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail.take 20) := by
    rw [ptsTo_append (by rw [length_leBytes64, ht20]; decide), length_leBytes64]; rfl
  rw [h1, ← sepConj_assoc, h2]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full p _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [show (leBytes64 vecNoneNicheWord ++ tail.take 20).length = 28 by simp [ht20]]
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 4) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)]
  sep_perm

def SsWithoutPpkOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

@[expose] def OptPpkIdOwn (selfPtr : BitVec 64) (optId : Option (BitVec 32)) : SepProp :=
  match optId with
  | none =>
    ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
      ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId
  | some id => ptsToU32 (selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (selfPtr + 0x114#64) .full id

theorem unpack_session_ppk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPpkOwn block ptr sd ∗
        OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey := by
  unfold SessionStructureOwn SsWithoutPpkOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

theorem unpack_opt_ppk_some (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) ⊢
      ∃ₛ padEnd : List (BitVec 8),
        ⌜(selfPtr + 0xf8#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4⌝ ∗
        RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
        ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
        ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd := by
  unfold OptPendingPreKeyOwn OptPpkIdOwn
  simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
  exact Entails.rfl

theorem pack_optPpkId_none (selfPtr : BitVec 64) (padId : List (BitVec 8))
    (hpadId : padId.length = 4) :
    (ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId) ⊢
    OptPpkIdOwn selfPtr none := by
  unfold OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padId)
  exact pure_sepConj_intro_left hpadId Entails.rfl

theorem pack_session_with_ppk (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    (SsWithoutPpkOwn block selfPtr sd ∗ RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗
     OptPpkIdOwn selfPtr ppk.preKeyId ∗ ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
     ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingPreKey := some ppk } := by
  have hppk48 := add_off_bound h344 (off := 0xf8) (sz := 48) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
      ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗ ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
      ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
      OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) := by
    unfold OptPendingPreKeyOwn OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padEnd)
    simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hppk48, hpadEnd⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPpkOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

theorem uninit40_split_ppk (p : BitVec 64) :
    ptsToUninit (p + 8#64) 40 =
      (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 4 ∗ ptsToUninit (p + 28#64) 4 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 4 ∗
       ptsToUninit (p + 44#64) 4) := by
  rw [ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide),
      show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
      ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide),
      show (p + 16#64) + 8#64 = p + 24#64 by bv_omega,
      ptsToUninit_add (addr := p + 24#64) (m := 4) (n := 20) (by decide),
      show (p + 24#64) + 4#64 = p + 28#64 by bv_omega,
      ptsToUninit_add (addr := p + 28#64) (m := 4) (n := 16) (by decide),
      show (p + 28#64) + 4#64 = p + 32#64 by bv_omega,
      ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 8) (by decide),
      show (p + 32#64) + 8#64 = p + 40#64 by bv_omega,
      ptsToUninit_add (addr := p + 40#64) (m := 4) (n := 4) (by decide),
      show (p + 40#64) + 4#64 = p + 44#64 by bv_omega]

/-! ## 4. `ProtoMergeEnv` Callee Wrappers -/

section MergeEnvWrappers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)

theorem u_dealloc_err_ok (t : Nat) (ht : t ≤ 2) (ptr : BitVec 64) (req errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec (E.ErrHeap t) E.Block ptr req errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [freeBlockNoRefundSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp E.freeStackNeed ∗
          ptsToUninit ptr req ∗ E.Block ptr req ∗ E.ErrHeap t errP errS))
    (Reaches.pure_left fun ⟨hx0, hne⟩ => ?_)
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht (Nat.le_refl _) (Nat.le_refl _)
    (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := rust_dealloc_block_in_runtime_ctx mErr ptr req paE saE hpl.runtime hrt hmErr
  refine Reaches.mono_pre (by dsimp only [freeBlockBudgetSpec]; rw [hBlk, hf, pure_eq_emp ⟨hx0, hne⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (Entails.trans (mErr.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
          (hHeap paE saE hpaE hsaE))))))
      (hcall rb mErr.freeStackNeed hsp (Nat.le_refl _)))

theorem u_drop_vec_mk_err_ok (t : Nat) (ht : t ≤ 2) (hdrPtr : BitVec 64)
    (mks : List ProtoMessageKeyData) (errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueVecMkAtom.id) ctx
      (dropGlueVecMkSpec (E.ErrHeap t) E.Block hdrPtr mks errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [dropGlueVecMkSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = hdrPtr⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + E.freeStackNeed) ∗
          VecProtoMessageKeyOwn E.Block hdrPtr .full mks ∗ E.ErrHeap t errP errS))
    (Reaches.pure_left fun hx0 => ?_)
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht (Nat.le_refl _) (Nat.le_refl _)
    (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := drop_glue_vec_message_key_atom_ok mErr hdrPtr mks paE saE hpl halloc hrt hmErr
  refine Reaches.mono_pre (by dsimp only [dropGlueVecMkSpec]; rw [hBlk, hf, pure_eq_emp hx0, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [dropGlueVecMkSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE))))))
      (hcall rb (48 + mErr.freeStackNeed) hsp (Nat.le_refl _)))

@[expose] def uErrFromSpec (t : Nat) (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 32 + E.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧ ProstKindNonOwning kindBytes ∧
      t ≤ 2 ∧ E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
    ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64⌝ ∗ ptsTo kindPtr .full kindBytes ∗
    ProstDecodeErrorInnerOwn E.Block rb'.x0 kindBytes 0 [] ∗
    E.ErrHeap t (pa - E.err72P) (sa - E.err72S)

theorem u_err_from_ok (t : Nat) (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx (uErrFromSpec E t kindPtr kindBytes pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrFromSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧ ProstKindNonOwning kindBytes ∧
        t ≤ 2 ∧ E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + E.mallocStackNeed) ∗
          ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa))
    (Reaches.pure_left fun ⟨hx0, h48b, h48, _hkb, ht2, hpa, hsa⟩ => ?_)
  refine E.enter_err72_from_heap (paCur := pa) (saCur := sa) (targetTier := t)
    (errPOut := pa - E.err72P) (errSOut := sa - E.err72S)
    ht2 (by omega) (by omega) (by sep_perm)
    fun mErr paE saE paFloorE saFloorE hBlk hm _ _ hext _ hpaE hsaE hHeap => ?_
  have hcall := hext.prost_err_from_ok kindPtr .full kindBytes paE saE
  refine Reaches.mono_pre (by dsimp only [prostDecodeErrorFromCallSpec]; rw [hm, pure_eq_emp ⟨hx0, h48b, h48, by omega, by omega⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [uErrFromSpec, prostDecodeErrorFromCallSpec]; rw [hBlk, hm]
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ ?_)))
      sep_rw [inner_peek_nz E.Block rb'.x0 kindBytes,
        hHeap (paE - mallocPhysCost 72) (saE - mallocSlotsCost 72) (by omega) (by omega)]
      sep_perm)
      (hcall rb (32 + mErr.mallocStackNeed) hsp (Nat.le_refl _)))

@[expose] def uErrPushSpec (tSrc tDst : Nat) (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max E.mallocStackNeed E.reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ tDst ≤ 2 ∧
      ((cap = 0 ∧ es = [] ∧ tSrc < tDst ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
       (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ tDst))⌝ ∗
    ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
    E.ErrHeap tSrc errPIn errSIn
  post := fun _ _ =>
    ptsToU64 selfPtr .full boxPtr ∗
    ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes 4 (es ++ [entry]) ∗
    E.ErrHeap tDst (if cap = 0 then errPIn - E.errPushP else errPIn)
      (if cap = 0 then errSIn - E.errPushS else errSIn)

theorem u_err_push_ok (tSrc tDst : Nat) (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (uErrPushSpec E tSrc tDst selfPtr boxPtr kindBytes cap es entry errPIn errSIn) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrPushSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
        rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ tDst ≤ 2 ∧
        ((cap = 0 ∧ es = [] ∧ tSrc < tDst ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
         (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ tDst))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
          E.ErrHeap tSrc errPIn errSIn))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, htDst, hcase⟩ => ?_)
  rcases hcase with ⟨rfl, rfl, hltT, hpa, hsa⟩ | ⟨rfl, hlt, hleT⟩
  · refine E.enter_err_from_tier (srcTier := tSrc) (targetTier := tDst) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn - E.errPushP) (errSOut := errSIn - E.errPushS) hltT htDst (by omega) (by omega)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide
    have hbud : ProstPushBudgetOk 0 0 paE saE := by
      dsimp only [ProstPushBudgetOk, DefsSpecsWire.ProstGrowBudgetOk, prostRawVecGrowOneCap]
      rw [h128]; exact ⟨by decide, by omega, by omega⟩
    refine Reaches.mono_pre (by dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr, pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter,
          prostPushSlotsAfter, prostGrowPhysAfter, prostGrowSlotsAfter, prostRawVecGrowOneCap]
        rw [hBlk, hm, hr]; simp only [↓reduceIte, List.length_nil, h128, Nat.lt_irrefl]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap _ _ (by omega) (by omega))))))))
        (hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 0 [] entry paE saE rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))
  · refine E.enter_err_no_alloc (srcTier := tSrc) (targetTier := tDst) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn) (errSOut := errSIn) hleT htDst (Nat.le_refl _) (Nat.le_refl _)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have hbud : ProstPushBudgetOk 4 es.length paE saE := by dsimp only [ProstPushBudgetOk]; simp [hlt]
    refine Reaches.mono_pre (by dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr, pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter, prostPushSlotsAfter]
        rw [hBlk, hm, hr]; simp only [hlt, ↓reduceIte, show ¬((4 : Nat) = 0) by decide]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE)))))))
        (hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 4 es entry paE saE rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))

end MergeEnvWrappers

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase
