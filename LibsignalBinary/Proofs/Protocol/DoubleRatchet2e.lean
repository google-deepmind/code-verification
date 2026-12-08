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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2b

/-!
# `RatchetState::consume_message_key` Skipped-Key Capacity Growth & Prepend (`Protocol.DoubleRatchet2e`)

Proves address-independent `ProtoMessageKeySliceOwn` relocation across `realloc`, the
`Vec<MessageKey>` capacity growth (`+0x4f8 .. +0x508`), and front-slot `memmove` + prepend
(`+0x3cc .. +0x428`) of `P109` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2e

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero sepImp_mp_symm
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded step_atom_call26_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memmoveInBufSpec memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open CryptoGames.LibsignalSession (MessageKeyGenerator ReceiverChain maxMessageKeys)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecU8SliceOwn
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  growOneChainSym rawVecGrowOneCap rawVecGrowOneFreshSpec
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30
  grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo
  ptsToU64_pair_eq ofNat64_eq_zero_iff
  SimdCsEq simdCsEq_upd simdCsEq_step simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ratchetConsumeMessageKeyAtom)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  growCredits growCredits_step reloc_protoMessageKeySlice writeSlice_prepend_104
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (
  VecU8SlicePayloads vecU8Slice_to_raw vecU8Slice_of_raw
)
open LibsignalBinary.Generated.Protocol (cst16_off170Atom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30

/-! ## 1. `.rodata` Constant & `RawVec<MessageKey>::grow_one` Cost Ceiling Helpers -/

theorem cst16_off170_eq :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice cst16_off170Atom.bytes 0 16) 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by decide

theorem reallocPhysCost_le_1081344 {req : Nat} (h : req ≤ 416000) : reallocPhysCost req ≤ 1081344 := by
  unfold reallocPhysCost mallocPhysCost Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  split
  · exact Nat.min_le_left _ _
  · omega

theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost mallocSlotsCost; split <;> decide
theorem mallocPhysCost_416_le : mallocPhysCost 416 ≤ 1081344 := by decide
theorem mallocSlotsCost_416_le : mallocSlotsCost 416 ≤ 36 := by decide
private theorem req_416_le_max : 416 ≤ MAX_MALLOC_REQ := by decide
private theorem req_416000_le_max : 416000 ≤ MAX_MALLOC_REQ := by decide
private theorem mod8_of_mod16 {n : Nat} (h : n % 16 = 0) : n % 8 = 0 := by omega
attribute [local irreducible] MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost

/-- Backing heap buffers of `mks` serialized into `104 * mks.length` header bytes `raw`. -/
private def MkSlicePayloads (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    List ProtoMessageKeyData → List (BitVec 8) → SepProp
  | [], raw => ⌜raw = []⌝
  | mk :: rest, raw =>
    ∃ₛ raw96 : List (BitVec 8), ∃ₛ pad4 : List (BitVec 8), ∃ₛ rawRest : List (BitVec 8),
      ⌜raw = (raw96 ++ leBytes32 mk.index ++ pad4) ++ rawRest ∧
        raw96.length = 96 ∧ pad4.length = 4 ∧ rawRest.length = 104 * rest.length⌝ ∗
      VecU8SlicePayloads block dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] raw96 ∗
      MkSlicePayloads block dq rest rawRest

private theorem mk_vecs_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (p : BitVec 64) (mk : ProtoMessageKeyData) :
    (RustVecU8Own block p dq mk.cipherKey ∗ RustVecU8Own block (p + 24#64) dq mk.macKey ∗
      RustVecU8Own block (p + 48#64) dq mk.iv ∗ RustVecU8Own block (p + 72#64) dq mk.seed) =
    RustVecU8SliceOwn block p dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] := by
  dsimp only [RustVecU8SliceOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]

private theorem mkSlice_to_raw (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (mks : List ProtoMessageKeyData) (src : BitVec 64),
      src.toNat + 104 * mks.length ≤ 2 ^ 64 →
      ProtoMessageKeySliceOwn block src dq mks ⊢
        ∃ₛ raw : List (BitVec 8),
          ⌜raw.length = 104 * mks.length⌝ ∗ ptsTo src dq raw ∗ MkSlicePayloads block dq mks raw
  | [], src, _ => by
    dsimp only [ProtoMessageKeySliceOwn, MkSlicePayloads, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    change (emp : SepProp) ⊢ ⌜0 = 0⌝ ∗ ptsTo src dq [] ∗ ⌜([] : List (BitVec 8)) = []⌝
    rw [pure_eq_emp rfl, pure_eq_emp rfl, emp_sepConj, sepConj_emp, ptsTo_nil]
    exact Entails.rfl
  | mk :: rest, src, hsrc => by
    have hrest : (src + 104#64).toNat + 104 * rest.length ≤ 2 ^ 64 := by
      by_cases hr0 : rest = []
      · subst hr0; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
        exact Nat.le_of_lt (src + 104#64).isLt
      · have hr_pos : 1 ≤ rest.length := Nat.pos_of_ne_zero (mt List.eq_nil_of_length_eq_zero hr0)
        simp only [List.length_cons] at hsrc
        rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only [ProtoMessageKeySliceOwn, ProtoMessageKeyOwn, MkSlicePayloads]
    have ih := mkSlice_to_raw block dq rest (src + 104#64) hrest
    sep_rw [ih]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rawRest => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun pad4 => ?_
    have hv := vecU8Slice_to_raw block dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] src
      (by simp only [List.length_cons] at hsrc; simp; omega)
    rw [← mk_vecs_eq] at hv
    have hp0 : ((⌜rawRest.length = 104 * rest.length⌝ ∗ ptsTo (src + 104#64) dq rawRest ∗
          MkSlicePayloads block dq rest rawRest) ∗
        (⌜src.toNat + 104 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗ RustVecU8Own block src dq mk.cipherKey ∗
          RustVecU8Own block (src + 24#64) dq mk.macKey ∗ RustVecU8Own block (src + 48#64) dq mk.iv ∗
          RustVecU8Own block (src + 72#64) dq mk.seed ∗ ptsToU32 (src + 96#64) dq mk.index ∗
          ptsTo (src + 100#64) dq pad4)) =
        (⌜src.toNat + 104 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗ ⌜rawRest.length = 104 * rest.length⌝ ∗
          (RustVecU8Own block src dq mk.cipherKey ∗ RustVecU8Own block (src + 24#64) dq mk.macKey ∗
            RustVecU8Own block (src + 48#64) dq mk.iv ∗ RustVecU8Own block (src + 72#64) dq mk.seed) ∗
          ptsToU32 (src + 96#64) dq mk.index ∗ ptsTo (src + 100#64) dq pad4 ∗
          ptsTo (src + 104#64) dq rawRest ∗ MkSlicePayloads block dq rest rawRest) := by sep_perm
    rw [hp0]; refine pure_sepConj_elim_left fun ⟨_, hpad4⟩ => pure_sepConj_elim_left fun hrawRest => ?_
    sep_rw [hv]; rw [sepExists_sepConj_left]; refine sepExists_elim fun raw96 => ?_
    have hp1 : ((⌜raw96.length = 24 * [mk.cipherKey, mk.macKey, mk.iv, mk.seed].length⌝ ∗
          ptsTo src dq raw96 ∗ VecU8SlicePayloads block dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] raw96) ∗
        ptsToU32 (src + 96#64) dq mk.index ∗ ptsTo (src + 100#64) dq pad4 ∗
        ptsTo (src + 104#64) dq rawRest ∗ MkSlicePayloads block dq rest rawRest) =
        (⌜raw96.length = 96⌝ ∗ (ptsTo src dq raw96 ∗ ptsToU32 (src + 96#64) dq mk.index ∗
            ptsTo (src + 100#64) dq pad4 ∗ ptsTo (src + 104#64) dq rawRest) ∗
          VecU8SlicePayloads block dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] raw96 ∗
          MkSlicePayloads block dq rest rawRest) := by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]; sep_perm
    rw [hp1]; refine pure_sepConj_elim_left fun hraw96 => ?_
    have ha1 := (ptsTo_append (addr := src) (dq := dq) (bs1 := raw96) (bs2 := leBytes32 mk.index) (by simp [hraw96])).symm
    have ha2 := (ptsTo_append (addr := src) (dq := dq) (bs1 := raw96 ++ leBytes32 mk.index) (bs2 := pad4) (by simp [hraw96, hpad4])).symm
    have ha3 := (ptsTo_append (addr := src) (dq := dq) (bs1 := raw96 ++ leBytes32 mk.index ++ pad4) (bs2 := rawRest)
      (by simp only [List.length_cons] at hsrc; simp [hraw96, hpad4, hrawRest]; omega)).symm
    simp only [hraw96, hpad4, AtomSep.Pure.leBytes32_length, List.length_append, Nat.reduceAdd] at ha1 ha2 ha3
    have hlen_tot : ((raw96 ++ leBytes32 mk.index ++ pad4) ++ rawRest).length = 104 * (mk :: rest).length := by
      simp [hraw96, hpad4, hrawRest, List.length_cons]; omega
    refine Entails.trans ?_ (sepExists_intro _ ((raw96 ++ leBytes32 mk.index ++ pad4) ++ rawRest))
    rw [pure_eq_emp hlen_tot, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro (fun a => ∃ₛ p, ∃ₛ r, _) raw96))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro (fun p => ∃ₛ r, _) pad4))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ rawRest))
    rw [pure_eq_emp ⟨rfl, hraw96, hpad4, hrawRest⟩, emp_sepConj]
    dsimp only [ptsToU32]; rw [← ha3, ← ha2, ← ha1]; sep_frame

private theorem mkSlice_of_raw (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (mks : List ProtoMessageKeyData) (dst : BitVec 64) (raw : List (BitVec 8)),
      dst.toNat + 104 * mks.length ≤ 2 ^ 64 →
      (ptsTo dst dq raw ∗ MkSlicePayloads block dq mks raw) ⊢ ProtoMessageKeySliceOwn block dst dq mks
  | [], dst, raw, _ => by
    dsimp only [MkSlicePayloads, ProtoMessageKeySliceOwn]
    have hp : (ptsTo dst dq raw ∗ ⌜raw = []⌝) = (⌜raw = []⌝ ∗ ptsTo dst dq raw) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hr => ?_; subst hr; rw [ptsTo_nil]; exact Entails.rfl
  | mk :: rest, dst, raw, hdst => by
    dsimp only [MkSlicePayloads, ProtoMessageKeySliceOwn]
    rw [sepExists_sepConj_right]; refine sepExists_elim fun raw96 => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun pad4 => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun rawRest => ?_
    have hp : (ptsTo dst dq raw ∗ ⌜raw = (raw96 ++ leBytes32 mk.index ++ pad4) ++ rawRest ∧
          raw96.length = 96 ∧ pad4.length = 4 ∧ rawRest.length = 104 * rest.length⌝ ∗
        VecU8SlicePayloads block dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] raw96 ∗
        MkSlicePayloads block dq rest rawRest) =
        (⌜raw = (raw96 ++ leBytes32 mk.index ++ pad4) ++ rawRest ∧
          raw96.length = 96 ∧ pad4.length = 4 ∧ rawRest.length = 104 * rest.length⌝ ∗
          ptsTo dst dq raw ∗ VecU8SlicePayloads block dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] raw96 ∗
          MkSlicePayloads block dq rest rawRest) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun ⟨hraw_eq, hraw96, hpad4, hrawRest⟩ => ?_; subst hraw_eq
    have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by simp only [List.length_cons] at hdst; omega
    have hrest : (dst + 104#64).toNat + 104 * rest.length ≤ 2 ^ 64 := by
      by_cases hr0 : rest = []
      · subst hr0; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (dst + 104#64).isLt
      · have hr_pos : 1 ≤ rest.length := Nat.pos_of_ne_zero (mt List.eq_nil_of_length_eq_zero hr0)
        simp only [List.length_cons] at hdst
        rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have ha3 := ptsTo_append (addr := dst) (dq := dq) (bs1 := raw96 ++ leBytes32 mk.index ++ pad4) (bs2 := rawRest)
      (by simp only [List.length_cons] at hdst; simp [hraw96, hpad4, hrawRest]; omega)
    have ha2 := ptsTo_append (addr := dst) (dq := dq) (bs1 := raw96 ++ leBytes32 mk.index) (bs2 := pad4) (by simp [hraw96, hpad4])
    have ha1 := ptsTo_append (addr := dst) (dq := dq) (bs1 := raw96) (bs2 := leBytes32 mk.index) (by simp [hraw96])
    simp only [hraw96, hpad4, AtomSep.Pure.leBytes32_length, List.length_append, Nat.reduceAdd] at ha1 ha2 ha3
    rw [ha3, ha2, ha1]
    have hv := vecU8Slice_of_raw block dq [mk.cipherKey, mk.macKey, mk.iv, mk.seed] dst raw96 (by simp; omega)
    rw [← mk_vecs_eq] at hv
    have ih := mkSlice_of_raw block dq rest (dst + 104#64) rawRest hrest
    have hpack_mk : (RustVecU8Own block dst dq mk.cipherKey ∗ RustVecU8Own block (dst + 24#64) dq mk.macKey ∗
        RustVecU8Own block (dst + 48#64) dq mk.iv ∗ RustVecU8Own block (dst + 72#64) dq mk.seed ∗
        ptsTo (dst + 96#64) dq (leBytes32 mk.index) ∗ ptsTo (dst + 100#64) dq pad4) ⊢
        ProtoMessageKeyOwn block dst dq mk := by
      dsimp only [ProtoMessageKeyOwn, ptsToU32]; refine Entails.trans ?_ (sepExists_intro _ pad4)
      rw [pure_eq_emp ⟨hdst104, hpad4⟩, emp_sepConj]; sep_frame
    sep_rw [hv]; sep_rw [ih]; sep_rw [hpack_mk]; sep_frame

private theorem reaches_at_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} (h : P ⊢ Q) : Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.mono_pre h (Reaches.refl onExit pc Q)

private theorem simdCsEq_after_call {r0 r1 rPre rPost : MachineRegs}
    (h1 : SimdCsEq r0 r1) (hcsp : CalleeSavedPreserved rPre rPost)
    (h8 : rPre.simd.v8 = r1.simd.v8 := by rfl) (h9 : rPre.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : rPre.simd.v10 = r1.simd.v10 := by rfl) (h11 : rPre.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : rPre.simd.v12 = r1.simd.v12 := by rfl) (h13 : rPre.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : rPre.simd.v14 = r1.simd.v14 := by rfl) (h15 : rPre.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 rPost :=
  simdCsEq_step (simdCsEq_v8_15 h1 h8 h9 h10 h11 h12 h13 h14 h15) hcsp

private theorem pack_new_mk104 (block : BitVec 64 → Nat → SepProp) (mkBuf seedBuf : BitVec 64)
    (kNew : MessageKeyGenerator) (pad4 : List (BitVec 8)) (hbnd : mkBuf.toNat + 104 ≤ 2 ^ 64)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) :
    (ptsTo mkBuf .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (mkBuf + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (mkBuf + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
      ptsTo (mkBuf + 48#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (mkBuf + 64#64) .full (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 32#64) 0)) ∗
      ptsTo (mkBuf + 80#64) .full (leBytes64 seedBuf ++ leBytes64 32#64) ∗
      ptsToU32 (mkBuf + 96#64) .full kNew.counter ∗ ptsTo (mkBuf + 100#64) .full pad4 ∗
      ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32) ⊢
    ProtoMessageKeyOwn block mkBuf .full (.ofGenerator kNew) := by
  have hq64 : leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 32#64) 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by decide
  rw [hq64, ← ptsToU64_pair_eq mkBuf 0#64 1#64, ← ptsToU64_pair_eq (mkBuf + 16#64) 0#64 0#64,
      ← ptsToU64_pair_eq (mkBuf + 32#64) 1#64 0#64, ← ptsToU64_pair_eq (mkBuf + 48#64) 0#64 1#64,
      ← ptsToU64_pair_eq (mkBuf + 64#64) 0#64 32#64, ← ptsToU64_pair_eq (mkBuf + 80#64) seedBuf 32#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hempty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own block p .full [] := fun p hp24 => by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [List.length_nil, ↓reduceIte]
    rw [pure_eq_emp ⟨hp24, Nat.le_refl _, by decide, by decide, by decide⟩, emp_sepConj]; sep_frame
  have hv0 := hempty mkBuf (by omega)
  have hv24 := hempty (mkBuf + 24#64) (by bv_omega)
  have hv48 := hempty (mkBuf + 48#64) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv24 hv48
  have hv72 : (ptsToU64 (mkBuf + 72#64) .full 32#64 ∗ ptsToU64 (mkBuf + 80#64) .full seedBuf ∗
      ptsToU64 (mkBuf + 88#64) .full 32#64 ∗ ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32) ⊢
      RustVecU8Own block (mkBuf + 72#64) .full kNew.seed := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 32); refine Entails.trans ?_ (sepExists_intro _ seedBuf)
    have hp24 : (mkBuf + 72#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have h32_ne0 : ¬ (32 : Nat) = 0 := by decide
    simp only [h32_ne0, hsLen, Nat.sub_self, ptsToUninit_zero, emp_sepConj, ↓reduceIte,
      BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by simpa [BitVec.add_assoc] using hp24, Nat.le_refl _, by decide, hsNe, hsBnd⟩, emp_sepConj]
    change (ptsToU64 (mkBuf + 72#64) .full 32#64 ∗ ptsToU64 (mkBuf + 80#64) .full seedBuf ∗
      ptsToU64 (mkBuf + 88#64) .full 32#64 ∗ ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32) ⊢
      ptsToU64 (mkBuf + 72#64) .full 32#64 ∗ ptsToU64 (mkBuf + 80#64) .full seedBuf ∗
      ptsToU64 (mkBuf + 88#64) .full 32#64 ∗ (ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32)
    sep_frame
  dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hbnd, hpad4⟩, emp_sepConj]; sep_rw [hv0, hv24, hv48, hv72]; sep_frame

/-! ## 2. `+0x3cc .. +0x428` (via `+0x4f8`): Capacity Check, `memmove`, & Prepend `kNew` -/

private theorem mk_slot104_split (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
        ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 4) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := (p + 16#64) + 16#64) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := ((p + 16#64) + 16#64) + 16#64) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (addr := (((p + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := ((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private def PrependFixedPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs) (spF elemPtr mkBuf' : BitVec 64)
    (ch : ReceiverChain) (kNew : MessageKeyGenerator) (mkCap' pa' sa' stackRem : Nat) : SepProp :=
  ∃ₛ rOut : MachineRegs,
    ⌜rOut.sp = spF ∧ rOut.x29 = spF + 384#64 ∧ rOut.x19 = 1#64 ∧ rOut.x21 = rIn.x21 ∧
      rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧ rOut.x25 = elemPtr ∧
      rOut.x26 = BitVec.ofNat 64 ch.messageKeys.length ∧ rOut.x27 = rIn.x27 ∧
      rOut.pstate = AtomSep.subPState (BitVec.ofNat 64 ch.messageKeys.length) 1999#64 ∧
      SimdCsEq rb0 rOut⌝ ∗
    regsOwn rOut ∗ StackBelow spF stackRem ∗ ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
    ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap') ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf' ∗
    ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 (ch.messageKeys.length + 1)) ∗
    ProtoMessageKeySliceOwn m.Block mkBuf' .full ((kNew :: ch.messageKeys).map .ofGenerator) ∗
    ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
      (104 * (mkCap' - (ch.messageKeys.length + 1))) ∗
    m.Block mkBuf' (104 * mkCap') ∗ m.Heap pa' sa'

set_option maxHeartbeats 400000 in
/-- Writes `kNew` into the front `104`-byte slot at `mkBuf'` (`+0x3f8 .. +0x428`). -/
private theorem mk_write_front_3f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr mkBuf' seedBuf : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap' pa' sa' stackRem : Nat) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hsp_al : spF.toNat % 16 = 0) (_hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hmkBnd' : mkBuf'.toNat + 104 * mkCap' ≤ 2 ^ 64) (hmkLe' : ch.messageKeys.length + 1 ≤ mkCap')
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rIn.sp = spF) (hfp : rIn.x29 = spF + 384#64) (hx19 : rIn.x19 = 1#64) (hx20 : rIn.x20 = seedBuf)
    (hx24 : rIn.x24 = mkBuf') (hx25 : rIn.x25 = elemPtr) (hx26 : rIn.x26 = BitVec.ofNat 64 ch.messageKeys.length)
    (hw28 : rIn.x28.truncate 32 = kNew.counter) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x3f8#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap') ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf' ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ptsToUninit mkBuf' 104 ∗
        ProtoMessageKeySliceOwn m.Block (mkBuf' + 104#64) .full (ch.messageKeys.map .ofGenerator) ∗
        ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
          (104 * (mkCap' - (ch.messageKeys.length + 1))) ∗
        m.Block mkBuf' (104 * mkCap') ∗ ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32 ∗ m.Heap pa' sa')
      (PrependFixedPost m rb0 rIn spF elemPtr mkBuf' ch kNew mkCap' pa' sa' stackRem) := by
  unfold ReachesAt PrependFixedPost
  have hmk104 : mkBuf'.toNat + 104 ≤ 2 ^ 64 := by omega
  rw [mk_slot104_split mkBuf']
  refine reaches_mat_uninit (mkBuf' + 100#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  have hrIn : rIn = { rIn with sp := spF, x24 := mkBuf', x25 := elemPtr } := by
    cases rIn; dsimp only at *; rw [hsp, hx24, hx25]
  rw [hrIn]
  sym_steps to 0x428
  sym_bind_regs rEnd
  have hlen_add : BitVec.ofNat 64 ch.messageKeys.length + 1#64 =
      BitVec.ofNat 64 (ch.messageKeys.length + 1) := by bv_omega
  have hp_new := pack_new_mk104 m.Block mkBuf' seedBuf kNew pad4 hmk104 hsLen hsNe hsBnd hpad4
  refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rEnd))
  dsimp only [rEnd]
  rw [hx19, hx20, hx26, hw28, hlen_add,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
  rw [pure_eq_emp ⟨rfl, hfp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsimd⟩, emp_sepConj]
  sep_rw [hp_new]
  dsimp only [List.map, ProtoMessageKeySliceOwn]
  sep_frame

set_option maxHeartbeats 400000 in
/-- Shifts non-empty `ch.messageKeys` right by `104` B via `memmove` (`+0x3e4 .. +0x3f8`) and
continues through `mk_write_front_3f8` (`+0x3f8 .. +0x428`). -/
private theorem mk_shift_and_write_3e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr mkBuf' seedBuf : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap' pa' sa' stackRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hpos : 1 ≤ ch.messageKeys.length) (hmkLe' : ch.messageKeys.length + 1 ≤ mkCap')
    (hmk104_63 : 104 * mkCap' < 2 ^ 63) (hmkBnd' : mkBuf'.toNat + 104 * mkCap' ≤ 2 ^ 64)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rIn.sp = spF) (hfp : rIn.x29 = spF + 384#64) (hx19 : rIn.x19 = 1#64) (hx20 : rIn.x20 = seedBuf)
    (hx24 : rIn.x24 = mkBuf') (hx25 : rIn.x25 = elemPtr) (hx26 : rIn.x26 = BitVec.ofNat 64 ch.messageKeys.length)
    (hw28 : rIn.x28.truncate 32 = kNew.counter) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x3e4#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap') ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf' ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn m.Block mkBuf' .full (ch.messageKeys.map .ofGenerator) ∗
        ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap' - ch.messageKeys.length)) ∗
        m.Block mkBuf' (104 * mkCap') ∗ ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32 ∗ m.Heap pa' sa')
      (PrependFixedPost m rb0 rIn spF elemPtr mkBuf' ch kNew mkCap' pa' sa' stackRem) := by
  unfold ReachesAt PrependFixedPost
  have hven3f4 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x3f4
  have hsp_in_al : rIn.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  -- Split first `104` B from trailing `ptsToUninit` and relocate existing slice `mkBuf'` -> `mkBuf' + 104`
  have hu_split :
      ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
        (104 * (mkCap' - ch.messageKeys.length)) =
      (ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * ch.messageKeys.length)) 104 ∗
        ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
          (104 * (mkCap' - (ch.messageKeys.length + 1)))) := by
    have hu := ptsToUninit_add (addr := mkBuf' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
      (m := 104) (n := 104 * (mkCap' - (ch.messageKeys.length + 1))) (by omega)
    have hp : (mkBuf' + BitVec.ofNat 64 (104 * ch.messageKeys.length)) + 104#64 =
        mkBuf' + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)) := by bv_omega
    have hn : 104 + 104 * (mkCap' - (ch.messageKeys.length + 1)) =
        104 * (mkCap' - ch.messageKeys.length) := by omega
    rw [hp, hn] at hu; exact hu
  sep_rw [Entails.of_eq hu_split]
  refine reaches_mat_uninit (mkBuf' + BitVec.ofNat 64 (104 * ch.messageKeys.length)) 104
    (by sep_frame; exact Entails.rfl) fun u104 hu104 => ?_
  have hrel := reloc_protoMessageKeySlice m.Block .full
    (ch.messageKeys.map .ofGenerator) mkBuf' (mkBuf' + 104#64)
    (by simp; bv_omega)
  dsimp only at hrel
  sep_rw [hrel]
  sym_open_inv as ⟨raw, hraw_len⟩
  rw [List.length_map] at hraw_len
  have hraw_merge :
      (ptsTo mkBuf' .full raw ∗
        ptsTo (mkBuf' + BitVec.ofNat 64 (104 * ch.messageKeys.length)) .full u104) =
      ptsTo mkBuf' .full (raw ++ u104) := by
    have ha := ptsTo_append (addr := mkBuf') (dq := .full) (bs1 := raw) (bs2 := u104)
      (by simp [hraw_len, hu104]; omega)
    rw [hraw_len] at ha; exact ha.symm
  sep_rw [Entails.of_eq hraw_merge]
  have hrIn : rIn = { rIn with sp := spF, x24 := mkBuf', x26 := BitVec.ofNat 64 ch.messageKeys.length } := by
    cases rIn; dsimp only at *; rw [hsp, hx24, hx26]
  rw [hrIn]
  sym_steps to 0x3f4
  have hmul_tn : (BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat =
      104 * ch.messageKeys.length := by
    have hlt : 104 * ch.messageKeys.length < 2 ^ 64 := by omega
    have hb : BitVec.ofNat 64 ch.messageKeys.length *
        BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
        BitVec.ofNat 64 (104 * ch.messageKeys.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      change (ch.messageKeys.length % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ch.messageKeys.length) % 2 ^ 64
      omega
    rw [hb]; exact Nat.mod_eq_of_lt hlt
  have hm0 : mkBuf' + 104#64 = mkBuf' + BitVec.ofNat 64 104 := rfl
  have hm1 : mkBuf' = mkBuf' + BitVec.ofNat 64 0 := by bv_omega
  have hm2 : 104 + (BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤
      (raw ++ u104).length := by rw [hmul_tn]; simp [hraw_len, hu104]; omega
  have hm3 : 0 + (BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤
      (raw ++ u104).length := by rw [hmul_tn]; simp [hraw_len, hu104]
  have hm4 : (BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat < 2 ^ 63 := by
    rw [hmul_tn]; omega
  have hm5 : mkBuf'.toNat + (raw ++ u104).length ≤ 2 ^ 64 := by
    simp [hraw_len, hu104]; omega
  have hmm := hmemmove mkBuf' (raw ++ u104) 104 0
  sym_call hmm
  have hs_mm := simdCsEq_after_call hsimd ‹CalleeSavedPreserved _ _›
  rw [hmul_tn, ← hraw_len]
  obtain ⟨hws_eq, htake104⟩ := writeSlice_prepend_104 (raw := raw) (u104 := u104)
    (by omega) hu104
  rw [hws_eq]
  have hraw_split :
      ptsTo mkBuf' .full (raw.take 104 ++ raw) =
      (ptsTo mkBuf' .full (raw.take 104) ∗ ptsTo (mkBuf' + 104#64) .full raw) := by
    have ha := ptsTo_append (addr := mkBuf') (dq := .full) (bs1 := raw.take 104) (bs2 := raw)
      (by simp [htake104, hraw_len]; omega)
    rw [htake104] at ha; exact ha
  sep_rw [Entails.of_eq hraw_split]
  refine reaches_forget_ptsTo mkBuf' 104 (by sep_frame; exact Entails.rfl) htake104 ?_
  have hwand :
      (ptsTo (mkBuf' + 104#64) .full raw ∗
        (ptsTo (mkBuf' + 104#64) .full raw -∗
          ProtoMessageKeySliceOwn m.Block (mkBuf' + 104#64) .full (ch.messageKeys.map .ofGenerator))) ⊢
      ProtoMessageKeySliceOwn m.Block (mkBuf' + 104#64) .full (ch.messageKeys.map .ofGenerator) :=
    sepImp_mp_symm _ _
  sep_rw [hwand]
  sym_bind_regs r3f8
  have hw := mk_write_front_3f8 m rb0 r3f8 spF elemPtr mkBuf' seedBuf ch kNew mkCap' pa' sa' stackRem
    hcode hsp_al hf_bnd hmkBnd' hmkLe' hsLen hsNe hsBnd
    rfl hfp hx19 hx20 rfl hx25 rfl hw28 (simdCsEq_v8_15 hs_mm)
  exact Reaches.mono_pre (by sep_frame) hw

@[expose] def PrependPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap pa sa stackRem : Nat) : SepProp :=
  ∃ₛ rOut : MachineRegs, ∃ₛ mkCap' : Nat, ∃ₛ mkBuf' : BitVec 64, ∃ₛ pa' sa' : Nat,
    ⌜rOut.sp = spF ∧ rOut.x29 = spF + 384#64 ∧ rOut.x19 = 1#64 ∧ rOut.x21 = rIn.x21 ∧
      rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧ rOut.x25 = elemPtr ∧
      rOut.x26 = BitVec.ofNat 64 ch.messageKeys.length ∧ rOut.x27 = rIn.x27 ∧
      rOut.pstate = AtomSep.subPState (BitVec.ofNat 64 ch.messageKeys.length) 1999#64 ∧
      SimdCsEq rb0 rOut ∧ ¬ mkCap' = 0 ∧ ch.messageKeys.length + 1 ≤ mkCap' ∧
      mkCap' < 2 ^ 63 ∧ 104 * mkCap' < 2 ^ 63 ∧
      mkBuf' ≠ 0#64 ∧ mkBuf'.toNat % 8 = 0 ∧ mkBuf'.toNat + 104 * mkCap' ≤ 2 ^ 64 ∧
      growCredits mkCap' ≤ growCredits mkCap ∧
      pa - (growCredits mkCap - growCredits mkCap') * 1081344 ≤ pa' ∧
      sa - (growCredits mkCap - growCredits mkCap') * 36 ≤ sa'⌝ ∗
    regsOwn rOut ∗ StackBelow spF stackRem ∗ ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
    ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap') ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf' ∗
    ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 (ch.messageKeys.length + 1)) ∗
    ProtoMessageKeySliceOwn m.Block mkBuf' .full ((kNew :: ch.messageKeys).map .ofGenerator) ∗
    ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
      (104 * (mkCap' - (ch.messageKeys.length + 1))) ∗
    m.Block mkBuf' (104 * mkCap') ∗ m.Heap pa' sa'

attribute [local irreducible] growCredits

set_option maxRecDepth 8192 in
private theorem mk_grow_fresh_4f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 rIn rAt : MachineRegs)
    (spF elemPtr seedBuf mkBuf : BitVec 64)
    (ch : ReceiverChain) (kNew : MessageKeyGenerator) (pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack_f : 112 + m.mallocStackNeed ≤ stackRem) (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hlen0 : ch.messageKeys.length = 0) (hpa1 : 1081344 ≤ pa) (hsa1 : 36 ≤ sa)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rAt.sp = spF) (hfp : rAt.x29 = spF + 384#64)
    (hx19 : rAt.x19 = 1#64) (hx20 : rAt.x20 = seedBuf)
    (hx21 : rAt.x21 = rIn.x21) (hx22 : rAt.x22 = rIn.x22) (hx23 : rAt.x23 = rIn.x23)
    (hx25 : rAt.x25 = elemPtr) (hx26 : rAt.x26 = 0#64) (hx27 : rAt.x27 = rIn.x27)
    (hw28 : rAt.x28.truncate 32 = kNew.counter) (hsimd : SimdCsEq rb0 rAt) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x4f8#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64)
      (ctx ∗ regsOwn rAt ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU64 (elemPtr + 48#64) .full 0#64 ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32 ∗ m.Heap pa sa)
      (PrependPost m rb0 rIn spF elemPtr ch kNew 0 pa sa stackRem) := by
  unfold ReachesAt
  generalize hpost_eq : PrependPost m rb0 rIn spF elemPtr ch kNew 0 pa sa stackRem = postGoal
  have hven4fc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x4fc
  have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hlen0
  have ho56 : (elemPtr + 48#64) + 8#64 = elemPtr + 56#64 := by bv_omega
  have hp_f1 : (elemPtr + 48#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hpc500 : (pl.atomAddr ratchetConsumeMessageKeyAtom.id + BitVec.ofNat 64 0x4fc) + 4#64 =
      pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x500#64 := by bv_omega
  have hcred_step := growCredits_step (cap := 0) (by decide)
  have hc0 : rawVecGrowOneCap 0 = 4 := by decide
  rw [hc0] at hcred_step
  have hb1 : growCredits 4 ≤ growCredits 0 := Nat.le_of_succ_le hcred_step
  have hb2 : pa - (growCredits 0 - growCredits 4) * 1081344 ≤ pa - mallocPhysCost 416 :=
    Nat.sub_le_sub_left (Nat.le_trans mallocPhysCost_416_le (Nat.le_mul_of_pos_left 1081344 (by omega))) pa
  have hb3 : sa - (growCredits 0 - growCredits 4) * 36 ≤ sa - mallocSlotsCost 416 :=
    Nat.sub_le_sub_left (Nat.le_trans mallocSlotsCost_416_le (Nat.le_mul_of_pos_left 36 (by omega))) sa
  have hp_f3 : mallocPhysCost (104 * 4) ≤ pa := Nat.le_trans mallocPhysCost_416_le hpa1
  have hp_f4 : mallocSlotsCost (104 * 4) ≤ sa := Nat.le_trans mallocSlotsCost_416_le hsa1
  have hrAt : rAt = { rAt with sp := spF, x25 := elemPtr, x26 := 0#64 } := by
    cases rAt; dsimp only at *; rw [hsp, hx25, hx26]
  rw [hrAt]; sym_steps to 0x4fc; sym_bind_regs r4fc
  let fSpec := rawVecGrowOneFreshSpec m.Heap m.Block (elemPtr + 48#64) mkBuf 104 pa sa m.mallocStackNeed
  let fFrame := ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
    ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
    ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32
  have hok_f : AbiCallOk onExit
      (pl.callTarget ratchetConsumeMessageKeyAtom.id 0x4fc (.sym growOneChainSym false)) ctx fSpec := by
    unfold AtomSep.ObjLink.LinkPlacement.callTarget; rw [hven4fc]
    exact grow_one_chain_fresh_sym_ok m (elemPtr + 48#64) mkBuf pa sa hpl halloc hrt hm
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn r4fc ∗ StackBelow r4fc.sp stackRem ∗ fSpec.pre r4fc ∗ fFrame by
      dsimp only [fSpec, fFrame, rawVecGrowOneFreshSpec, r4fc]
      rw [pure_eq_emp ⟨rfl, hp_f1, req_416_le_max, hp_f3, hp_f4⟩, emp_sepConj, ho56]; sep_frame)
    (step_atom_call26_frameX30 (r := { offset := 0x4fc, kind := .call26, target := .sym growOneChainSym false, addend := 0 })
      (rawVecGrowOneFreshSpec_frameX30 _ _ _ _ _ _ _ _) hcode (by decide) rfl rfl rfl (by decide) (by decide)
      hsp_al hstack_f hok_f fun rb_ret hcs => ?_)
  have hs_gf := simdCsEq_after_call hsimd hcs
  have hrb_ret : rb_ret =
    { rb_ret with
      sp := spF, x19 := rAt.x19, x20 := rAt.x20, x21 := rIn.x21, x22 := rIn.x22, x23 := rIn.x23,
      x25 := elemPtr, x26 := 0#64, x27 := rIn.x27, x28 := rAt.x28, x29 := rAt.x29 } := by
    cases rb_ret
    have ⟨h19, h20, h21, h22, h23, _, h25, h26, h27, h28, h29, hsp_c, _, _, _, _, _, _, _, _⟩ := hcs
    dsimp only [r4fc] at h19 h20 h21 h22 h23 h25 h26 h27 h28 h29 hsp_c ⊢
    rw [hsp_c, h19, h20, h21.trans hx21, h22.trans hx22, h23.trans hx23, h25, h26, h27.trans hx27, h28, h29]
  rw [hpc500, hrb_ret]; dsimp only [r4fc, fSpec, fFrame, rawVecGrowOneFreshSpec]
  clear hcs r4fc fSpec fFrame hok_f hrb_ret; rw [ho56]
  sym_open_inv as ⟨newBuf, hnewNz, hnewAl16, _, hnewBnd⟩
  sym_steps to 0x3f8; sym_bind_regs r3f8
  have hp104 : ptsToUninit newBuf (104 * 4) =
      (ptsToUninit newBuf 104 ∗ ptsToUninit (newBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
        (104 * (4 - (ch.messageKeys.length + 1)))) := by
    rw [hlen0]; simpa using ptsToUninit_add (addr := newBuf) (m := 104) (n := 312) (by decide)
  have hslice_nil : ProtoMessageKeySliceOwn m.Block (newBuf + 104#64) .full (ch.messageKeys.map .ofGenerator) = emp := by
    rw [hnil]; rfl
  sep_rw [Entails.of_eq hp104]
  refine Reaches.mono_pre (by rw [hslice_nil]; sep_frame) (Reaches.mono_post ?_
    (mk_write_front_3f8 m rb0 r3f8 spF elemPtr newBuf seedBuf ch kNew 4
      (pa - mallocPhysCost 416) (sa - mallocSlotsCost 416) stackRem
      hcode hsp_al hf_bnd hnewBnd (by rw [hlen0]; decide) hsLen hsNe hsBnd
      rfl hfp hx19 hx20 rfl rfl (by dsimp only [r3f8]; simp [hlen0]) hw28 (simdCsEq_v8_15 hs_gf)))
  intro pc'; rw [← hpost_eq]; dsimp only [PrependFixedPost, PrependPost, r3f8]
  refine sepConj_mono_right _ (sepExists_mono fun rOut => ?_)
  refine Entails.trans ?_ (sepExists_intro _ 4)
  refine Entails.trans ?_ (sepExists_intro _ newBuf)
  refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 416))
  refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 416))
  sym_open_inv as ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  rw [pure_eq_emp ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
    by decide, by rw [hlen0]; decide, by decide, by decide, hnewNz, mod8_of_mod16 hnewAl16, hnewBnd,
    hb1, hb2, hb3⟩, emp_sepConj]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
/-- Full `+0x3cc .. +0x428` (`Vec<MessageKey>` capacity check, optional `grow_one` at `+0x4f8`,
optional `memmove` at `+0x3f4`, and front-slot write of `kNew`). -/
theorem mk_vec_prepend_3cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr seedBuf : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap : Nat) (mkBuf : BitVec 64) (pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack_grow : 112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stackRem)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64) (hlen2000 : ch.messageKeys.length ≤ maxMessageKeys)
    (hmkLe : ch.messageKeys.length ≤ mkCap) (hmk63 : mkCap < 2 ^ 63) (hmk104_63 : 104 * mkCap < 2 ^ 63)
    (hmkNz : mkBuf ≠ 0#64) (hmkAl : mkBuf.toNat % 8 = 0) (hmkBnd : mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64)
    (hpa_cred : growCredits mkCap * 1081344 ≤ pa) (hsa_cred : growCredits mkCap * 36 ≤ sa)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rIn.sp = spF) (hfp : rIn.x29 = spF + 384#64) (hx19 : rIn.x19 = 1#64) (hx20 : rIn.x20 = seedBuf)
    (hx25 : rIn.x25 = elemPtr) (hw28 : rIn.x28.truncate 32 = kNew.counter) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x3cc#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if mkCap = 0 then emp
         else ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) ∗
           ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
             (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap)) ∗
        ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32 ∗ m.Heap pa sa)
      (PrependPost m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem) := by
  unfold ReachesAt
  generalize hpost_eq : PrependPost m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem = postGoal
  have hven4fc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x4fc
  have hsp_in_al : rIn.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  have h2000 : maxMessageKeys = 2000 := rfl
  rw [h2000] at hlen2000
  have hpack_post : ∀ (rMid : MachineRegs) (mkCap' : Nat) (mkBuf' : BitVec 64) (pa' sa' : Nat),
      rMid.x21 = rIn.x21 → rMid.x22 = rIn.x22 → rMid.x23 = rIn.x23 → rMid.x27 = rIn.x27 →
      ¬ mkCap' = 0 → ch.messageKeys.length + 1 ≤ mkCap' →
      mkCap' < 2 ^ 63 → 104 * mkCap' < 2 ^ 63 →
      mkBuf' ≠ 0#64 → mkBuf'.toNat % 8 = 0 → mkBuf'.toNat + 104 * mkCap' ≤ 2 ^ 64 →
      growCredits mkCap' ≤ growCredits mkCap →
      pa - (growCredits mkCap - growCredits mkCap') * 1081344 ≤ pa' →
      sa - (growCredits mkCap - growCredits mkCap') * 36 ≤ sa' →
      ∀ pc' : BitVec 64,
        (⌜pc' = pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64⌝ ∗
          PrependFixedPost m rb0 rMid spF elemPtr mkBuf' ch kNew mkCap' pa' sa' stackRem) ⊢
        (⌜pc' = pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64⌝ ∗ postGoal) := by
    intro rMid mkCap' mkBuf' pa' sa' m21 m22 m23 m27 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _
    rw [← hpost_eq]; dsimp only [PrependFixedPost, PrependPost]
    refine sepConj_mono_right _ (sepExists_mono fun rOut => ?_)
    refine Entails.trans ?_ (sepExists_intro _ mkCap')
    refine Entails.trans ?_ (sepExists_intro _ mkBuf')
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    sym_open_inv as ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
    rw [m21] at e4; rw [m22] at e5; rw [m23] at e6; rw [m27] at e9
    rw [pure_eq_emp ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, emp_sepConj]
    sep_frame
  have hstack_f : 112 + m.mallocStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left m.mallocStackNeed _) 112) hstack_grow
  have hstack_r : 112 + Nat.max 64 m.reallocStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right m.mallocStackNeed _) 112) hstack_grow
  have hrIn : rIn = { rIn with sp := spF, x25 := elemPtr } := by
    cases rIn; dsimp only at *; rw [hsp, hx25]
  rw [hrIn]
  sym_steps to 0x3d8
  sym_branch hcap_eq
  · have hlen_eq_cap : ch.messageKeys.length = mkCap := by simp only [beq_iff_eq] at hcap_eq; bv_omega
    have hcred_step := growCredits_step (cap := mkCap) (by omega)
    have hpa1 : 1081344 ≤ pa := by omega
    have hsa1 : 36 ≤ sa := by omega
    by_cases hmk0 : mkCap = 0
    · subst hmk0
      simp only [↓reduceIte, emp_sepConj]
      sym_bind_regs r4f8; rw [← hpost_eq]
      exact Reaches.mono_pre (by sep_frame)
        (mk_grow_fresh_4f8 m rb0 rIn r4f8 spF elemPtr seedBuf mkBuf ch kNew pa sa stackRem
          hpl halloc hcode hrt hm hsp_al hf_bnd hstack_f helem104 hlen_eq_cap hpa1 hsa1
          hsLen hsNe hsBnd rfl hfp hx19 hx20 rfl rfl rfl rfl
          (by dsimp only [r4f8]; simp [hlen_eq_cap]) rfl hw28 (simdCsEq_v8_15 hsimd))
    · simp only [hmk0, ↓reduceIte]
      have hpos : 1 ≤ ch.messageKeys.length := by omega
      have hnewCap_pos : 4 ≤ rawVecGrowOneCap mkCap := Nat.le_max_right _ _
      have hnewCap_ge2 : 2 * mkCap ≤ rawVecGrowOneCap mkCap := Nat.le_max_left _ _
      have hnewCap_le : rawVecGrowOneCap mkCap ≤ 4000 :=
        Nat.max_le.mpr ⟨by omega, by decide⟩
      have hnewReq_le : 104 * rawVecGrowOneCap mkCap ≤ 416000 := by omega
      sep_rw [mkSlice_to_raw m.Block .full (ch.messageKeys.map .ofGenerator) mkBuf (by simp; omega)]
      sym_open_inv as ⟨raw, hraw_len⟩; rw [List.length_map] at hraw_len
      rw [← hraw_len, show 104 * (mkCap - ch.messageKeys.length) = 104 * mkCap - raw.length by omega]
      sym_steps to 0x4fc
      have hp_r1 : (elemPtr + 48#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
      have hp_r2 : 1 ≤ mkCap := by omega
      have hp_r3 : raw.length ≤ 104 * mkCap := by omega
      have hp_r4 : 104 * rawVecGrowOneCap mkCap ≤ MAX_MALLOC_REQ := Nat.le_trans hnewReq_le req_416000_le_max
      have hp_r5 : reallocPhysCost (104 * rawVecGrowOneCap mkCap) ≤ pa :=
        Nat.le_trans (reallocPhysCost_le_1081344 hnewReq_le) hpa1
      have hp_r6 : reallocSlotsCost (104 * rawVecGrowOneCap mkCap) ≤ sa :=
        Nat.le_trans (reallocSlotsCost_le_36 _) hsa1
      sym_call (grow_one_chain_grow_sym_ok m (elemPtr + 48#64) mkBuf mkCap raw pa sa hpl halloc hrt hm)
      have hs_gr := simdCsEq_after_call hsimd ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newBuf, hnewNz, hnewAl16, _, hnewBnd⟩
      sep_rw [mkSlice_of_raw m.Block .full (ch.messageKeys.map .ofGenerator) newBuf raw (by simp; omega)]
      rw [hraw_len, show 104 * rawVecGrowOneCap mkCap - 104 * ch.messageKeys.length =
          104 * (rawVecGrowOneCap mkCap - ch.messageKeys.length) by omega]
      sym_steps to 0x504
      sym_branch hcbnz
      · sym_bind_regs r3e4
        have hp_c := reallocPhysCost_le_1081344 hnewReq_le
        have hs_c := reallocSlotsCost_le_36 (104 * rawVecGrowOneCap mkCap)
        exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post
          (hpack_post r3e4 (rawVecGrowOneCap mkCap) newBuf
            (pa - reallocPhysCost (104 * rawVecGrowOneCap mkCap) + freePhysRefund (104 * mkCap))
            (sa - reallocSlotsCost (104 * rawVecGrowOneCap mkCap)) rfl rfl rfl rfl
            (by omega) (by omega) (by omega) (by omega) hnewNz (by omega) hnewBnd (by omega) (by omega) (by omega))
          (mk_shift_and_write_3e4 m rb0 r3e4 spF elemPtr newBuf seedBuf ch kNew
            (rawVecGrowOneCap mkCap)
            (pa - reallocPhysCost (104 * rawVecGrowOneCap mkCap) + freePhysRefund (104 * mkCap))
            (sa - reallocSlotsCost (104 * rawVecGrowOneCap mkCap)) stackRem
            hpl hcode hmemmove hsp_al hf_bnd hpos (by omega)
            (by omega) hnewBnd hsLen hsNe hsBnd
            rfl hfp hx19 hx20 rfl rfl rfl hw28 (simdCsEq_v8_15 hs_gr)))
      · exact absurd ((ofNat64_eq_zero_iff (by omega : ch.messageKeys.length < 2 ^ 64)).mp
          (by simpa [bne_eq_false_iff_eq] using hcbnz)) (by omega)
  · have hlt_cap : ch.messageKeys.length + 1 ≤ mkCap := by
      have hne : ch.messageKeys.length ≠ mkCap := fun heq => by rw [heq] at hcap_eq; simp at hcap_eq
      omega
    have hmk_ne0 : ¬ mkCap = 0 := by omega
    simp only [hmk_ne0, ↓reduceIte]
    sym_steps to 0x3e0
    sym_branch hcbz
    · have hz0 : ch.messageKeys.length = 0 :=
        (ofNat64_eq_zero_iff (by omega : ch.messageKeys.length < 2 ^ 64)).mp hcbz
      have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hz0
      sym_bind_regs r3f8
      have hp104 : ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap - ch.messageKeys.length)) =
          (ptsToUninit mkBuf 104 ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
            (104 * (mkCap - (ch.messageKeys.length + 1)))) := by
        rw [hz0]
        simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero]
        simpa [show 104 + 104 * (mkCap - 1) = 104 * mkCap by omega] using
          ptsToUninit_add (addr := mkBuf) (m := 104) (n := 104 * (mkCap - 1)) (by omega)
      have hslice_eq : ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) =
          ProtoMessageKeySliceOwn m.Block (mkBuf + 104#64) .full (ch.messageKeys.map .ofGenerator) := by
        rw [hnil]; rfl
      sep_rw [Entails.of_eq hp104, Entails.of_eq hslice_eq]
      exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post
        (hpack_post r3f8 mkCap mkBuf pa sa rfl rfl rfl rfl hmk_ne0 hlt_cap hmk63 hmk104_63 hmkNz hmkAl hmkBnd
          (Nat.le_refl _) (by simp) (by simp))
        (mk_write_front_3f8 m rb0 r3f8 spF elemPtr mkBuf seedBuf ch kNew mkCap pa sa stackRem
          hcode hsp_al hf_bnd hmkBnd hlt_cap hsLen hsNe hsBnd
          rfl hfp hx19 hx20 rfl rfl rfl hw28 (simdCsEq_v8_15 hsimd)))
    · have hpos : 1 ≤ ch.messageKeys.length := by
        by_contra h0; exact Bool.eq_false_iff.mp hcbz
          ((ofNat64_eq_zero_iff (by omega : ch.messageKeys.length < 2 ^ 64)).mpr (by omega))
      sym_bind_regs r3e4
      exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post
        (hpack_post r3e4 mkCap mkBuf pa sa rfl rfl rfl rfl hmk_ne0 hlt_cap hmk63 hmk104_63 hmkNz hmkAl hmkBnd
          (Nat.le_refl _) (by simp) (by simp))
        (mk_shift_and_write_3e4 m rb0 r3e4 spF elemPtr mkBuf seedBuf ch kNew mkCap pa sa stackRem
          hpl hcode hmemmove hsp_al hf_bnd hpos hlt_cap hmk104_63 hmkBnd hsLen hsNe hsBnd
          rfl hfp hx19 hx20 rfl rfl rfl hw28 (simdCsEq_v8_15 hsimd)))

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2e
