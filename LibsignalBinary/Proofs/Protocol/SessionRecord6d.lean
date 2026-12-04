/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2b
import LibsignalBinary.Proofs.Protocol.SessionRecord6b
import LibsignalBinary.Proofs.Protocol.SessionRecord6c

/-!
# `SessionRecord::deserialize` Invariants, `RecordDeserEnv`, & Tag `2` (`P055`, `Protocol.SessionRecord6d`)

Proves the pure suffix, `prev.length`, and `optSsMaxVecLen` loop invariants for `P055`, defines the
allocator-agnostic `RecordDeserEnv` interface unifying stateless `RecordDeserCodecs` and `.gib2`
pooled `DeserHeap0` / `DeserErr`, and proves `p055_tag2_at_180` (`+0x180..+0x1d8` &
`+0x54c..+0x598 -> +0x59c`) for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails
  Reaches regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right sepConj_assoc emp_sepConj sepConj_emp)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Defs (growOneVecU8Sym rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord ProstKindNonOwning
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostSkipFieldAtom prostBytesMergeVecAtom
  ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  simdCsEq_v8_15 pure_eq_emp pack_rustVecU8Src ptsToU64_pair_eq ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_forget_vec_data dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData decodeSubmessageLoop mergeLengthDelimited
  mergeSessionStructureField skipUnknownAt varintErrPhys varintErrSlots
  decodeVarint_some_drop decodeKey_some_drop mergeBytes_some_drop skipField_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn ssMaxVecLen mergeSessionStructureField_some_drop
  prostDecodeErrLe_of_err0 prostDecodeErrLe_peek_nz
  suffix_of_drop_k drop_chain prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeSubStack reaches_materialize_any reaches_forget_any uninit_split
  ofNat64_eq_zero_iff prostDecodeErrLe_of_inner0)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (reaches_forget_cursor)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeAtom sessionStructureMergeFieldAtom
  mergeRecordField rustVecU8SliceOwn_append)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (mul24_madd_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (vecU8Slice_to_raw vecU8Slice_of_raw)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  RecordDeserCodecs recordFieldGenPhys recordFieldGenSlots
  recordDecodeGenPhys recordDecodeGenSlots
  P055SavedRegs p055SavedRegs_call P055SavedArea P055Post p055_sp_facts)
open LibsignalBinary.Proofs.Protocol.SessionRecord6b (p055SavedRegs_sret)
open LibsignalBinary.Proofs.Protocol.SessionRecord6c (p055_err_push_prev_at_59c)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost genLoopCost_congr
  genLoopCost_eq_submessageLoopPhys genLoopCost_eq_submessageLoopSlots
  genDelimitedCost_eq_lengthDelimitedPhys genDelimitedCost_eq_lengthDelimitedSlots
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec
  uSubBytesMergeSpec uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec pack_mallocng_errHeap)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
attribute [local irreducible] chainMergeSubStack sessDeserSubStack

/-! ## 1. Pure Suffix, `prev.length`, & `optSsMaxVecLen` Loop Invariants -/

@[expose] def optSsMaxVecLen : Option ProtoSessionData → Nat | none => 0 | some sd => ssMaxVecLen sd

theorem optSsMaxVecLen_getD (curr : Option ProtoSessionData) :
    ssMaxVecLen (curr.getD emptySessionData) = optSsMaxVecLen curr := by cases curr <;> rfl

theorem ssSubLoop_some_drop (targetRem : Nat) :
    ∀ (fuel : Nat) (sd sd' : ProtoSessionData) (cur cur' : List (BitVec 8)),
      decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = some (sd', cur') →
      cur'.length = targetRem ∧ cur'.length ≤ cur.length ∧
      cur' = cur.drop (cur.length - cur'.length) ∧
      ssMaxVecLen sd' + cur'.length ≤ ssMaxVecLen sd + cur.length
  | 0, _, _, _, _, h => by simp [decodeSubmessageLoop] at h
  | fuel + 1, sd, sd', cur, cur', h => by
    simp only [decodeSubmessageLoop] at h; split at h
    · split at h
      · rename_i _ heq; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨heq, Nat.le_refl _, by simp, Nat.le_refl _⟩
      · cases h
    · cases hdk : decodeKey cur with
      | none => simp [hdk] at h
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩; simp only [hdk] at h
        cases hm : mergeSessionStructureField 99 sd tag wt bs1 with
        | none => simp [hm] at h
        | some q =>
          rcases q with ⟨sd1, bs2⟩; simp only [hm] at h
          obtain ⟨_, _, hk1_le, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
          obtain ⟨hbs1_len, hbs1_drop⟩ := suffix_of_drop_k hk1_le hbs1_eq
          obtain ⟨⟨_, hk2_le, hbs2_eq⟩, hss1⟩ := mergeSessionStructureField_some_drop hm
          obtain ⟨hbs2_len, hbs2_drop⟩ := suffix_of_drop_k hk2_le hbs2_eq
          obtain ⟨hbs2_cur_le, hbs2_cur_drop⟩ := drop_chain hbs1_len hbs1_drop hbs2_len hbs2_drop
          obtain ⟨hrem, hcur'_le2, hcur'_drop2, hss2⟩ := ssSubLoop_some_drop targetRem fuel sd1 sd' bs2 cur' h
          obtain ⟨hcur'_le, hcur'_drop⟩ := drop_chain hbs2_cur_le hbs2_cur_drop hcur'_le2 hcur'_drop2
          exact ⟨hrem, hcur'_le, hcur'_drop, by omega⟩

theorem mergeRecordField_some_drop
    {bs cur bs1 bs2 : List (BitVec 8)}
    {prev prev' : List (List (BitVec 8))} {curr curr' : Option ProtoSessionData}
    {tag : Nat} {wt : WireType}
    (hcur_le : cur.length ≤ bs.length) (hcur_drop : cur = bs.drop (bs.length - cur.length))
    (hdk : decodeKey cur = some ((tag, wt), bs1))
    (hm : mergeRecordField (prev, curr) tag wt bs1 = some ((prev', curr'), bs2)) :
    bs2.length < cur.length ∧ bs2.length ≤ bs.length ∧ bs2 = bs.drop (bs.length - bs2.length) ∧
    prev'.length + bs2.length ≤ prev.length + cur.length ∧
    optSsMaxVecLen curr' + bs2.length ≤ optSsMaxVecLen curr + cur.length := by
  obtain ⟨_, _, hk1_le, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
  have hbs1_lt : bs1.length < cur.length := by rw [hbs1_eq, List.length_drop]; omega
  obtain ⟨hbs1_cur_le, hbs1_cur_drop⟩ := suffix_of_drop_k hk1_le hbs1_eq
  obtain ⟨hbs1_le, hbs1_drop⟩ := drop_chain hcur_le hcur_drop hbs1_cur_le hbs1_cur_drop
  match tag with
  | 1 =>
    simp only [mergeRecordField] at hm
    cases hld : mergeLengthDelimited (mergeSessionStructureField 99) wt (curr.getD emptySessionData) bs1 with
    | none => simp [hld] at hm
    | some p =>
      rcases p with ⟨sd', r⟩; simp only [hld, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩; unfold mergeLengthDelimited at hld
      by_cases hwt : (wt == .lengthDelimited) = true
      · simp only [hwt, ↓reduceIte] at hld
        cases hdv : decodeVarint bs1 with
        | none => simp [hdv] at hld
        | some q =>
          rcases q with ⟨subLen, bsSub⟩; simp only [hdv] at hld
          by_cases hlt_sub : bsSub.length < subLen.toNat
          · simp [hlt_sub] at hld
          · simp only [hlt_sub, ↓reduceIte] at hld
            obtain ⟨_, _, hkv_le, hbsSub_eq⟩ := decodeVarint_some_drop hdv
            obtain ⟨hbsSub_le1, hbsSub_drop1⟩ := suffix_of_drop_k hkv_le hbsSub_eq
            obtain ⟨hbsSub_le, hbsSub_drop⟩ := drop_chain hbs1_le hbs1_drop hbsSub_le1 hbsSub_drop1
            obtain ⟨_, hr_le_sub, hr_drop_sub, hss⟩ := ssSubLoop_some_drop (bsSub.length - subLen.toNat) (bsSub.length + 1)
                (curr.getD emptySessionData) sd' bsSub r hld
            obtain ⟨hr_le, hr_drop⟩ := drop_chain hbsSub_le hbsSub_drop hr_le_sub hr_drop_sub
            rw [optSsMaxVecLen_getD] at hss
            exact ⟨by omega, hr_le, hr_drop, by omega, by cases curr <;> (dsimp only [optSsMaxVecLen] at hss ⊢; omega)⟩
      · simp [hwt] at hld
  | 2 =>
    simp only [mergeRecordField] at hm
    cases hmb : mergeBytes wt bs1 with
    | none => simp [hmb] at hm
    | some p =>
      rcases p with ⟨v, r⟩; simp only [hmb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨_, _, hk2_le, hr_eq⟩ := mergeBytes_some_drop hmb
      obtain ⟨hr_le1, hr_drop1⟩ := suffix_of_drop_k hk2_le hr_eq
      obtain ⟨hr_le, hr_drop⟩ := drop_chain hbs1_le hbs1_drop hr_le1 hr_drop1
      simp only [List.length_append, List.length_singleton]; exact ⟨by omega, hr_le, hr_drop, by omega, by omega⟩
  | 0 =>
    simp only [mergeRecordField] at hm
    cases hsk : skipUnknownAt 100 0 wt bs1 with
    | none => simp [hsk] at hm
    | some r =>
      simp only [hsk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨_, hk2_le, hr_eq⟩ := skipField_some_drop _ 100 0 wt bs1 r hsk
      obtain ⟨hr_le1, hr_drop1⟩ := suffix_of_drop_k hk2_le hr_eq
      obtain ⟨hr_le, hr_drop⟩ := drop_chain hbs1_le hbs1_drop hr_le1 hr_drop1
      exact ⟨by omega, hr_le, hr_drop, by omega, by omega⟩
  | n + 3 =>
    simp only [mergeRecordField] at hm
    cases hsk : skipUnknownAt 100 (n + 3) wt bs1 with
    | none => simp [hsk] at hm
    | some r =>
      simp only [hsk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨_, hk2_le, hr_eq⟩ := skipField_some_drop _ 100 (n + 3) wt bs1 r hsk
      obtain ⟨hr_le1, hr_drop1⟩ := suffix_of_drop_k hk2_le hr_eq
      obtain ⟨hr_le, hr_drop⟩ := drop_chain hbs1_le hbs1_drop hr_le1 hr_drop1
      exact ⟨by omega, hr_le, hr_drop, by omega, by omega⟩

theorem grow24_file_cap_bounds {oldCap : Nat} (hle : oldCap ≤ FILE_CAP) :
    oldCap < rawVecGrowOne24Cap oldCap ∧ rawVecGrowOne24Cap oldCap < 2 ^ 63 ∧
    24 * rawVecGrowOne24Cap oldCap < 2 ^ 63 ∧ 24 * rawVecGrowOne24Cap oldCap ≤ MAX_MALLOC_REQ := by
  dsimp only [rawVecGrowOne24Cap, Nat.max, FILE_CAP, MAX_MALLOC_REQ] at hle ⊢; omega

theorem sp0_add1040_props {sp0 : BitVec 64}
    (hal16 : sp0.toNat % 16 = 0) (hf1904 : sp0.toNat + 1904 ≤ 2 ^ 64) :
    sp0 + 1040#64 ≠ 0#64 ∧ (sp0 + 1040#64).toNat % 8 = 0 ∧
    (sp0 + 1040#64).toNat + 16 ≤ 2 ^ 64 ∧ (sp0 + 1040#64).toNat + 24 ≤ 2 ^ 64 ∧
    (sp0 + 1040#64).toNat + 368 ≤ 2 ^ 64 := by
  have hadd : (sp0 + 1040#64).toNat = sp0.toNat + 1040 := by
    rw [BitVec.toNat_add, show (1040#64 : BitVec 64).toNat = 1040 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hz => by have := congrArg BitVec.toNat hz; rw [hadd] at this; simp at this,
    by omega, by omega, by omega, by omega⟩

/-! ## 1.5. Unified `RecordDeserEnv` Interface & Exit Bridges -/

section RecordUSpecs

variable (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)

@[expose] def uSsMergeField99Spec (errHeap : Nat → Nat → Nat → SepProp) (stackNeed : Nat)
    (ssP ssS : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (tag : Nat) (wt : WireType) (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x3 = bufPtrPtr ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 99 ∧ 1 ≤ tag ∧ tag < 2 ^ 29 ∧
      bs.length ≤ FILE_CAP ∧ ssMaxVecLen sd + bs.length ≤ FILE_CAP ∧
      ssP sd tag wt bs ≤ physAvail ∧ ssS sd tag wt bs ≤ slotsAvail⌝ ∗
    SessionStructureOwn block selfPtr .full sd ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeSessionStructureField 99 sd tag wt bs with
    | some (sd', bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗ SessionStructureOwn block selfPtr .full sd' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ heap (physAvail - ssP sd tag wt bs) (slotsAvail - ssS sd tag wt bs)
    | none =>
      ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn block selfPtr .full sdErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn block 3 rb'.x0 ∗
        errHeap 2 (physAvail - ssP sd tag wt bs) (slotsAvail - ssS sd tag wt bs)

@[simp] theorem uSsMergeField99Spec_frameX16 (eh : Nat → Nat → Nat → SepProp) (sn : Nat)
    (ssP ssS : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat) (tag : Nat) (wt : WireType)
    (sp bp sl dp : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (uSsMergeField99Spec heap block eh sn ssP ssS tag wt sp bp sl dp dq sd bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField 99 sd tag wt bs <;> rfl⟩

@[simp] theorem uSsMergeField99Spec_frameX30 (eh : Nat → Nat → Nat → SepProp) (sn : Nat)
    (ssP ssS : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat) (tag : Nat) (wt : WireType)
    (sp bp sl dp : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (uSsMergeField99Spec heap block eh sn ssP ssS tag wt sp bp sl dp dq sd bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField 99 sd tag wt bs <;> rfl⟩

@[expose] def uGrow24FreshSpec (mallocSN growP growS : Nat) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + mallocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      growP ≤ physAvail ∧ growS ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 96 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr 96 ∗ block newPtr 96 ∗ heap (physAvail - growP) (slotsAvail - growS)

@[simp] theorem uGrow24FreshSpec_frameX16 (msn gp gs : Nat) (sp op : BitVec 64) (pa sa : Nat) :
    (uGrow24FreshSpec heap block msn gp gs sp op pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem uGrow24FreshSpec_frameX30 (msn gp gs : Nat) (sp op : BitVec 64) (pa sa : Nat) :
    (uGrow24FreshSpec heap block msn gp gs sp op pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def uGrow24ReallocSpec (reallocSN growP growS : Nat) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max 64 reallocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      0 < oldCap ∧ oldCap ≤ FILE_CAP ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ 24 * oldCap ∧
      growP ≤ physAvail ∧ growS ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (24 * oldCap - bs.length) ∗
    block oldPtr (24 * oldCap) ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := rawVecGrowOne24Cap oldCap; let newReq := 24 * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heap (physAvail - growP) (slotsAvail - growS)

@[simp] theorem uGrow24ReallocSpec_frameX16 (rsn gp gs : Nat) (sp op : BitVec 64) (oc : Nat) (bs : List (BitVec 8)) (pa sa : Nat) :
    (uGrow24ReallocSpec heap block rsn gp gs sp op oc bs pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem uGrow24ReallocSpec_frameX30 (rsn gp gs : Nat) (sp op : BitVec 64) (oc : Nat) (bs : List (BitVec 8)) (pa sa : Nat) :
    (uGrow24ReallocSpec heap block rsn gp gs sp op oc bs pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end RecordUSpecs

attribute [local simp]
  uSsMergeField99Spec_frameX16 uSsMergeField99Spec_frameX30
  uGrow24FreshSpec_frameX16 uGrow24FreshSpec_frameX30
  uGrow24ReallocSpec_frameX16 uGrow24ReallocSpec_frameX30

/-- Allocator-agnostic environment for `SessionRecord::deserialize` (`P055`), unifying stateless
`RecordDeserCodecs` (`m.Heap`) and `.gib2` pooled `DeserHeap0` / `DeserErr`. -/
structure RecordDeserEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physOut slotsOut : Nat) : Type 1 where
  Heap : Nat → Nat → SepProp
  ErrHeap : Nat → Nat → Nat → SepProp
  floorP : Nat
  floorS : Nat
  errP : Nat
  errS : Nat
  errPushP : Nat
  errPushS : Nat
  err72P : Nat
  err72S : Nat
  err_sum_eq : err72P + errPushP = errP ∧ err72S + errPushS = errS
  ssP : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat
  ssS : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat
  bytesP : WireType → List (BitVec 8) → Nat
  bytesS : WireType → List (BitVec 8) → Nat
  bytes_ge_err72 : ∀ wt bs, err72P ≤ bytesP wt bs ∧ err72S ≤ bytesS wt bs
  grow24P : Nat → Nat
  grow24S : Nat → Nat
  hext_m : ProtocolMergeExtDeps onExit pl ctx m
  sub_decode_varint_slice_ok : ∀ sretPtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (uSubDecodeVarintSliceSpec Heap m.Block ErrHeap m.mallocStackNeed errP errS err72P err72S sretPtr dataPtr dq bs cur pa sa)
  sub_decode_varint_slow_ok : ∀ bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
      (uSubDecodeVarintSlowSpec Heap m.Block ErrHeap m.mallocStackNeed errP errS err72P err72S bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
  sub_bytes_merge_ok : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (uSubBytesMergeSpec Heap m.Block ErrHeap m.mallocStackNeed m.reallocStackNeed m.freeStackNeed
        errPushP errPushS bytesP bytesS wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa)
  sub_skip_field_ok : ∀ wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (uSubSkipFieldSpec Heap m.Block ErrHeap m.mallocStackNeed errP errS err72P err72S wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
  merge_field_ok : ∀ tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa,
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (uSsMergeField99Spec Heap m.Block ErrHeap (512 + chainMergeSubStack 99 m) ssP ssS tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa)
  grow_24_fresh_ok : ∀ selfPtr oldPtr pa sa,
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (uGrow24FreshSpec Heap m.Block m.mallocStackNeed (grow24P 0) (grow24S 0) selfPtr oldPtr pa sa)
  grow_24_realloc_ok : ∀ selfPtr oldPtr oldCap bs pa sa,
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (uGrow24ReallocSpec Heap m.Block m.reallocStackNeed (grow24P oldCap) (grow24S oldCap) selfPtr oldPtr oldCap bs pa sa)
  exit_ok : ∀ {paCur saCur}, floorP ≤ paCur → floorS ≤ saCur →
    Heap paCur saCur ⊢ ∃ₛ pa sa : Nat, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_from_heap : ∀ {paCur saCur}, floorP + errP ≤ paCur → floorS + errS ≤ saCur →
    Heap paCur saCur ⊢ ∃ₛ pa sa : Nat,
      ⌜physOut + mallocPhysCost 72 + mallocPhysCost 128 ≤ pa ∧
       slotsOut + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_from_tier : ∀ {t errPIn errSIn}, t ≤ 2 → floorP + errPushP ≤ errPIn → floorS + errPushS ≤ errSIn →
    ErrHeap t errPIn errSIn ⊢ ∃ₛ pa sa : Nat,
      ⌜physOut + mallocPhysCost 128 ≤ pa ∧ slotsOut + mallocSlotsCost 128 ≤ sa⌝ ∗ m.Heap pa sa

section RecordEnvOps

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {physOut slotsOut : Nat}
  (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)

@[expose] def RecordDeserEnv.recordFieldP (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 => genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP wt (st.2.getD emptySessionData) bs + R.errPushP
  | 2 => R.bytesP wt bs + R.grow24P st.1.length + R.errPushP
  | _ => R.errP

@[expose] def RecordDeserEnv.recordFieldS (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 => genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS wt (st.2.getD emptySessionData) bs + R.errPushS
  | 2 => R.bytesS wt bs + R.grow24S st.1.length + R.errPushS
  | _ => R.errS

@[expose] def RecordDeserEnv.recordDecodeP (bs : List (BitVec 8)) : Nat :=
  genLoopCost mergeRecordField R.recordFieldP R.errP 0 (bs.length + 1) ([], none) bs

@[expose] def RecordDeserEnv.recordDecodeS (bs : List (BitVec 8)) : Nat :=
  genLoopCost mergeRecordField R.recordFieldS R.errS 0 (bs.length + 1) ([], none) bs

private theorem reaches_exit_aux {pc : BitVec 64} {P H F : SepProp} {post : BitVec 64 → SepProp}
    {reqP reqS : Nat} (hex : P ⊢ H ∗ F)
    (hstep : H ⊢ ∃ₛ pa sa : Nat, ⌜reqP ≤ pa ∧ reqS ≤ sa⌝ ∗ m.Heap pa sa)
    (hk : ∀ paE saE, reqP ≤ paE → reqS ≤ saE → Reaches onExit pc (m.Heap paE saE ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hex (sepConj_mono_left F hstep)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun paE => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun saE => ?_
  rw [sepConj_assoc]; exact Reaches.pure_left fun ⟨h1, h2⟩ => hk paE saE h1 h2

theorem reaches_exit_ok {pc : BitVec 64} {paCur saCur : Nat} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hex : P ⊢ R.Heap paCur saCur ∗ F) (hp : R.floorP ≤ paCur) (hs : R.floorS ≤ saCur)
    (hk : ∀ paE saE, physOut ≤ paE → slotsOut ≤ saE → Reaches onExit pc (m.Heap paE saE ∗ F) post) :
    Reaches onExit pc P post := reaches_exit_aux hex (R.exit_ok hp hs) hk

theorem reaches_exit_err_heap {pc : BitVec 64} {paCur saCur : Nat} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hex : P ⊢ R.Heap paCur saCur ∗ F) (hp : R.floorP + R.errP ≤ paCur) (hs : R.floorS + R.errS ≤ saCur)
    (hk : ∀ paE saE, physOut + mallocPhysCost 72 + mallocPhysCost 128 ≤ paE →
      slotsOut + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ saE →
      Reaches onExit pc (m.Heap paE saE ∗ F) post) :
    Reaches onExit pc P post := reaches_exit_aux hex (R.exit_err_from_heap hp hs) hk

theorem reaches_exit_err_tier {pc : BitVec 64} {t errPIn errSIn : Nat} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hex : P ⊢ R.ErrHeap t errPIn errSIn ∗ F) (ht : t ≤ 2)
    (hp : R.floorP + R.errPushP ≤ errPIn) (hs : R.floorS + R.errPushS ≤ errSIn)
    (hk : ∀ paE saE, physOut + mallocPhysCost 128 ≤ paE → slotsOut + mallocSlotsCost 128 ≤ saE →
      Reaches onExit pc (m.Heap paE saE ∗ F) post) :
    Reaches onExit pc P post := reaches_exit_aux hex (R.exit_err_from_tier ht hp hs) hk

end RecordEnvOps

private theorem mono_r4 {A B C D P Q : SepProp} (h : P ⊢ Q) : (A ∗ B ∗ C ∗ D ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h)))
private theorem mono_r5 {A B C D E P Q : SepProp} (h : P ⊢ Q) : (A ∗ B ∗ C ∗ D ∗ E ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ Q) :=
  sepConj_mono_right _ (mono_r4 h)

section OfCodecs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)
  {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
  {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
  (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
  (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n) (hb72_s : mallocSlotsCost 72 ≤ bSlots)
  (physOut slotsOut : Nat)

/-- Instantiates `RecordDeserEnv` from a stateless `RecordDeserCodecs` bundle (`m.Heap`). -/
def RecordDeserEnv.ofCodecs : RecordDeserEnv onExit pl ctx m physOut slotsOut where
  Heap := m.Heap; ErrHeap := fun _ ep es => ∃ₛ pa sa : Nat, ⌜ep ≤ pa ∧ es ≤ sa⌝ ∗ m.Heap pa sa
  floorP := physOut; floorS := slotsOut; errP := varintErrPhys; errS := varintErrSlots
  errPushP := mallocPhysCost 128; errPushS := mallocSlotsCost 128
  err72P := mallocPhysCost 72; err72S := mallocSlotsCost 72; err_sum_eq := ⟨rfl, rfl⟩
  ssP := ssPhys; ssS := ssSlots; bytesP := fun _ bs => bPhys bs.length; bytesS := fun _ _ => bSlots
  bytes_ge_err72 := fun _ bs => ⟨hb72_p bs.length, hb72_s⟩
  grow24P := gPhys; grow24S := gSlots; hext_m := rc.mergeExt
  sub_decode_varint_slice_ok := fun sretPtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_decode_varint_slice_ok rc.mergeExt.prost sretPtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionMerge3b.subDecodeVarintSliceSpec, uSubDecodeVarintSliceSpec]
      cases decodeVarint cur with
      | some _ => exact Entails.rfl
      | none => exact sepExists_mono fun _ => sepExists_mono fun _ => sepConj_mono_right _ (mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _)))
  sub_decode_varint_slow_ok := fun bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_decode_varint_slow_ok rc.mergeExt bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionMerge3b.subDecodeVarintSlowSpec, uSubDecodeVarintSlowSpec]
      cases decodeVarint cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  sub_bytes_merge_ok := fun wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (rc.bytes_merge_ok wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa)
    · dsimp only [SessionRecord6a.subBytesMergeGenSpec, uSubBytesMergeSpec, CodecsProstSpecs.prostBytesMergeSubStack, AutoArm64W1S7Defs.uAllocStack]
      exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionRecord6a.subBytesMergeGenSpec, uSubBytesMergeSpec]
      cases mergeBytes wt cur with
      | some _ =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨hr0, hp', hs', hle', hdrop'⟩ =>
            pure_sepConj_intro_left ⟨hr0, hle', hdrop'⟩ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hp' hs'))))
      | none =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨_, _, _, _⟩ => mono_r5 (pack_mallocng_errHeap m (by omega) (by omega))
  sub_skip_field_ok := fun wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_skip_field_ok rc.mergeExt.prost wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionMerge3b.subSkipFieldSpec, uSubSkipFieldSpec]
      cases skipUnknownAt subDepth tag wt cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  merge_field_ok := fun tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (rc.merge_field_ok tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa)
    · exact Nat.le_refl _
    · dsimp only [SessionRecord6a.sessionStructureMergeFieldGenSpec, uSsMergeField99Spec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, ht1, ht29, hbs, hss, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, ht1, ht29, by decide, by decide,
          by unfold FILE_CAP at hbs; unfold PROTO_LEN_CAP; omega,
          by unfold FILE_CAP at hss; unfold PROTO_LEN_CAP; omega, hp, hs⟩ Entails.rfl
    · dsimp only [SessionRecord6a.sessionStructureMergeFieldGenSpec, uSsMergeField99Spec]
      cases mergeSessionStructureField 99 sd tag wt bs with
      | some _ =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨hr0, hp', hs'⟩ =>
            pure_sepConj_intro_left hr0 (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hp' hs'))))
      | none =>
        exact sepExists_mono fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨hp', hs'⟩ => mono_r5 (pack_mallocng_errHeap m hp' hs')
  grow_24_fresh_ok := fun selfPtr oldPtr pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) (rc.grow_fresh_ok selfPtr oldPtr pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionRecord6a.growVec24FreshGenSpec, uGrow24FreshSpec]
      exact sepExists_mono fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
        pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hp', hs'⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (mono_r4 (m.Heap_mono hp' hs'))
  grow_24_realloc_ok := fun selfPtr oldPtr oldCap bs pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) (rc.grow_realloc_ok selfPtr oldPtr oldCap bs pa sa)
    · exact Nat.le_refl _
    · dsimp only [SessionRecord6a.growVec24ReallocGenSpec, uGrow24ReallocSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hpos, hfc, hop, hbs, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, hpos, hop, hbs, (grow24_file_cap_bounds hfc).2.2.2, hp, hs⟩ Entails.rfl
    · dsimp only [SessionRecord6a.growVec24ReallocGenSpec, uGrow24ReallocSpec]
      exact sepExists_mono fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
        pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hp', hs'⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (mono_r5 (m.Heap_mono hp' hs'))
  exit_ok := fun hp hs => pack_mallocng_errHeap m hp hs
  exit_err_from_heap := fun hp hs => pack_mallocng_errHeap m (by unfold varintErrPhys at hp; omega) (by unfold varintErrSlots at hs; omega)
  exit_err_from_tier := fun _ hp hs => sepExists_elim fun _ => sepExists_elim fun _ =>
    pure_sepConj_elim_left fun ⟨_, _⟩ => pack_mallocng_errHeap m (by omega) (by omega)

theorem ofCodecs_Heap : (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).Heap = m.Heap := by rfl
theorem ofCodecs_floorP : (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).floorP = physOut := by rfl
theorem ofCodecs_floorS : (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).floorS = slotsOut := by rfl

theorem ofCodecs_recordDecodeP_eq (bs : List (BitVec 8)) :
    (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).recordDecodeP bs =
      recordDecodeGenPhys ssPhys bPhys gPhys bs := by
  unfold RecordDeserEnv.recordDecodeP recordDecodeGenPhys
  refine (genLoopCost_congr mergeRecordField (fun _ tag _ _ => ?_) varintErrPhys 0 _ _ bs).trans
    (genLoopCost_eq_submessageLoopPhys mergeRecordField _ 0 _ _ bs)
  unfold RecordDeserEnv.recordFieldP recordFieldGenPhys; dsimp only [RecordDeserEnv.ofCodecs]
  match tag with | 1 => exact congrArg (· + mallocPhysCost 128) (genDelimitedCost_eq_lengthDelimitedPhys _ _ _ _ _) | 2 | 0 | _ + 3 => rfl

theorem ofCodecs_recordDecodeS_eq (bs : List (BitVec 8)) :
    (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).recordDecodeS bs =
      recordDecodeGenSlots ssSlots bSlots gSlots bs := by
  unfold RecordDeserEnv.recordDecodeS recordDecodeGenSlots
  refine (genLoopCost_congr mergeRecordField (fun _ tag _ _ => ?_) varintErrSlots 0 _ _ bs).trans
    (genLoopCost_eq_submessageLoopSlots mergeRecordField _ 0 _ _ bs)
  unfold RecordDeserEnv.recordFieldS recordFieldGenSlots; dsimp only [RecordDeserEnv.ofCodecs]
  match tag with | 1 => exact congrArg (· + mallocSlotsCost 128) (genDelimitedCost_eq_lengthDelimitedSlots _ _ _ _ _) | 2 | 0 | _ + 3 => rfl

end OfCodecs

/-! ## 2. Tag `2` (`previous_sessions: Vec<Vec<u8>>`) Handler (`+0x180..+0x1d8`, `+0x54c..+0x598`) -/

set_option maxHeartbeats 400000 in
/-- Unified Tag `2` (`previous_sessions`) arm at `+0x180` parameterized over `RecordDeserEnv`. -/
theorem p055_tag2_at_180 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut) (rb0 : MachineRegs) (wt : WireType)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs bs1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData)) (q0Bs : List (BitVec 8))
    (paCur saCur : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64) (hq0 : q0Bs.length = 16)
    (hprev_cap : prev.length ≤ FILE_CAP) (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_in : R.recordFieldP (prev, curr) 2 wt bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 2 wt bs1 ≤ saCur)
    (herr_none : mergeRecordField (prev, curr) 2 wt bs1 = none → optRes = none)
    (herr_pa : mergeRecordField (prev, curr) 2 wt bs1 = none → R.floorP ≤ paCur - R.recordFieldP (prev, curr) 2 wt bs1)
    (herr_sa : mergeRecordField (prev, curr) 2 wt bs1 = none → R.floorS ≤ saCur - R.recordFieldS (prev, curr) 2 wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat) (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64) (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hk_ok : ∀ (rOk : MachineRegs) (valBs bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 2 wt bs1 = some ((prev ++ [valBs], curr), bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
      P055SavedRegs rb0 rOk → rOk.x21 = rb0.sp - 1904#64 + 1040#64 →
      rOk.x22 = 1#64 → rOk.x23 = 24#64 → rOk.x24 = 8#64 → rOk.x25 = vecNoneNicheWord →
      paCur - R.recordFieldP (prev, curr) 2 wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 2 wt bs1 ≤ saNext →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x1ec#64)
        (ctx ∗ regsOwn rOk ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          SessionRecordRawOwn m.Block (sp0 + 1040#64) .full (prev ++ [valBs]) curr ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64) (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paNext saNext)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x180#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64) (slicePtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbounds := sessDeserSubStack_bounds m; have h1904_eq := hbounds.1
  have hst_bm : 224 + (176 + AutoArm64W1S7Defs.uAllocStack m.mallocStackNeed m.reallocStackNeed m.freeStackNeed) ≤ sessDeserSubStack m := hbounds.2.2.2.2.1
  have hst_from := hbounds.2.2.2.2.2.2.2.2.1; have hst_gf := hbounds.2.2.2.2.2.2.2.2.2.2.1
  have hst_gr := hbounds.2.2.2.2.2.2.2.2.2.2.2.1; have hst_free := hbounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  obtain ⟨h1040_nz, h1040_al, h1040_16, h1040_24, h1040_368⟩ := sp0_add1040_props hsp_al' hf1904
  have hv198 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x198
  have hv1b4 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x1b4
  have hv56c := hpl.no_veneers sessionRecordDeserializeAtom.id 0x56c
  have hv594 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x594
  have hb1408_48 : (sp0 + 1408#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1408#64 : BitVec 64).toNat = 1408 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb1784_24 : (sp0 + 1784#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1784#64 : BitVec 64).toNat = 1784 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have ho1792 : (sp0 + 1784#64) + 8#64 = sp0 + 1792#64 := by rw [BitVec.add_assoc]; rfl
  have ho1800 : (sp0 + 1784#64) + 16#64 = sp0 + 1800#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := sretPtr, x21 := sp0 + 1040#64,
      x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx0 hx21 hx22 hx23 hx24 hx25 ⊢
    subst hsp_r hx29_r hx0 hx21 hx22 hx23 hx24 hx25; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x184; sym_branch hne_ld
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by subst h; simp [WireType.toNat] at hne_ld
    have hmrf_n : mergeRecordField (prev, curr) 2 wt bs1 = none := by simp [mergeRecordField, mergeBytes, hwt_ne]
    have hres_n := herr_none hmrf_n; have hpa_out_n := herr_pa hmrf_n; have hsa_out_n := herr_sa hmrf_n
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in hpa_out_n hsa_out_n
    obtain ⟨hb72p, hb72s⟩ := R.bytes_ge_err72 wt bs1
    refine reaches_exit_err_heap R (by sep_frame; exact Entails.rfl)
      (by clear *- hsumP hb72p hpa_in hpa_out_n; omega) (by clear *- hsumS hb72s hsa_in hsa_out_n; omega)
      fun paE saE hpaE hsaE => ?_
    refine reaches_forget_cursor (sp0 + 1776#64) (sp0 + 1024#64) _ bs1 (by sep_frame; exact Entails.rfl) ?_
    rw [show ptsToUninit (sp0 + 1408#64) 368 = ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 1 ∗
          ptsToUninit (sp0 + 1417#64) 1 ∗ ptsToUninit (sp0 + 1418#64) 38 ∗ ptsToUninit (sp0 + 1456#64) 320 by
        rw [uninit_split sp0 1408 8 1776 (by decide) (by omega), uninit_split sp0 1416 1 1776 (by decide) (by omega),
            uninit_split sp0 1417 1 1776 (by decide) (by omega), uninit_split sp0 1418 38 1776 (by decide) (by omega)]]
    refine reaches_materialize_any (sp0 + 1418#64) 38 (by sep_frame; exact Entails.rfl) fun tail38 ht38 => ?_
    sym_steps to 0x56c
    let kw : BitVec 64 := 0x8000000000000006#64
    let bWt : BitVec 8 := BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)
    let bExp : BitVec 8 := BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64))
    let tail40 : List (BitVec 8) := [bWt, bExp] ++ tail38
    have hjoin48 : (ptsTo (sp0 + 1408#64) .full (leBytes64 kw) ∗ ptsTo (sp0 + 1416#64) .full [bWt] ∗
        ptsTo (sp0 + 1417#64) .full [bExp] ∗ ptsTo (sp0 + 1418#64) .full tail38) =
        ptsTo (sp0 + 1408#64) .full (leBytes64 kw ++ tail40) := by
      dsimp only [tail40]; symm
      rw [ptsTo_append (bs1 := leBytes64 kw) (bs2 := [bWt, bExp] ++ tail38) (by simp [ht38]),
          show [bWt, bExp] ++ tail38 = [bWt] ++ ([bExp] ++ tail38) from rfl,
          ptsTo_append (bs1 := [bWt]) (bs2 := [bExp] ++ tail38) (by simp [ht38]),
          ptsTo_append (bs1 := [bExp]) (bs2 := tail38) (by simp [ht38])]
      simp only [Carbon.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hjoin48]
    have ht40 : tail40.length = 40 := by dsimp only [tail40]; simp [ht38]
    have hno := prostKindNonOwning_of_word tail40 ht40 (k := 6) (by decide) rfl
    have hpure_fr : sp0 + 1408#64 = sp0 + 1408#64 ∧ (sp0 + 1408#64).toNat + 48 ≤ 2 ^ 64 ∧
        (leBytes64 kw ++ tail40).length = 48 ∧ 8 + tail40.length = 48 ∧
        mallocPhysCost 72 ≤ paE ∧ mallocSlotsCost 72 ≤ saE := ⟨rfl, hb1408_48, by simp [ht40], by omega, by omega, by omega⟩
    sym_call (R.hext_m.prost_err_from_ok (sp0 + 1408#64) .full (leBytes64 kw ++ tail40) paE saE)
    have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
    sym_steps to 0x59c; sym_bind_regs r59c
    sep_rw [prostDecodeErrLe_of_inner0 m.Block 3 r59c.x0 (leBytes64 kw ++ tail40) hno]
    refine reaches_forget_any (sp0 + 1408#64) (leBytes64 kw ++ tail40) 48 (by simp [tail40, ht38]) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (uninit_split sp0 1408 48 1776 (by decide) (by omega)).symm]
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
      (p055_err_push_prev_at_59c (r := r59c) m R.hext_m rb0 sretPtr slicePtr r59c.x0 dqSlice bs prev curr optRes q0Bs
        (sp0 + 1024#64) (paE - mallocPhysCost 72) (saE - mallocSlotsCost 72) physOut slotsOut
        hsp0 hsp_sn hsret368 hq0 hres_n (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        (by clear *- hpaE; omega) (by clear *- hsaE; omega)
        hpl hcode halloc hro hrt hm (p055SavedRegs_sret r59c hs1 hx8_rb0) hx8_rb0 rfl)
  · have hwt_eq : wt = .lengthDelimited := by cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in
    rw [uninit_split sp0 1784 16 1808 (by decide) (by omega)]
    sym_steps to 0x198
    have hpack_empty_v : (ptsTo (sp0 + 1784#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
        ptsToU64 (sp0 + 1800#64) .full 0#64) ⊢ RustVecU8Own m.Block (sp0 + 1784#64) .full [] := by
      rw [← ptsToU64_pair_eq, ← ho1800]
      have hp := pack_rustVecU8Src (block := m.Block) (ptr := sp0 + 1784#64) (bufPtr := 1#64) (dq := .full) (cap := 0) (bs := [])
        ⟨hb1784_24, by simp, by decide, by decide, by decide⟩
      simp only [↓reduceIte, sepConj_emp] at hp ⊢; sep_rw [hp]; exact Entails.rfl
    sep_rw [hpack_empty_v]
    have hpure_bm : (BitVec.ofNat 64 WireType.lengthDelimited.toNat).truncate 8 = BitVec.ofNat 8 WireType.lengthDelimited.toNat ∧
        (sp0 + 1808#64) - 24#64 = sp0 + 1784#64 ∧ (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 ∧
        bs1.length ≤ bs.length ∧ bs1 = bs.drop (bs.length - bs1.length) ∧
        bs.length ≤ PROTO_LEN_CAP ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        R.bytesP .lengthDelimited bs1 ≤ paCur ∧ R.bytesS .lengthDelimited bs1 ≤ saCur :=
      ⟨rfl, by clear *-; bv_omega, by clear *-; bv_omega, hbs1_le, hbs1_drop, hbs_cap, hbnd, by omega, by omega⟩
    sym_call (R.sub_bytes_merge_ok .lengthDelimited (sp0 + 1784#64) (sp0 + 1776#64) (sp0 + 1024#64) slicePtr dqSlice [] bs bs1 paCur saCur)
    have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
    cases hm_b : mergeBytes .lengthDelimited bs1 with
    | none =>
      dsimp only
      have hmrf_n : mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = none := by simp [mergeRecordField, hm_b]
      have hres_n := herr_none hmrf_n; have hpa_out_n := herr_pa hmrf_n; have hsa_out_n := herr_sa hmrf_n
      simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_out_n hsa_out_n
      let errBox := rb_ret.x0
      refine reaches_exit_err_tier R (by sep_frame; exact Entails.rfl) (by decide)
        (by clear *- hpa_in hpa_out_n; omega) (by clear *- hsa_in hsa_out_n; omega) fun paE saE hpaE hsaE => ?_
      sep_rw [prostDecodeErrLe_of_err0 m.Block 3 errBox]; sep_rw [prostDecodeErrLe_peek_nz m.Block 3 errBox]
      sym_open_inv as ⟨herr_nz⟩; sym_branch hcbnz
      · sym_open_inv [RustVecU8Own] as ⟨vCap, vBuf, hv24, hvLe, hv63, hvNe, hvBnd⟩
        have hhdr_v : ∀ wCap : BitVec 64,
            (ptsToU64 (sp0 + 1784#64) .full wCap ∗ ptsToU64 ((sp0 + 1784#64) + 8#64) .full vBuf ∗
              ptsToU64 ((sp0 + 1784#64) + 16#64) .full 0#64) =
            ptsTo (sp0 + 1784#64) .full (leBytes64 wCap ++ leBytes64 vBuf ++ leBytes64 0#64) := fun wCap => by
          dsimp only [ptsToU64]; symm
          rw [ptsTo_append (bs1 := leBytes64 wCap ++ leBytes64 vBuf) (bs2 := leBytes64 0#64) (by simp),
              ptsTo_append (bs1 := leBytes64 wCap) (bs2 := leBytes64 vBuf) (by simp)]
          simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd, sepConj_assoc]
        have h59c : ∀ (r59c : MachineRegs) (wCap : BitVec 64), P055SavedRegs rb0 r59c → r59c.x0 = errBox →
            Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x59c#64)
              (ctx ∗ regsOwn r59c ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
                ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
                SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
                ptsToUninit (sp0 + 1408#64) 368 ∗ ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
                ptsToUninit (sp0 + 1024#64) 16 ∗ ptsToU64 (sp0 + 1784#64) .full wCap ∗
                ptsToU64 ((sp0 + 1784#64) + 8#64) .full vBuf ∗ ptsToU64 ((sp0 + 1784#64) + 16#64) .full 0#64 ∗
                ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗
                ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paE saE)
              (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := fun r59c wCap hs59 hx59 => by
          sep_rw [Entails.of_eq (hhdr_v wCap)]
          refine reaches_forget_any (sp0 + 1784#64) (leBytes64 wCap ++ leBytes64 vBuf ++ leBytes64 0#64) 24 (by simp)
            (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (p055_err_push_prev_at_59c (r := r59c) m R.hext_m rb0 sretPtr slicePtr errBox dqSlice bs prev curr optRes q0Bs
              (sp0 + 1024#64) paE saE physOut slotsOut hsp0 hsp_sn hsret368 hq0 hres_n
              (by clear *- hpaE; omega) (by clear *- hsaE; omega) (by clear *- hpaE; omega) (by clear *- hsaE; omega)
              hpl hcode halloc hro hrt hm hs59 hx8_rb0 hx59)
        sym_steps to 0x580; sym_branch hcbz_v
        · have hv0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_v
          subst hv0; simp only [↓reduceIte]; sym_bind_regs r59c
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (h59c r59c 0#64 (p055SavedRegs_sret r59c hs1 hx8_rb0) rfl)
        · have hv_ne0 : vCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
          simp only [hv_ne0, ↓reduceIte]
          refine reaches_forget_vec_data vBuf vCap [] hvLe (by omega) (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x594
          sym_call (dealloc_no_refund_in_runtime_ctx m vBuf vCap paE saE hpl hrt hm)
          have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
          sym_steps to 0x59c; sym_bind_regs r59c
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (h59c r59c (BitVec.ofNat 64 vCap) (p055SavedRegs_sret r59c hs2 hx8_rb0) rfl)
      · exact absurd (by simpa using hcbnz) herr_nz
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only
      have hmrf_s : mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = some ((prev ++ [valBs], curr), bs2) := by simp [mergeRecordField, hm_b]
      sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      let pa1 := paCur - R.bytesP .lengthDelimited bs1; let sa1 := saCur - R.bytesS .lengthDelimited bs1
      rw [hx0_0]; sym_steps to 0x1a0; dsimp only [SessionRecordRawOwn]
      sym_open_inv [RustVecVecU8Own] as ⟨pCap, pBuf, _, hp24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
      have ho1048 : (sp0 + 1040#64) + 8#64 = sp0 + 1048#64 := by rw [BitVec.add_assoc]; rfl
      have ho1056 : (sp0 + 1040#64) + 16#64 = sp0 + 1056#64 := by rw [BitVec.add_assoc]; rfl
      rw [ho1048, ho1056]
      have hjoin_1b8 : ∀ (rB : MachineRegs) (newCap : Nat) (newBuf : BitVec 64) (pa2 sa2 : Nat),
          P055SavedRegs rb0 rB → rB.x20 = BitVec.ofNat 64 prev.length → rB.x21 = sp0 + 1040#64 →
          rB.x22 = 1#64 → rB.x23 = 24#64 → rB.x24 = 8#64 → rB.x25 = vecNoneNicheWord →
          prev.length < newCap → newCap < 2 ^ 63 → 24 * newCap < 2 ^ 63 →
          newBuf ≠ 0#64 → newBuf.toNat % 8 = 0 → newBuf.toNat + 24 * newCap ≤ 2 ^ 64 →
          pa1 - R.grow24P prev.length ≤ pa2 → sa1 - R.grow24S prev.length ≤ sa2 →
          Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x1b8#64)
            (ctx ∗ regsOwn rB ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
              ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
              ptsToU64 (sp0 + 1040#64) .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (sp0 + 1048#64) .full newBuf ∗
              ptsToU64 (sp0 + 1056#64) .full (BitVec.ofNat 64 prev.length) ∗
              RustVecU8SliceOwn m.Block newBuf .full prev ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (newCap - prev.length)) ∗
              m.Block newBuf (24 * newCap) ∗ OptSessionStructureOwn m.Block ((sp0 + 1040#64) + 0x18#64) .full curr ∗
              ptsToUninit (sp0 + 1408#64) 368 ∗
              ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64) (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
              RustVecU8Own m.Block (sp0 + 1784#64) .full valBs ∗ ptsToUninit sretPtr 368 ∗
              ptsTo slicePtr dqSlice bs ∗ R.Heap pa2 sa2)
            (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
        intro rB newCap newBuf pa2 sa2 hsB h20B h21B h22B h23B h24B h25B
          hlt_new hnew63 hnew24_63 hnewNe hnewAl hnewBnd hpa2 hsa2
        have hspB := hsB.1; have hx29B := hsB.2.1; have hx19B := hsB.2.2.1
        have hrB_eq : rB = { rB with
            x19 := sretPtr, x20 := BitVec.ofNat 64 prev.length, x21 := sp0 + 1040#64,
            x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord, x29 := sp0 + 1808#64, sp := sp0 } := by
          cases rB; dsimp only [sp0] at hspB hx29B hx19B hx8_rb0 h20B h21B h22B h23B h24B h25B ⊢
          subst hspB hx29B h20B h21B h22B h23B h24B h25B; rw [hx19B, hx8_rb0]
        rw [hrB_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
        sym_open_inv [RustVecU8Own] as ⟨vCap, vBuf, hv24, hvLe, hv63, hvNe, hvBnd⟩; simp only [↓reduceIte]
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (sp0 + 1784#64) (BitVec.ofNat 64 vCap) vBuf)]; rw [ho1800]
        let elemEnd := newBuf + BitVec.ofNat 64 (24 * prev.length)
        have helem24 : elemEnd.toNat + 24 ≤ 2 ^ 64 := by
          dsimp only [elemEnd]; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have helem16 : elemEnd + 16#64 = newBuf + BitVec.ofNat 64 (24 * prev.length + 16) := by
          dsimp only [elemEnd]; rw [BitVec.add_assoc]; apply congrArg (newBuf + ·); apply BitVec.eq_of_toNat_eq
          clear *- hlt_new hnew24_63; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl]
          have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
        have hsplit_end : ptsToUninit elemEnd (24 * (newCap - prev.length)) =
            (ptsToUninit elemEnd 16 ∗ ptsToUninit (elemEnd + 16#64) 8 ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (prev.length + 1))) (24 * (newCap - (prev.length + 1)))) := by
          rw [show 24 * (newCap - prev.length) = 24 + 24 * (newCap - (prev.length + 1)) by omega,
              ptsToUninit_add (addr := elemEnd) (m := 24) (by omega), ptsToUninit_add (addr := elemEnd) (m := 16) (n := 8) (by omega),
              show elemEnd + 24#64 = newBuf + BitVec.ofNat 64 (24 * (prev.length + 1)) by
                dsimp only [elemEnd]; rw [BitVec.add_assoc]; apply congrArg (newBuf + ·); apply BitVec.eq_of_toNat_eq
                clear *- hlt_new hnew24_63; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl]
                have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega, sepConj_assoc]
        rw [hsplit_end, helem16]; sym_steps to 0x1c8
        have hmadd : newBuf + BitVec.ofNat 64 prev.length * 24#64 =
            newBuf + BitVec.ofNat 64 (24 * prev.length) := mul24_madd_eq newBuf (by omega)
        rw [hmadd]; sym_steps to 0x1ec; rw [Carbon.Pure.leBytes128_append, ← helem16]
        sym_bind_regs rOk
        have hhdr_tmp : (ptsTo (sp0 + 1784#64) .full (leBytes64 (BitVec.ofNat 64 vCap) ++ leBytes64 vBuf) ∗
            ptsToU64 (sp0 + 1800#64) .full (BitVec.ofNat 64 valBs.length)) =
            ptsTo (sp0 + 1784#64) .full (leBytes64 (BitVec.ofNat 64 vCap) ++ leBytes64 vBuf ++ leBytes64 (BitVec.ofNat 64 valBs.length)) := by
          dsimp only [ptsToU64]; symm
          rw [ptsTo_append (bs1 := leBytes64 (BitVec.ofNat 64 vCap) ++ leBytes64 vBuf) (bs2 := leBytes64 (BitVec.ofNat 64 valBs.length)) (by simp)]
          simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd, ho1800]
        sep_rw [Entails.of_eq hhdr_tmp]
        refine reaches_forget_any (sp0 + 1784#64)
          (leBytes64 (BitVec.ofNat 64 vCap) ++ leBytes64 vBuf ++ leBytes64 (BitVec.ofNat 64 valBs.length))
          24 (by simp) (by sep_frame; exact Entails.rfl) ?_
        have hpack_elem : (ptsTo elemEnd .full (leBytes64 (BitVec.ofNat 64 vCap) ++ leBytes64 vBuf) ∗
            ptsToU64 (elemEnd + 16#64) .full (BitVec.ofNat 64 valBs.length) ∗
            if vCap = 0 then emp else ptsTo vBuf .full valBs ∗ ptsToUninit (vBuf + BitVec.ofNat 64 valBs.length) (vCap - valBs.length) ∗ m.Block vBuf vCap) ⊢
            RustVecU8SliceOwn m.Block elemEnd .full [valBs] := by
          dsimp only [RustVecU8SliceOwn]; rw [← ptsToU64_pair_eq, sepConj_emp, sepConj_assoc]
          simpa only [↓reduceIte] using pack_rustVecU8Src (block := m.Block) (ptr := elemEnd) (bufPtr := vBuf) (dq := .full) (cap := vCap) (bs := valBs) ⟨helem24, hvLe, hv63, hvNe, hvBnd⟩
        sep_rw [hpack_elem]
        have hlen_add1 : BitVec.ofNat 64 prev.length + 1#64 = BitVec.ofNat 64 (prev ++ [valBs]).length := by
          simp only [List.length_append, List.length_singleton]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
          have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
        have hpack_rec : ((ptsToU64 (sp0 + 1040#64) .full (BitVec.ofNat 64 newCap) ∗
              ptsToU64 (sp0 + 1048#64) .full newBuf ∗ ptsToU64 (sp0 + 1056#64) .full (BitVec.ofNat 64 prev.length + 1#64) ∗
              (RustVecU8SliceOwn m.Block newBuf .full prev ∗ RustVecU8SliceOwn m.Block elemEnd .full [valBs]) ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (prev.length + 1))) (24 * (newCap - (prev.length + 1))) ∗
              m.Block newBuf (24 * newCap)) ∗ OptSessionStructureOwn m.Block ((sp0 + 1040#64) + 0x18#64) .full curr) ⊢
            SessionRecordRawOwn m.Block (sp0 + 1040#64) .full (prev ++ [valBs]) curr := by
          rw [hlen_add1, ← rustVecU8SliceOwn_append m.Block .full prev [valBs] newBuf (by omega), ← ho1048, ← ho1056]
          simp only [List.length_append, List.length_singleton]; dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
          rw [pure_eq_emp h1040_368, emp_sepConj]; refine sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ newCap))
          refine Entails.trans ?_ (sepExists_intro _ newBuf)
          have hnc_ne0 : newCap ≠ 0 := by omega
          simp only [List.length_append, List.length_singleton, hnc_ne0, ↓reduceIte]
          rw [pure_eq_emp ⟨h1040_24, by omega, hnew63, hnew24_63, hnewNe, hnewAl, hnewBnd⟩, emp_sepConj]; sep_frame
        sep_rw [hpack_rec]
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (hk_ok rOk valBs bs2 pa2 sa2 hmrf_s hbs2_le hbs2_drop ⟨rfl, rfl, hx8_rb0.symm, simdCsEq_v8_15 hsB.2.2.2⟩
            rfl rfl rfl rfl rfl (by clear *- hpa2; simp only [pa1, RecordDeserEnv.recordFieldP] at hpa2 ⊢; omega)
            (by clear *- hsa2; simp only [sa1, RecordDeserEnv.recordFieldS] at hsa2 ⊢; omega))
      sym_steps to 0x1ac; sym_branch hbne_cap
      · have hpc_ne0 : pCap ≠ 0 := by have : prev.length ≠ pCap := (fun heq => by subst heq; simp at hbne_cap); omega
        simp only [hpc_ne0, ↓reduceIte]; sym_bind_regs rB
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (hjoin_1b8 rB pCap pBuf pa1 sa1 (p055SavedRegs_sret rB hs1 hx8_rb0)
            rfl rfl rfl rfl rfl rfl (by have : prev.length ≠ pCap := (fun heq => by subst heq; simp at hbne_cap); omega)
            hp63 hp24c hpNe hpAl hpBnd (Nat.sub_le _ _) (Nat.sub_le _ _))
      · have heq_len : prev.length = pCap := by
          have ht := congrArg BitVec.toNat (show BitVec.ofNat 64 prev.length = BitVec.ofNat 64 pCap by simpa [bne_eq_false_iff_eq] using hbne_cap)
          rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht
        by_cases hc0 : pCap = 0
        · subst hc0; simp only [↓reduceIte]
          have hprev_nil : prev = [] := List.eq_nil_of_length_eq_zero heq_len; subst hprev_nil
          simp only [List.length_nil] at hpa_in hsa_in; sym_steps to 0x1b4
          have hpure_gf : sp0 + 1040#64 = sp0 + 1040#64 ∧ sp0 + 1040#64 ≠ 0#64 ∧
              (sp0 + 1040#64).toNat % 8 = 0 ∧ (sp0 + 1040#64).toNat + 16 ≤ 2 ^ 64 ∧ R.grow24P 0 ≤ pa1 ∧ R.grow24S 0 ≤ sa1 :=
            ⟨rfl, h1040_nz, h1040_al, h1040_16, by clear *- hpa_in; dsimp only [pa1]; omega, by clear *- hsa_in; dsimp only [sa1]; omega⟩
          sym_call (R.grow_24_fresh_ok (sp0 + 1040#64) pBuf pa1 sa1)
          have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
          sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_bind_regs rB
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; simp [RustVecU8SliceOwn]; sep_frame)
            (hjoin_1b8 rB 4 newBuf (pa1 - R.grow24P 0) (sa1 - R.grow24S 0) (p055SavedRegs_sret rB hs2 hx8_rb0)
              rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) hnewNe (by omega)
              (by have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega) (Nat.le_refl _) (Nat.le_refl _))
        · have hc_pos : 0 < pCap := by omega
          simp only [hc0, ↓reduceIte]
          have hpc_fc : pCap ≤ FILE_CAP := heq_len ▸ hprev_cap
          obtain ⟨hgt_new, hnew63, hnew24_63, _⟩ := grow24_file_cap_bounds hpc_fc
          sep_rw [vecU8Slice_to_raw m.Block .full prev pBuf (by rw [heq_len]; exact hpBnd)]
          sym_open_inv as ⟨rawPrev, hraw_len⟩; sym_steps to 0x1b4
          rw [show 24 * (pCap - prev.length) = 24 * pCap - rawPrev.length by omega,
              show 24 * prev.length = rawPrev.length from hraw_len.symm]
          have hpure_gr : sp0 + 1040#64 = sp0 + 1040#64 ∧ sp0 + 1040#64 ≠ 0#64 ∧
              (sp0 + 1040#64).toNat % 8 = 0 ∧ (sp0 + 1040#64).toNat + 16 ≤ 2 ^ 64 ∧
              0 < pCap ∧ pCap ≤ FILE_CAP ∧ pBuf ≠ 0#64 ∧ rawPrev.length ≤ 24 * pCap ∧
              R.grow24P pCap ≤ pa1 ∧ R.grow24S pCap ≤ sa1 :=
            ⟨rfl, h1040_nz, h1040_al, h1040_16, hc_pos, hpc_fc, hpNe, by omega,
              by rw [← heq_len]; clear *- hpa_in; dsimp only [pa1]; omega,
              by rw [← heq_len]; clear *- hsa_in; dsimp only [sa1]; omega⟩
          sym_call (R.grow_24_realloc_ok (sp0 + 1040#64) pBuf pCap rawPrev pa1 sa1)
          have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
          sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩
          sep_rw [vecU8Slice_of_raw m.Block .full prev newBuf rawPrev (by rw [heq_len]; omega)]
          rw [hraw_len, show 24 * rawVecGrowOne24Cap pCap - 24 * prev.length = 24 * (rawVecGrowOne24Cap pCap - prev.length) by omega]
          sym_bind_regs rB
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (hjoin_1b8 rB (rawVecGrowOne24Cap pCap) newBuf (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap)
              (p055SavedRegs_sret rB hs2 hx8_rb0) rfl rfl rfl rfl rfl rfl (by omega) hnew63 hnew24_63
              hnewNe (by omega) hnewBnd (heq_len ▸ Nat.le_refl _) (heq_len ▸ Nat.le_refl _))

end LibsignalBinary.Proofs.Protocol.SessionRecord6d
