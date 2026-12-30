/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-! # `<SessionStructure as Clone>::clone` Shared Atom, Cost, & Slice Helpers (`Protocol.SessionClone2`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone2

open Arm64
open AtomSep (Dfrac SepProp ptsTo ptsToU32 ptsTo_append)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  protoChainClonePhysCost protoChainCloneSlotsCost
  chainSliceClonePhysCost chainSliceCloneSlotsCost
)
open LibsignalBinary.Generated.Protocol (
  rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
)

abbrev sessionStructureCloneAtom :=
  rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

@[expose] def sessionStructureCloneSym : String :=
  "_RNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5clone"

@[expose] def chainSliceCost (f : ProtoChainData → Nat) : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => f ch + chainSliceCost f chs

theorem chainSliceCost_std_phys :
    ∀ chs, chainSliceCost protoChainClonePhysCost chs = chainSliceClonePhysCost chs
  | [] => rfl
  | _ :: chs => congrArg (_ + ·) (chainSliceCost_std_phys chs)

theorem chainSliceCost_std_slots :
    ∀ chs, chainSliceCost protoChainCloneSlotsCost chs = chainSliceCloneSlotsCost chs
  | [] => rfl
  | _ :: chs => congrArg (_ + ·) (chainSliceCost_std_slots chs)

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  rw [List.drop_zero, ht, List.take_append_drop]

theorem leBytes128_slice (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) = (bs.drop off).take 16 := by
  dsimp only [AtomSep.Pure.readSlice]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop off).take 16) (off := 0) (by simp; omega)]
  simp [List.take_take]

theorem leBytes64_slice (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0) = (bs.drop off).take 8 := by
  dsimp only [AtomSep.Pure.readSlice]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := (bs.drop off).take 8) (off := 0) (by simp; omega)]
  simp [List.take_take]

theorem leBytes32_slice (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length) :
    leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0) = (bs.drop off).take 4 := by
  dsimp only [AtomSep.Pure.readSlice]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := (bs.drop off).take 4) (off := 0) (by simp; omega)]
  simp [List.take_take]

theorem drop_take_merge {α : Type _} (bs : List α) (a b c : Nat) :
    (bs.drop a).take b ++ (bs.drop (a + b)).take c = (bs.drop a).take (b + c) := by
  rw [← List.drop_drop, ← List.take_add]

@[expose] def preKeyIdBytes (optId : Option (BitVec 32)) (padOpt : List (BitVec 8)) : List (BitVec 8) :=
  match optId with | none => leBytes32 0#32 ++ padOpt | some id => leBytes32 1#32 ++ leBytes32 id

theorem optPreKeyId_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (optId : Option (BitVec 32)) (padOpt : List (BitVec 8))
    (hpad : match optId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) :
    (match optId with
      | none => ptsToU32 ptr dq 0#32 ∗ ptsTo (ptr + 4#64) dq padOpt
      | some id => ptsToU32 ptr dq 1#32 ∗ ptsToU32 (ptr + 4#64) dq id) =
    ptsTo ptr dq (preKeyIdBytes optId padOpt) := by
  cases optId with
  | none =>
    dsimp only [preKeyIdBytes, ptsToU32] at hpad ⊢
    have h := (ptsTo_append (addr := ptr) (dq := dq) (bs1 := leBytes32 0#32) (bs2 := padOpt) (by simp [hpad])).symm
    simpa [show (leBytes32 0#32).length = 4 by simp] using h
  | some id =>
    dsimp only [preKeyIdBytes, ptsToU32]
    have h := (ptsTo_append (addr := ptr) (dq := dq) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
    simpa [show (leBytes32 1#32).length = 4 by simp] using h

end LibsignalBinary.Proofs.Protocol.SessionClone2
