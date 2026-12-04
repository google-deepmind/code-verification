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
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3b

/-!
# Parametric Protobuf Deserialization & Allocator Environment (`Protocol.AutoArm64W1S7Defs`)

Unifies `Chain::merge` (`P031`), `SessionStructure::merge_field` (`P029`), and
`SessionRecord::deserialize` (`P055`) across both worst-case `MallocngIface` and amortized
`.gib2` `DeserHeap0` / `DeserErr` pooled heaps without duplicating machine-code proofs.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostInt32MergeAtom prostUint64MergeAtom
  prostBytesMergeVecAtom prostSkipFieldAtom
  ProstBufCursorOwn ProstDecodeErr0Own prostBytesMergeSubStack
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  growOneChainSym rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptyMessageKey emptyChainKey emptyChain emptyPendingPreKey emptyPendingKyber
  mergeInt32 mergeUint64 skipUnknownAt mergeMessageKeyField mergeChainKeyField mergeChainField
  mergePendingPreKeyField mergePendingKyberField varintErrPhys varintErrSlots
  bytesFieldPhys bytesFieldSlots grow104Phys grow104Slots
  submessageLoopPhys submessageLoopSlots lengthDelimitedPhys lengthDelimitedSlots
  mkFieldPhys mkFieldSlots ckFieldPhys ckFieldSlots
  chainFieldPhys chainFieldSlots chainMergePhys chainMergeSlots
  ppkFieldPhys ppkFieldSlots pkbFieldPhys pkbFieldSlots ssMergeFieldPhys ssMergeFieldSlots
  decodeKey_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps mergeAllocStack chainMergeSubStack ChainMergePost
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (
  subDecodeVarintSliceSpec sub_decode_varint_slice_ok
  subDecodeVarintSlowSpec sub_decode_varint_slow_ok
  subInt32MergeSpec sub_int32_merge_ok subUint64MergeSpec sub_uint64_merge_ok
  subBytesMergeVecSpec sub_bytes_merge_vec_ok subSkipFieldSpec sub_skip_field_ok
)

/-! ## 1. Generic Recursive Loop & Delimited Cost Functions -/

/-- Parameterized submessage loop cost (`errCost = varintErrPhys`/`varintErrSlots` for
`MallocngIface`; `errCost = 0` for pooled `DeserHeap0`). -/
@[expose] def genLoopCost {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldCost : S → Nat → WireType → List (BitVec 8) → Nat)
    (errCost targetRem : Nat) : Nat → S → List (BitVec 8) → Nat
  | 0, _, _ => errCost
  | fuel + 1, st, bs =>
    if bs.length ≤ targetRem then if bs.length = targetRem then 0 else errCost
    else match decodeKey bs with
      | none => errCost
      | some ((tag, wt), bs1) =>
        errCost + fieldCost st tag wt bs1 +
          match mergeField st tag wt bs1 with
          | none => 0
          | some (st', bs2) => genLoopCost mergeField fieldCost errCost targetRem fuel st' bs2

/-- Parameterized length-delimited submessage cost. -/
@[expose] def genDelimitedCost {S : Type}
    (mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fieldCost : S → Nat → WireType → List (BitVec 8) → Nat)
    (errCost : Nat) (wt : WireType) (init : S) (bs : List (BitVec 8)) : Nat :=
  errCost + if wt == .lengthDelimited then
      match decodeVarint bs with
      | none => 0
      | some (subLen, bs1) =>
        if bs1.length < subLen.toNat then 0
        else genLoopCost mergeField fieldCost errCost (bs1.length - subLen.toNat) (bs1.length + 1) init bs1
    else 0

theorem genLoopCost_fuel_eq {S : Type}
    {mergeField : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (fieldCost : S → Nat → WireType → List (BitVec 8) → Nat) (errCost : Nat)
    (hmf : ∀ st tag wt bs st' r, mergeField st tag wt bs = some (st', r) → r.length ≤ bs.length)
    (targetRem : Nat) :
    ∀ (f1 f2 : Nat) (st : S) (bs : List (BitVec 8)),
      bs.length - targetRem < f1 → bs.length - targetRem < f2 →
      genLoopCost mergeField fieldCost errCost targetRem f1 st bs =
        genLoopCost mergeField fieldCost errCost targetRem f2 st bs
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, st, bs, h1, h2 => by
    simp only [genLoopCost]
    by_cases hle : bs.length ≤ targetRem
    · simp [hle]
    · simp only [hle, ite_false]
      cases hdk : decodeKey bs with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩; dsimp only
        obtain ⟨_, _, _, hbs1, _, _⟩ := decodeKey_some_drop hdk
        have hbs1_len : bs1.length < bs.length := by rw [hbs1, List.length_drop]; omega
        cases hm : mergeField st tag wt bs1 with
        | none => rfl
        | some q =>
          rcases q with ⟨st', bs2⟩; dsimp only
          have := hmf st tag wt bs1 st' bs2 hm
          rw [genLoopCost_fuel_eq fieldCost errCost hmf targetRem f1 f2 st' bs2 (by omega) (by omega)]

theorem genLoopCost_eq_submessageLoopPhys {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fp : S → Nat → WireType → List (BitVec 8) → Nat) (targetRem : Nat) :
    ∀ (fuel : Nat) (st : S) (bs : List (BitVec 8)),
      genLoopCost mf fp varintErrPhys targetRem fuel st bs = submessageLoopPhys mf fp targetRem fuel st bs
  | 0, _, _ => rfl
  | fuel + 1, st, bs => by
    simp only [genLoopCost, submessageLoopPhys]; split
    · rfl
    · cases decodeKey bs with | none => rfl | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩; dsimp only
        cases mf st tag wt bs1 with | none => rfl | some q =>
          rcases q with ⟨st', bs2⟩; dsimp only; rw [genLoopCost_eq_submessageLoopPhys mf fp targetRem fuel st' bs2]

theorem genLoopCost_eq_submessageLoopSlots {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fs : S → Nat → WireType → List (BitVec 8) → Nat) (targetRem : Nat) :
    ∀ (fuel : Nat) (st : S) (bs : List (BitVec 8)),
      genLoopCost mf fs varintErrSlots targetRem fuel st bs = submessageLoopSlots mf fs targetRem fuel st bs
  | 0, _, _ => rfl
  | fuel + 1, st, bs => by
    simp only [genLoopCost, submessageLoopSlots]; split
    · rfl
    · cases decodeKey bs with | none => rfl | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩; dsimp only
        cases mf st tag wt bs1 with | none => rfl | some q =>
          rcases q with ⟨st', bs2⟩; dsimp only; rw [genLoopCost_eq_submessageLoopSlots mf fs targetRem fuel st' bs2]

theorem genDelimitedCost_eq_lengthDelimitedPhys {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fp : S → Nat → WireType → List (BitVec 8) → Nat) (wt : WireType) (init : S) (bs : List (BitVec 8)) :
    genDelimitedCost mf fp varintErrPhys wt init bs = lengthDelimitedPhys mf fp wt init bs := by
  unfold genDelimitedCost lengthDelimitedPhys; split
  · cases decodeVarint bs with | none => rfl | some p =>
      rcases p with ⟨_, _⟩; dsimp only; split <;> first | rfl | rw [genLoopCost_eq_submessageLoopPhys]
  · rfl

theorem genDelimitedCost_eq_lengthDelimitedSlots {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fs : S → Nat → WireType → List (BitVec 8) → Nat) (wt : WireType) (init : S) (bs : List (BitVec 8)) :
    genDelimitedCost mf fs varintErrSlots wt init bs = lengthDelimitedSlots mf fs wt init bs := by
  unfold genDelimitedCost lengthDelimitedSlots; split
  · cases decodeVarint bs with | none => rfl | some p =>
      rcases p with ⟨_, _⟩; dsimp only; split <;> first | rfl | rw [genLoopCost_eq_submessageLoopSlots]
  · rfl

theorem genLoopCost_congr {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    {f1 f2 : S → Nat → WireType → List (BitVec 8) → Nat}
    (hf : ∀ st tag wt bs, f1 st tag wt bs = f2 st tag wt bs) (errCost targetRem : Nat) :
    ∀ (fuel : Nat) (st : S) (bs : List (BitVec 8)),
      genLoopCost mf f1 errCost targetRem fuel st bs = genLoopCost mf f2 errCost targetRem fuel st bs
  | 0, _, _ => rfl
  | fuel + 1, st, bs => by
    simp only [genLoopCost]; split
    · rfl
    · cases decodeKey bs with | none => rfl | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩; dsimp only; rw [hf st tag wt bs1]
        cases mf st tag wt bs1 with | none => rfl | some q =>
          rcases q with ⟨st', bs2⟩; dsimp only; rw [genLoopCost_congr mf hf errCost targetRem fuel st' bs2]

theorem genDelimitedCost_congr {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    {f1 f2 : S → Nat → WireType → List (BitVec 8) → Nat}
    (hf : ∀ st tag wt bs, f1 st tag wt bs = f2 st tag wt bs)
    (errCost : Nat) (wt : WireType) (init : S) (bs : List (BitVec 8)) :
    genDelimitedCost mf f1 errCost wt init bs = genDelimitedCost mf f2 errCost wt init bs := by
  unfold genDelimitedCost; split
  · cases decodeVarint bs with | none => rfl | some p =>
      rcases p with ⟨_, _⟩; dsimp only; split <;> first | rfl | rw [genLoopCost_congr mf hf]
  · rfl

/-! ## 2. Exact-Capacity `Chain` Ownership (`ChainCapMode`) -/

/-- Exact `RawVec::grow_one` capacity trajectory starting from `cap = 0` (`0 → 4 → 8 → 16 → ...`). -/
@[expose] def exactVecCap : Nat → Nat
  | 0 => 0
  | n + 1 => let c := exactVecCap n; if n = c then (if c = 0 then 4 else 2 * c) else c

theorem le_exactVecCap : ∀ n : Nat, n ≤ exactVecCap n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have := le_exactVecCap n; rw [exactVecCap]; split
    · split <;> omega
    · omega

theorem exactVecCap_ge_four_of_pos {n : Nat} (h : 1 ≤ n) : 4 ≤ exactVecCap n := by
  induction n with
  | zero => omega
  | succ k ih => cases k with | zero => decide | succ m =>
      have := ih (by omega); rw [exactVecCap]; split
      · split <;> omega
      · exact this

/-- `Vec<chain::MessageKey>` (`24` B header, `104` B elements) with pinned capacity `cap`. -/
@[expose] def VecProtoMessageKeyExactCapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (mks : List ProtoMessageKeyData) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ mks.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 mks.length) ∗
    (if cap = 0 then emp
     else ProtoMessageKeySliceOwn block bufPtr dq mks ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
          block bufPtr (104 * cap)
        else emp))

theorem vecProtoMessageKeyExactCapOwn_to_own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyExactCapOwn block hdrPtr dq cap mks ⊢ VecProtoMessageKeyOwn block hdrPtr dq mks :=
  sepExists_intro (fun c => VecProtoMessageKeyExactCapOwn block hdrPtr dq c mks) cap

/-- Capacity tracking mode for `Chain::merge` (`fresh` tracks `cap = exactVecCap len`; `any` tracks `len ≤ cap`). -/
inductive ChainCapMode where | fresh | any deriving DecidableEq

@[expose] def ProtoChainFreshOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : SepProp :=
  ⌜ptr.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr dq ch.senderRatchetKey ∗
  RustVecU8Own block (ptr + 24#64) dq ch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyExactCapOwn block (ptr + 48#64) dq (exactVecCap ch.messageKeys.length) ch.messageKeys ∗
  OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey

@[expose] def ProtoChainModeOwn (mode : ChainCapMode) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : SepProp :=
  match mode with | .fresh => ProtoChainFreshOwn block ptr dq ch | .any => ProtoChainOwn block ptr dq ch

theorem protoChainModeOwn_to_own (mode : ChainCapMode) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) :
    ProtoChainModeOwn mode block ptr dq ch ⊢ ProtoChainOwn block ptr dq ch := by
  cases mode with
  | any => exact Entails.rfl
  | fresh =>
    unfold ProtoChainModeOwn ProtoChainFreshOwn ProtoChainOwn; dsimp only
    sep_rw [vecProtoMessageKeyExactCapOwn_to_own block (ptr + 48#64) dq (exactVecCap ch.messageKeys.length) ch.messageKeys]
    sep_frame

@[expose] def ProtoChainModeMksOwn (mode : ChainCapMode) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (mks : List ProtoMessageKeyData) : SepProp :=
  match mode with
  | .fresh => VecProtoMessageKeyExactCapOwn block hdrPtr dq (exactVecCap mks.length) mks
  | .any => VecProtoMessageKeyOwn block hdrPtr dq mks

theorem protoChainModeOwn_eq (mode : ChainCapMode) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) :
    ProtoChainModeOwn mode block ptr dq ch =
      (⌜ptr.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr dq ch.senderRatchetKey ∗
       RustVecU8Own block (ptr + 24#64) dq ch.senderRatchetKeyPrivate ∗
       ProtoChainModeMksOwn mode block (ptr + 48#64) dq ch.messageKeys ∗
       OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey) := by cases mode <;> rfl

theorem pack_chain_mode_fields (mode : ChainCapMode) (block : BitVec 64 → Nat → SepProp)
    (chainPtr : BitVec 64) (ch : ProtoChainData) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64) :
    (RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
     RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
     ProtoChainModeMksOwn mode block (chainPtr + 48#64) .full ch.messageKeys ∗
     OptProtoChainKeyOwn block (chainPtr + 72#64) .full ch.chainKey) ⊢
      ProtoChainModeOwn mode block chainPtr .full ch := by
  rw [protoChainModeOwn_eq]; exact pure_sepConj_intro_left hch104 Entails.rfl

theorem pack_chain_mode_with_ck (mode : ChainCapMode) (block : BitVec 64 → Nat → SepProp)
    (chainPtr : BitVec 64) (ch : ProtoChainData) (ck : ProtoChainKeyData) (pad : List (BitVec 8))
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64) (h72_32 : (chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64)
    (hpad4 : pad.length = 4) :
    (RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
     RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
     ProtoChainModeMksOwn mode block (chainPtr + 48#64) .full ch.messageKeys ∗
     RustVecU8Own block (chainPtr + 72#64) .full ck.key ∗
     ptsToU32 (chainPtr + 96#64) .full ck.index ∗ ptsTo (chainPtr + 100#64) .full pad) ⊢
      ProtoChainModeOwn mode block chainPtr .full { ch with chainKey := some ck } := by
  have hopt : (RustVecU8Own block (chainPtr + 72#64) .full ck.key ∗
      ptsToU32 (chainPtr + 96#64) .full ck.index ∗ ptsTo (chainPtr + 100#64) .full pad) ⊢
      OptProtoChainKeyOwn block (chainPtr + 72#64) .full (some ck) := by
    unfold OptProtoChainKeyOwn; refine Entails.trans ?_ (sepExists_intro _ pad)
    simp only [show (chainPtr + 72#64) + 24#64 = chainPtr + 96#64 by bv_omega,
               show (chainPtr + 72#64) + 28#64 = chainPtr + 100#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨h72_32, hpad4⟩ Entails.rfl
  rw [protoChainModeOwn_eq]; dsimp only; sep_rw [hopt]
  exact pure_sepConj_intro_left hch104 (by sep_frame)

theorem pack_chain_mode_after_push (mode : ChainCapMode)
    (block : BitVec 64 → Nat → SepProp) (chainPtr : BitVec 64)
    (ch : ProtoChainData) (mk : ProtoMessageKeyData) (cap' : Nat)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hcap_fresh : mode = .fresh → cap' = exactVecCap (ch.messageKeys.length + 1)) :
    (RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
     RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
     VecProtoMessageKeyExactCapOwn block (chainPtr + 48#64) .full cap' (ch.messageKeys ++ [mk]) ∗
     OptProtoChainKeyOwn block (chainPtr + 72#64) .full ch.chainKey) ⊢
    ProtoChainModeOwn mode block chainPtr .full { ch with messageKeys := ch.messageKeys ++ [mk] } := by
  cases mode with
  | fresh =>
    unfold ProtoChainModeOwn ProtoChainFreshOwn; dsimp only
    rw [show (ch.messageKeys ++ [mk]).length = ch.messageKeys.length + 1 by simp, ← hcap_fresh rfl]
    exact pure_sepConj_intro_left hch104 (by sep_frame)
  | any =>
    unfold ProtoChainModeOwn ProtoChainOwn; dsimp only
    sep_rw [vecProtoMessageKeyExactCapOwn_to_own block (chainPtr + 48#64) .full cap' (ch.messageKeys ++ [mk])]
    exact pure_sepConj_intro_left hch104 (by sep_frame)

theorem unpack_chain_mode_for_push (mode : ChainCapMode)
    (block : BitVec 64 → Nat → SepProp) (chainPtr : BitVec 64) (ch : ProtoChainData) :
    ProtoChainModeOwn mode block chainPtr .full ch ⊢
      ∃ₛ cap : Nat,
        ⌜chainPtr.toNat + 104 ≤ 2 ^ 64 ∧ (mode = .fresh → cap = exactVecCap ch.messageKeys.length)⌝ ∗
        RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyExactCapOwn block (chainPtr + 48#64) .full cap ch.messageKeys ∗
        OptProtoChainKeyOwn block (chainPtr + 72#64) .full ch.chainKey := by
  cases mode with
  | fresh =>
    unfold ProtoChainModeOwn ProtoChainFreshOwn; dsimp only
    refine pure_sepConj_elim_left fun h104 =>
      Entails.trans ?_ (sepExists_intro _ (exactVecCap ch.messageKeys.length))
    exact pure_sepConj_intro_left ⟨h104, fun _ => rfl⟩ (by sep_frame)
  | any =>
    unfold ProtoChainModeOwn ProtoChainOwn VecProtoMessageKeyOwn; dsimp only
    refine pure_sepConj_elim_left fun h104 => ?_
    change (RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
      RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
      (∃ₛ cap, VecProtoMessageKeyExactCapOwn block (chainPtr + 48#64) .full cap ch.messageKeys) ∗
      OptProtoChainKeyOwn block (chainPtr + 72#64) .full ch.chainKey) ⊢ _
    have hp : (RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        (∃ₛ cap, VecProtoMessageKeyExactCapOwn block (chainPtr + 48#64) .full cap ch.messageKeys) ∗
        OptProtoChainKeyOwn block (chainPtr + 72#64) .full ch.chainKey) =
        ((∃ₛ cap, VecProtoMessageKeyExactCapOwn block (chainPtr + 48#64) .full cap ch.messageKeys) ∗
          (RustVecU8Own block chainPtr .full ch.senderRatchetKey ∗
           RustVecU8Own block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
           OptProtoChainKeyOwn block (chainPtr + 72#64) .full ch.chainKey)) := by sep_perm
    rw [hp, sepExists_sepConj_left]
    exact sepExists_mono fun _ => pure_sepConj_intro_left ⟨h104, fun h => nomatch h⟩ (by sep_perm)

theorem pack_empty_chain_fresh (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (h104 : ptr.toNat + 104 ≤ 2 ^ 64) (h48 : (ptr + 48#64).toNat + 24 ≤ 2 ^ 64)
    (h72 : (ptr + 72#64).toNat + 32 ≤ 2 ^ 64) (tail : List (BitVec 8)) (htail : tail.length = 24) :
    (RustVecU8Own block ptr .full [] ∗ RustVecU8Own block (ptr + 24#64) .full [] ∗
     ptsToU64 (ptr + 48#64) .full 0#64 ∗ ptsToU64 (ptr + 56#64) .full 8#64 ∗
     ptsToU64 (ptr + 64#64) .full 0#64 ∗
     ptsToU64 (ptr + 72#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord ∗
     ptsTo (ptr + 80#64) .full tail) ⊢
    ProtoChainModeOwn .fresh block ptr .full emptyChain := by
  have hv : (ptsToU64 (ptr + 48#64) .full 0#64 ∗ ptsToU64 (ptr + 56#64) .full 8#64 ∗
      ptsToU64 (ptr + 64#64) .full 0#64) ⊢ VecProtoMessageKeyExactCapOwn block (ptr + 48#64) .full 0 [] := by
    unfold VecProtoMessageKeyExactCapOwn; refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [↓reduceIte, List.length_nil, sepConj_emp,
               show (ptr + 48#64) + 8#64 = ptr + 56#64 by bv_omega,
               show (ptr + 48#64) + 16#64 = ptr + 64#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨h48, by decide, by decide, by decide, by decide, by decide, by decide⟩ (by sep_frame)
  have hck : (ptsToU64 (ptr + 72#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord ∗
      ptsTo (ptr + 80#64) .full tail) ⊢ OptProtoChainKeyOwn block (ptr + 72#64) .full none := by
    unfold OptProtoChainKeyOwn; refine Entails.trans ?_ (sepExists_intro _ tail)
    rw [show (ptr + 72#64) + 8#64 = ptr + 80#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨h72, htail⟩ Entails.rfl
  unfold ProtoChainModeOwn ProtoChainFreshOwn emptyChain; dsimp only [exactVecCap]
  sep_rw [hv]; sep_rw [hck]; exact pure_sepConj_intro_left h104 (by sep_frame)

/-! ## 3. Unified Sub-Slice `prost` & `RawVec::grow_one` `AbiSpec`s -/

@[expose] def uAllocStack (mallocSN reallocSN freeSN : Nat) : Nat :=
  Nat.max 64 (Nat.max mallocSN (Nat.max reallocSN freeSN))

section USpecs

variable (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
  (errHeap : Nat → Nat → Nat → SepProp)

@[expose] def uSubDecodeVarintSliceSpec (mallocSN errP errS err72P err72S : Nat)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 80 + 32 + mallocSN
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = curPtr ∧ rb.x2 = BitVec.ofNat 64 cur.length ∧
      (∃ hne : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne).getLsbD 7 = false) ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ errP ≤ physAvail ∧ errS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    match decodeVarint cur with
    | some (val, cur') =>
      ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (cur.length - cur'.length)) ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | none =>
      ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8),
        ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗
        ptsToU64 (sretPtr + 8#64) .full boxPtr ∗ ptsTo (sretPtr + 16#64) .full pad8 ∗
        ProstDecodeErr0Own block boxPtr ∗ ptsTo dataPtr dq bs ∗
        errHeap 0 (physAvail - err72P) (slotsAvail - err72S)

@[simp] theorem uSubDecodeVarintSliceSpec_frameX16 (msn ep es e72p e72s : Nat)
    (sp dp : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubDecodeVarintSliceSpec heap block errHeap msn ep es e72p e72s sp dp dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[simp] theorem uSubDecodeVarintSliceSpec_frameX30 (msn ep es e72p e72s : Nat)
    (sp dp : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubDecodeVarintSliceSpec heap block errHeap msn ep es e72p e72s sp dp dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[expose] def uSubDecodeVarintSlowSpec (mallocSN errP errS err72P err72S : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 96 + mallocSN
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = bufPtrPtr ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      errP ≤ physAvail ∧ errS ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    match decodeVarint cur with
    | some (val, cur') =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | none =>
      ⌜rb'.x0 = 1#64 ∧ rb'.x1 ≠ 0#64⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own block rb'.x1 ∗
      errHeap 0 (physAvail - err72P) (slotsAvail - err72S)

@[simp] theorem uSubDecodeVarintSlowSpec_frameX16 (msn ep es e72p e72s : Nat)
    (bp sp dp : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubDecodeVarintSlowSpec heap block errHeap msn ep es e72p e72s bp sp dp dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[simp] theorem uSubDecodeVarintSlowSpec_frameX30 (msn ep es e72p e72s : Nat)
    (bp sp dp : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubDecodeVarintSlowSpec heap block errHeap msn ep es e72p e72s bp sp dp dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[expose] def uSubInt32MergeSpec (mallocSN errP errS err72P err72S : Nat)
    (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 192 + mallocSN
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 4 ≤ 2 ^ 64 ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      errP ≤ physAvail ∧ errS ≤ slotsAvail⌝ ∗
    ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeInt32 wt cur with
    | some (val, cur') =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ptsToU32 valPtr .full val ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | none =>
      ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own block rb'.x0 ∗
      errHeap 0 (physAvail - err72P) (slotsAvail - err72S)

@[simp] theorem uSubInt32MergeSpec_frameX16 (msn ep es e72p e72s : Nat) (wt : WireType)
    (vp bp sp dp : BitVec 64) (dq : Dfrac) (ov : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubInt32MergeSpec heap block errHeap msn ep es e72p e72s wt vp bp sp dp dq ov bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeInt32 wt cur <;> rfl⟩

@[simp] theorem uSubInt32MergeSpec_frameX30 (msn ep es e72p e72s : Nat) (wt : WireType)
    (vp bp sp dp : BitVec 64) (dq : Dfrac) (ov : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubInt32MergeSpec heap block errHeap msn ep es e72p e72s wt vp bp sp dp dq ov bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeInt32 wt cur <;> rfl⟩

@[expose] def uSubUint64MergeSpec (mallocSN errP errS err72P err72S : Nat)
    (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 64) (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 192 + mallocSN
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 8 ≤ 2 ^ 64 ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      errP ≤ physAvail ∧ errS ≤ slotsAvail⌝ ∗
    ptsToU64 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeUint64 wt cur with
    | some (val, cur') =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ptsToU64 valPtr .full val ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | none =>
      ptsToU64 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own block rb'.x0 ∗
      errHeap 0 (physAvail - err72P) (slotsAvail - err72S)

@[simp] theorem uSubUint64MergeSpec_frameX16 (msn ep es e72p e72s : Nat) (wt : WireType)
    (vp bp sp dp : BitVec 64) (dq : Dfrac) (ov : BitVec 64) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubUint64MergeSpec heap block errHeap msn ep es e72p e72s wt vp bp sp dp dq ov bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeUint64 wt cur <;> rfl⟩

@[simp] theorem uSubUint64MergeSpec_frameX30 (msn ep es e72p e72s : Nat) (wt : WireType)
    (vp bp sp dp : BitVec 64) (dq : Dfrac) (ov : BitVec 64) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubUint64MergeSpec heap block errHeap msn ep es e72p e72s wt vp bp sp dp dq ov bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeUint64 wt cur <;> rfl⟩

@[expose] def uSubBytesMergeSpec (mallocSN reallocSN freeSN errPushP errPushS : Nat)
    (bytesP bytesS : WireType → List (BitVec 8) → Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + (176 + uAllocStack mallocSN reallocSN freeSN)
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bytesP wt cur ≤ physAvail ∧ bytesS wt cur ≤ slotsAvail⌝ ∗
    RustVecU8Own block vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeBytes wt cur with
    | some (valBs, cur') =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      RustVecU8Own block vecPtr .full valBs ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ heap (physAvail - bytesP wt cur) (slotsAvail - bytesS wt cur)
    | none =>
      RustVecU8Own block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own block rb'.x0 ∗
      errHeap 0 (physAvail - bytesP wt cur + errPushP) (slotsAvail - bytesS wt cur + errPushS)

@[simp] theorem uSubBytesMergeSpec_frameX16 (msn rsn fsn epp eps : Nat)
    (bp bsF : WireType → List (BitVec 8) → Nat) (wt : WireType)
    (vp bpp sp dp : BitVec 64) (dq : Dfrac) (obs bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubBytesMergeSpec heap block errHeap msn rsn fsn epp eps bp bsF wt vp bpp sp dp dq obs bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt cur <;> rfl⟩

@[simp] theorem uSubBytesMergeSpec_frameX30 (msn rsn fsn epp eps : Nat)
    (bp bsF : WireType → List (BitVec 8) → Nat) (wt : WireType)
    (vp bpp sp dp : BitVec 64) (dq : Dfrac) (obs bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubBytesMergeSpec heap block errHeap msn rsn fsn epp eps bp bsF wt vp bpp sp dp dq obs bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt cur <;> rfl⟩

@[expose] def uSubSkipFieldSpec (mallocSN errP errS err72P err72S : Nat)
    (wt : WireType) (tag subDepth : Nat) (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 96 * (subDepth + 1) + 192 + mallocSN
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 subDepth ∧
      tag < 2 ^ 29 ∧ subDepth < 2 ^ 32 ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      errP ≤ physAvail ∧ errS ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match skipUnknownAt subDepth tag wt cur with
    | some cur' =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | none =>
      ⌜rb'.x0 ≠ 0#64⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own block rb'.x0 ∗
      errHeap 0 (physAvail - err72P) (slotsAvail - err72S)

@[simp] theorem uSubSkipFieldSpec_frameX16 (msn ep es e72p e72s : Nat) (wt : WireType) (tag sd : Nat)
    (bpp sp dp : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubSkipFieldSpec heap block errHeap msn ep es e72p e72s wt tag sd bpp sp dp dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipUnknownAt sd tag wt cur <;> rfl⟩

@[simp] theorem uSubSkipFieldSpec_frameX30 (msn ep es e72p e72s : Nat) (wt : WireType) (tag sd : Nat)
    (bpp sp dp : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (uSubSkipFieldSpec heap block errHeap msn ep es e72p e72s wt tag sd bpp sp dp dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipUnknownAt sd tag wt cur <;> rfl⟩

@[expose] def uGrow104FreshSpec (mallocSN growP growS : Nat) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + mallocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ growP ≤ physAvail ∧ growS ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 416 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 416 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr 416 ∗ block newPtr 416 ∗ heap (physAvail - growP) (slotsAvail - growS)

@[simp] theorem uGrow104FreshSpec_frameX16 (msn gp gs : Nat) (sp op : BitVec 64) (pa sa : Nat) :
    (uGrow104FreshSpec heap block msn gp gs sp op pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem uGrow104FreshSpec_frameX30 (msn gp gs : Nat) (sp op : BitVec 64) (pa sa : Nat) :
    (uGrow104FreshSpec heap block msn gp gs sp op pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def uGrow104GrowSpec (reallocSN lenCap : Nat) (mode : ChainCapMode) (growP growS : Nat)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldCap physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max 64 reallocSN
  pre := fun rb =>
    let oldReq := 104 * oldCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldCap < lenCap ∧
      (mode = .fresh → oldCap = exactVecCap oldCap) ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      growP ≤ physAvail ∧ growS ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap; let newReq := 104 * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heap (physAvail - growP) (slotsAvail - growS)

@[simp] theorem uGrow104GrowSpec_frameX16 (rsn lc : Nat) (mode : ChainCapMode) (gp gs : Nat)
    (sp op : BitVec 64) (bs : List (BitVec 8)) (oc pa sa : Nat) :
    (uGrow104GrowSpec heap block rsn lc mode gp gs sp op bs oc pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem uGrow104GrowSpec_frameX30 (rsn lc : Nat) (mode : ChainCapMode) (gp gs : Nat)
    (sp op : BitVec 64) (bs : List (BitVec 8)) (oc pa sa : Nat) :
    (uGrow104GrowSpec heap block rsn lc mode gp gs sp op bs oc pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end USpecs

/-! ## 4. Parametric `ProtoMergeEnv` Structure & Derived Costs/Stack Bounds -/

/-- Parametric allocator & protobuf-primitive environment unifying `MallocngIface` and `.gib2`
`DeserHeap0` / `DeserErr` across `Chain::merge` (`P031`) and `SessionStructure::merge_field` (`P029`). -/
structure ProtoMergeEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  /-- Error-path heap at error-push tier `lvl ∈ {0, 1, 2}` and target floor `(errPOut, errSOut)`. -/
  ErrHeap : Nat → Nat → Nat → SepProp
  mallocStackNeed : Nat
  reallocStackNeed : Nat
  freeStackNeed : Nat
  lenCap : Nat
  lenCap_le : lenCap ≤ PROTO_LEN_CAP
  errP : Nat
  errS : Nat
  errPushP : Nat
  errPushS : Nat
  err72P : Nat
  err72S : Nat
  err_sum_eq : err72P + errPushP = errP ∧ err72S + errPushS = errS
  bytesP : WireType → List (BitVec 8) → Nat
  bytesS : WireType → List (BitVec 8) → Nat
  grow104P : ChainCapMode → Nat → Nat
  grow104S : ChainCapMode → Nat → Nat
  Heap_mono : ∀ {pa pa' sa sa'}, pa' ≤ pa → sa' ≤ sa → Heap pa sa ⊢ Heap pa' sa'
  ErrHeap_mono : ∀ {t1 t2 p1 p2 s1 s2}, t1 ≤ t2 → p2 ≤ p1 → s2 ≤ s1 → ErrHeap t1 p1 s1 ⊢ ErrHeap t2 p2 s2
  enter_err72_from_heap : ∀ {paCur saCur errPOut errSOut targetTier : Nat},
      targetTier ≤ 2 → errPOut + err72P ≤ paCur → errSOut + err72S ≤ saCur →
      ∀ {pc : BitVec 64} {Pre P : SepProp} {post : BitVec 64 → SepProp},
      (Pre ⊢ Heap paCur saCur ∗ P) →
      (∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
        mErr.Block = Block → mErr.mallocStackNeed = mallocStackNeed →
        mErr.reallocStackNeed = reallocStackNeed → mErr.freeStackNeed = freeStackNeed →
        ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
        paFloorE + mallocPhysCost 72 ≤ paE → saFloorE + mallocSlotsCost 72 ≤ saE →
        (∀ pa' sa', paFloorE ≤ pa' → saFloorE ≤ sa' → mErr.Heap pa' sa' ⊢ ErrHeap targetTier errPOut errSOut) →
        Reaches onExit pc (P ∗ mErr.Heap paE saE) post) → Reaches onExit pc Pre post
  enter_err_from_heap : ∀ {paCur saCur errPOut errSOut targetTier : Nat},
      targetTier ≤ 2 → errPOut + errP ≤ paCur → errSOut + errS ≤ saCur →
      ∀ {pc : BitVec 64} {Pre P : SepProp} {post : BitVec 64 → SepProp},
      (Pre ⊢ Heap paCur saCur ∗ P) →
      (∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
        mErr.Block = Block → mErr.mallocStackNeed = mallocStackNeed →
        mErr.reallocStackNeed = reallocStackNeed → mErr.freeStackNeed = freeStackNeed →
        ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
        paFloorE + mallocPhysCost 72 + mallocPhysCost 128 ≤ paE →
        saFloorE + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ saE →
        (∀ pa' sa', paFloorE ≤ pa' → saFloorE ≤ sa' → mErr.Heap pa' sa' ⊢ ErrHeap targetTier errPOut errSOut) →
        Reaches onExit pc (P ∗ mErr.Heap paE saE) post) → Reaches onExit pc Pre post
  enter_err_from_tier : ∀ {srcTier targetTier errPIn errSIn errPOut errSOut : Nat},
      srcTier < targetTier → targetTier ≤ 2 → errPOut + errPushP ≤ errPIn → errSOut + errPushS ≤ errSIn →
      ∀ {pc : BitVec 64} {Pre P : SepProp} {post : BitVec 64 → SepProp},
      (Pre ⊢ ErrHeap srcTier errPIn errSIn ∗ P) →
      (∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
        mErr.Block = Block → mErr.mallocStackNeed = mallocStackNeed →
        mErr.reallocStackNeed = reallocStackNeed → mErr.freeStackNeed = freeStackNeed →
        ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
        paFloorE + mallocPhysCost 128 ≤ paE → saFloorE + mallocSlotsCost 128 ≤ saE →
        (∀ pa' sa', paFloorE ≤ pa' → saFloorE ≤ sa' → mErr.Heap pa' sa' ⊢ ErrHeap targetTier errPOut errSOut) →
        Reaches onExit pc (P ∗ mErr.Heap paE saE) post) → Reaches onExit pc Pre post
  enter_err_no_alloc : ∀ {srcTier targetTier errPIn errSIn errPOut errSOut : Nat},
      srcTier ≤ targetTier → targetTier ≤ 2 → errPOut ≤ errPIn → errSOut ≤ errSIn →
      ∀ {pc : BitVec 64} {Pre P : SepProp} {post : BitVec 64 → SepProp},
      (Pre ⊢ ErrHeap srcTier errPIn errSIn ∗ P) →
      (∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
        mErr.Block = Block → mErr.mallocStackNeed = mallocStackNeed →
        mErr.reallocStackNeed = reallocStackNeed → mErr.freeStackNeed = freeStackNeed →
        ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
        paFloorE ≤ paE → saFloorE ≤ saE →
        (∀ pa' sa', paFloorE ≤ pa' → saFloorE ≤ sa' → mErr.Heap pa' sa' ⊢ ErrHeap targetTier errPOut errSOut) →
        Reaches onExit pc (P ∗ mErr.Heap paE saE) post) → Reaches onExit pc Pre post
  sub_decode_varint_slice_ok : ∀ sretPtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (uSubDecodeVarintSliceSpec Heap Block ErrHeap mallocStackNeed errP errS err72P err72S sretPtr dataPtr dq bs cur pa sa)
  sub_decode_varint_slow_ok : ∀ bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (uSubDecodeVarintSlowSpec Heap Block ErrHeap mallocStackNeed errP errS err72P err72S bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
  sub_int32_merge_ok : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (uSubInt32MergeSpec Heap Block ErrHeap mallocStackNeed errP errS err72P err72S wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa)
  sub_uint64_merge_ok : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostUint64MergeAtom.id) ctx
      (uSubUint64MergeSpec Heap Block ErrHeap mallocStackNeed errP errS err72P err72S wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa)
  sub_bytes_merge_ok : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (uSubBytesMergeSpec Heap Block ErrHeap mallocStackNeed reallocStackNeed freeStackNeed
        errPushP errPushS bytesP bytesS wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa)
  sub_skip_field_ok : ∀ wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (uSubSkipFieldSpec Heap Block ErrHeap mallocStackNeed errP errS err72P err72S wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
  grow_104_fresh_ok : ∀ mode selfPtr oldPtr pa sa,
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (uGrow104FreshSpec Heap Block mallocStackNeed (grow104P mode 0) (grow104S mode 0) selfPtr oldPtr pa sa)
  grow_104_grow_ok : ∀ mode selfPtr oldPtr bs oldCap pa sa,
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (uGrow104GrowSpec Heap Block reallocStackNeed lenCap mode (grow104P mode oldCap) (grow104S mode oldCap) selfPtr oldPtr bs oldCap pa sa)

namespace ProtoMergeEnv

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (E : ProtoMergeEnv onExit pl ctx)

@[expose] def allocStack : Nat := uAllocStack E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
@[expose] def chainSubStack (depth : Nat) : Nat := 96 * depth + 400 + E.allocStack
@[expose] def ssSubStack (depth : Nat) : Nat := 272 + E.chainSubStack depth

theorem ss_stackNeed_eq (depth : Nat) : E.ssSubStack depth + 240 = 512 + E.chainSubStack depth := by
  unfold ssSubStack; omega

theorem chainSubStack_eq_of_stacks (m : MallocngIface onExit pl) (depth : Nat)
    (hm : m.mallocStackNeed = E.mallocStackNeed) (hr : m.reallocStackNeed = E.reallocStackNeed)
    (hf : m.freeStackNeed = E.freeStackNeed) : chainMergeSubStack depth m = E.chainSubStack depth := by
  unfold chainMergeSubStack mergeAllocStack chainSubStack allocStack uAllocStack; rw [hm, hr, hf]

theorem chainSubStack_bounds (depth : Nat) (hd2 : 2 ≤ depth) :
    80 + 32 + E.mallocStackNeed ≤ E.chainSubStack depth ∧ 96 + E.mallocStackNeed ≤ E.chainSubStack depth ∧
    192 + E.mallocStackNeed ≤ E.chainSubStack depth ∧ 224 + (176 + E.allocStack) ≤ E.chainSubStack depth ∧
    96 * ((depth - 1) + 1) + 192 + E.mallocStackNeed ≤ E.chainSubStack depth ∧
    96 * ((depth - 2) + 1) + 192 + E.mallocStackNeed ≤ E.chainSubStack depth ∧
    112 + E.mallocStackNeed ≤ E.chainSubStack depth ∧ 112 + Nat.max 64 E.reallocStackNeed ≤ E.chainSubStack depth ∧
    32 + E.mallocStackNeed ≤ E.chainSubStack depth ∧
    176 + Nat.max E.mallocStackNeed E.reallocStackNeed ≤ E.chainSubStack depth ∧
    E.freeStackNeed ≤ E.chainSubStack depth := by
  have hm : E.mallocStackNeed ≤ E.allocStack := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : E.reallocStackNeed ≤ E.allocStack := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : E.freeStackNeed ≤ E.allocStack := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have h64 : 64 ≤ E.allocStack := Nat.le_max_left _ _
  have hmr : E.mallocStackNeed.max E.reallocStackNeed ≤ E.allocStack := Nat.max_le.mpr ⟨hm, hr⟩
  have h64r : (64 : Nat).max E.reallocStackNeed ≤ E.allocStack := Nat.max_le.mpr ⟨h64, hr⟩
  unfold chainSubStack
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem ssSubStack_bounds (depth : Nat) (hd2 : 2 ≤ depth) :
    256 + E.chainSubStack depth ≤ E.ssSubStack depth ∧ 24 ≤ E.ssSubStack depth ∧
    80 + 32 + E.mallocStackNeed ≤ E.ssSubStack depth ∧ 96 + E.mallocStackNeed ≤ E.ssSubStack depth ∧
    192 + E.mallocStackNeed ≤ E.ssSubStack depth ∧ 224 + (176 + E.allocStack) ≤ E.ssSubStack depth ∧
    96 * ((depth - 1) + 1) + 192 + E.mallocStackNeed ≤ E.ssSubStack depth ∧
    112 + E.mallocStackNeed ≤ E.ssSubStack depth ∧ 112 + Nat.max 64 E.reallocStackNeed ≤ E.ssSubStack depth ∧
    32 + E.mallocStackNeed ≤ E.ssSubStack depth ∧
    176 + Nat.max E.mallocStackNeed E.reallocStackNeed ≤ E.ssSubStack depth ∧
    E.freeStackNeed ≤ E.ssSubStack depth ∧
    96 * (depth + 1) + 192 + E.mallocStackNeed ≤ 512 + E.chainSubStack depth := by
  have hb := E.chainSubStack_bounds depth hd2
  have hm : E.mallocStackNeed ≤ E.allocStack := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  unfold ssSubStack
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, ?_⟩; unfold chainSubStack; omega

/-! ### Derived Parametric Field Cost Functions -/

@[expose] def mkFieldP (_mk : ProtoMessageKeyData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 | 3 | 4 | 5 => E.bytesP wt bs | _ => E.errP
@[expose] def mkFieldS (_mk : ProtoMessageKeyData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 | 3 | 4 | 5 => E.bytesS wt bs | _ => E.errS
@[expose] def ckFieldP (_ck : ProtoChainKeyData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => E.bytesP wt bs | _ => E.errP
@[expose] def ckFieldS (_ck : ProtoChainKeyData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => E.bytesS wt bs | _ => E.errS

@[expose] def chainFieldP (mode : ChainCapMode) (depth : Nat)
    (ch : ProtoChainData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => E.bytesP wt bs
  | 3 => genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP wt (ch.chainKey.getD emptyChainKey) bs
  | 4 => genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP wt emptyMessageKey bs + E.grow104P mode ch.messageKeys.length
  | _ => E.errP

@[expose] def chainFieldS (mode : ChainCapMode) (depth : Nat)
    (ch : ProtoChainData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 | 2 => E.bytesS wt bs
  | 3 => genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS wt (ch.chainKey.getD emptyChainKey) bs
  | 4 => genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS wt emptyMessageKey bs + E.grow104S mode ch.messageKeys.length
  | _ => E.errS

@[expose] def chainMergeP (mode : ChainCapMode) (depth : Nat) (wt : WireType) (ch : ProtoChainData) (bs : List (BitVec 8)) : Nat :=
  genDelimitedCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP wt ch bs
@[expose] def chainMergeS (mode : ChainCapMode) (depth : Nat) (wt : WireType) (ch : ProtoChainData) (bs : List (BitVec 8)) : Nat :=
  genDelimitedCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS wt ch bs

@[expose] def ppkFieldP (_p : ProtoPendingPreKeyData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => E.bytesP wt bs | _ => E.errP
@[expose] def ppkFieldS (_p : ProtoPendingPreKeyData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => E.bytesS wt bs | _ => E.errS
@[expose] def pkbFieldP (_p : ProtoPendingKyberData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => E.bytesP wt bs | _ => E.errP
@[expose] def pkbFieldS (_p : ProtoPendingKyberData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with | 2 => E.bytesS wt bs | _ => E.errS

@[expose] def ssFieldP (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 13 | 15 => E.bytesP wt bs
  | 6 => match sd.senderChain with
    | none => E.chainMergeP .fresh depth wt emptyChain bs
    | some ch => E.chainMergeP .any depth wt ch bs
  | 7 => E.chainMergeP .fresh depth wt emptyChain bs + E.grow104P .any sd.receiverChains.length
  | 9 => genDelimitedCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldP E.errP wt (sd.pendingPreKey.getD emptyPendingPreKey) bs
  | 14 => genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldP E.errP wt (sd.pendingKyberPreKey.getD emptyPendingKyber) bs
  | _ => E.errP

@[expose] def ssFieldS (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 2 | 3 | 4 | 13 | 15 => E.bytesS wt bs
  | 6 => match sd.senderChain with
    | none => E.chainMergeS .fresh depth wt emptyChain bs
    | some ch => E.chainMergeS .any depth wt ch bs
  | 7 => E.chainMergeS .fresh depth wt emptyChain bs + E.grow104S .any sd.receiverChains.length
  | 9 => genDelimitedCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldS E.errS wt (sd.pendingPreKey.getD emptyPendingPreKey) bs
  | 14 => genDelimitedCost (mergePendingKyberField (depth - 1)) E.pkbFieldS E.errS wt (sd.pendingKyberPreKey.getD emptyPendingKyber) bs
  | _ => E.errS

end ProtoMergeEnv

/-! ## 5. Unified `ChainMergeUnifiedPost`, `SsMergeUnifiedPost`, & Error Bridges -/

/-- Unified postcondition for `Chain::merge` (`P031`) parameterized by `ProtoMergeEnv` and `ChainCapMode`. -/
@[expose] def ChainMergeUnifiedPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (physOut slotsOut : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (256 + E.chainSubStack depth) ∗
      match res with
      | some (ch', bs') =>
        ⌜rb'.x0 = 0#64⌝ ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut
      | none =>
        ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block chainPtr .full chErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrLeOwn E.Block 2 rb'.x0 ∗ E.ErrHeap 1 physOut slotsOut

/-- Unified postcondition for `SessionStructure::merge_field` (`P029`) parameterized by `ProtoMergeEnv`. -/
@[expose] def SsMergeUnifiedPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (res : Option (ProtoSessionData × List (BitVec 8)))
    (physOut slotsOut : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (512 + E.chainSubStack depth) ∗
      match res with
      | some (sd', bs') =>
        ⌜rb'.x0 = 0#64⌝ ∗ SessionStructureOwn E.Block selfPtr .full sd' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut
      | none =>
        ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn E.Block selfPtr .full sdErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrLeOwn E.Block 3 rb'.x0 ∗ E.ErrHeap 2 physOut slotsOut

section ChainErrBridges

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem chainMergePost_to_unified_none (E : ProtoMergeEnv onExit pl ctx)
    (mErr : MallocngIface onExit pl) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (paFloorE saFloorE physOut slotsOut : Nat) (rb : MachineRegs)
    (hBlk : mErr.Block = E.Block) (hm : mErr.mallocStackNeed = E.mallocStackNeed)
    (hr : mErr.reallocStackNeed = E.reallocStackNeed) (hf : mErr.freeStackNeed = E.freeStackNeed)
    (hHeap : ∀ pa' sa', paFloorE ≤ pa' → saFloorE ≤ sa' → mErr.Heap pa' sa' ⊢ E.ErrHeap 1 physOut slotsOut)
    (pc' : BitVec 64) :
    ChainMergePost mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq bs none paFloorE saFloorE rb pc' ⊢
      ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs none physOut slotsOut rb pc' := by
  unfold ChainMergePost ChainMergeUnifiedPost; rw [E.chainSubStack_eq_of_stacks mErr depth hm hr hf, hBlk]
  refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepExists_mono fun _ => sepExists_elim fun pa' => sepExists_elim fun sa' =>
      pure_sepConj_elim_left fun ⟨hp', hs'⟩ => ?_))))
  sep_rw [hHeap pa' sa' hp' hs']; sep_perm

variable {pc : BitVec 64} {Pre P : SepProp}
  (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
  (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (bs : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))

theorem reaches_chain_err72_from_heap (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hres : res = none) (hp : physOut + E.err72P ≤ paCur) (hs : slotsOut + E.err72S ≤ saCur)
    (hextract : Pre ⊢ E.Heap paCur saCur ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
      mErr.Block = E.Block → chainMergeSubStack depth mErr = E.chainSubStack depth →
      ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      paFloorE + mallocPhysCost 72 ≤ paE → saFloorE + mallocSlotsCost 72 ≤ saE →
      Reaches onExit pc (P ∗ mErr.Heap paE saE)
        (ChainMergePost mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res paFloorE saFloorE rb)) :
    Reaches onExit pc Pre
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  exact E.enter_err72_from_heap (targetTier := 1) (by decide) hp hs hextract
    fun mErr paE saE paFloorE saFloorE hBlk hm hr hf hext hmErr hpaE hsaE hHeap =>
      Reaches.mono_post
        (chainMergePost_to_unified_none E mErr mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs paFloorE saFloorE physOut slotsOut rb hBlk hm hr hf hHeap)
        (hk mErr paE saE paFloorE saFloorE hBlk (E.chainSubStack_eq_of_stacks mErr depth hm hr hf) hext hmErr hpaE hsaE)

theorem reaches_chain_err_from_heap (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hres : res = none) (hp : physOut + E.errP ≤ paCur) (hs : slotsOut + E.errS ≤ saCur)
    (hextract : Pre ⊢ E.Heap paCur saCur ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
      mErr.Block = E.Block → chainMergeSubStack depth mErr = E.chainSubStack depth →
      ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      paFloorE + mallocPhysCost 72 + mallocPhysCost 128 ≤ paE →
      saFloorE + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ saE →
      Reaches onExit pc (P ∗ mErr.Heap paE saE)
        (ChainMergePost mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res paFloorE saFloorE rb)) :
    Reaches onExit pc Pre
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  exact E.enter_err_from_heap (targetTier := 1) (by decide) hp hs hextract
    fun mErr paE saE paFloorE saFloorE hBlk hm hr hf hext hmErr hpaE hsaE hHeap =>
      Reaches.mono_post
        (chainMergePost_to_unified_none E mErr mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs paFloorE saFloorE physOut slotsOut rb hBlk hm hr hf hHeap)
        (hk mErr paE saE paFloorE saFloorE hBlk (E.chainSubStack_eq_of_stacks mErr depth hm hr hf) hext hmErr hpaE hsaE)

theorem reaches_chain_err_from_tier0 (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hres : res = none) (hp : physOut + E.errPushP ≤ errPIn) (hs : slotsOut + E.errPushS ≤ errSIn)
    (hextract : Pre ⊢ E.ErrHeap 0 errPIn errSIn ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
      mErr.Block = E.Block → chainMergeSubStack depth mErr = E.chainSubStack depth →
      ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      paFloorE + mallocPhysCost 128 ≤ paE → saFloorE + mallocSlotsCost 128 ≤ saE →
      Reaches onExit pc (P ∗ mErr.Heap paE saE)
        (ChainMergePost mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res paFloorE saFloorE rb)) :
    Reaches onExit pc Pre
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  exact E.enter_err_from_tier (srcTier := 0) (targetTier := 1) (by decide) (by decide) hp hs hextract
    fun mErr paE saE paFloorE saFloorE hBlk hm hr hf hext hmErr hpaE hsaE hHeap =>
      Reaches.mono_post
        (chainMergePost_to_unified_none E mErr mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs paFloorE saFloorE physOut slotsOut rb hBlk hm hr hf hHeap)
        (hk mErr paE saE paFloorE saFloorE hBlk (E.chainSubStack_eq_of_stacks mErr depth hm hr hf) hext hmErr hpaE hsaE)

theorem reaches_chain_err_no_alloc (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hres : res = none) (hp : physOut ≤ errPIn) (hs : slotsOut ≤ errSIn)
    (hextract : Pre ⊢ E.ErrHeap 0 errPIn errSIn ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
      mErr.Block = E.Block → chainMergeSubStack depth mErr = E.chainSubStack depth →
      ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      paFloorE ≤ paE → saFloorE ≤ saE →
      Reaches onExit pc (P ∗ mErr.Heap paE saE)
        (ChainMergePost mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res paFloorE saFloorE rb)) :
    Reaches onExit pc Pre
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  exact E.enter_err_no_alloc (srcTier := 0) (targetTier := 1) (by decide) (by decide) hp hs hextract
    fun mErr paE saE paFloorE saFloorE hBlk hm hr hf hext hmErr hpaE hsaE hHeap =>
      Reaches.mono_post
        (chainMergePost_to_unified_none E mErr mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs paFloorE saFloorE physOut slotsOut rb hBlk hm hr hf hHeap)
        (hk mErr paE saE paFloorE saFloorE hBlk (E.chainSubStack_eq_of_stacks mErr depth hm hr hf) hext hmErr hpaE hsaE)

end ChainErrBridges

/-! ## 6. Standard `MallocngIface` Instantiation (`ProtoMergeEnv.ofMallocng`) -/

private theorem grow104_bounds_mallocng {len : Nat} (_h1 : 1 ≤ len) (hlen : len < PROTO_LEN_CAP) :
    104 * rawVecGrowOneCap len ≤ MAX_MALLOC_REQ ∧
    reallocPhysCost (104 * rawVecGrowOneCap len) ≤ grow104Phys len ∧
    reallocSlotsCost (104 * rawVecGrowOneCap len) ≤ grow104Slots len := by
  have hcap : PROTO_LEN_CAP = 67108864 := rfl
  dsimp only [rawVecGrowOneCap, grow104Phys, grow104Slots]
  have hmc : (2 * len).max 4 = Nat.max 4 (2 * len) := Nat.max_comm _ _
  rw [hmc]
  have : Nat.max 4 (2 * len) ≤ 2 * 67108864 := by rw [Nat.max_le]; omega
  exact ⟨by unfold MAX_MALLOC_REQ; omega, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem pack_mallocng_errHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {errPOut errSOut pa' sa' : Nat}
    (hpa' : errPOut ≤ pa') (hsa' : errSOut ≤ sa') :
    m.Heap pa' sa' ⊢ ∃ₛ pa sa : Nat, ⌜errPOut ≤ pa ∧ errSOut ≤ sa⌝ ∗ m.Heap pa sa :=
  Entails.trans (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl)
    (Entails.trans (sepExists_intro (fun sa => ⌜errPOut ≤ pa' ∧ errSOut ≤ sa⌝ ∗ m.Heap pa' sa) sa')
      (sepExists_intro (fun pa => ∃ₛ sa : Nat, ⌜errPOut ≤ pa ∧ errSOut ≤ sa⌝ ∗ m.Heap pa sa) pa'))

private theorem mono_r5 {A B C D E P Q : SepProp} (h : P ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h))))

private theorem mono_r6 {A B C D E F P Q : SepProp} (h : P ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ Q) :=
  sepConj_mono_right _ (mono_r5 h)

section OfMallocng

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (hext : ProtocolMergeExtDeps onExit pl ctx m)
  (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)

include hpl halloc hrt hm

/-- Canonical `ProtoMergeEnv` instance backed by any `MallocngIface m` and `ProtocolMergeExtDeps`. -/
@[expose] def ProtoMergeEnv.ofMallocng : ProtoMergeEnv onExit pl ctx where
  Heap := m.Heap; Block := m.Block
  ErrHeap := fun _ errPOut errSOut => ∃ₛ pa sa : Nat, ⌜errPOut ≤ pa ∧ errSOut ≤ sa⌝ ∗ m.Heap pa sa
  mallocStackNeed := m.mallocStackNeed; reallocStackNeed := m.reallocStackNeed; freeStackNeed := m.freeStackNeed
  lenCap := PROTO_LEN_CAP; lenCap_le := Nat.le_refl _
  errP := varintErrPhys; errS := varintErrSlots; errPushP := mallocPhysCost 128; errPushS := mallocSlotsCost 128
  err72P := mallocPhysCost 72; err72S := mallocSlotsCost 72; err_sum_eq := ⟨rfl, rfl⟩
  bytesP := fun _ bs => bytesFieldPhys bs.length; bytesS := fun _ _ => bytesFieldSlots
  grow104P := fun _ len => grow104Phys len; grow104S := fun _ len => grow104Slots len
  Heap_mono := m.Heap_mono
  ErrHeap_mono := fun _ hp hs => sepExists_mono fun _ => sepExists_mono fun _ =>
    pure_sepConj_elim_left fun ⟨h1, h2⟩ => pure_sepConj_intro_left ⟨Nat.le_trans hp h1, Nat.le_trans hs h2⟩ Entails.rfl
  enter_err72_from_heap := fun {paCur saCur errPOut errSOut _} _ hp hs _ _ _ _ hextract hk =>
    Reaches.mono_pre (Entails.trans hextract (by sep_perm))
      (hk m paCur saCur errPOut errSOut rfl rfl rfl rfl hext hm hp hs fun _ _ h1 h2 => pack_mallocng_errHeap m h1 h2)
  enter_err_from_heap := fun {paCur saCur errPOut errSOut _} _ hp hs _ _ _ _ hextract hk =>
    Reaches.mono_pre (Entails.trans hextract (by sep_perm))
      (hk m paCur saCur errPOut errSOut rfl rfl rfl rfl hext hm
        (by unfold varintErrPhys at hp; omega) (by unfold varintErrSlots at hs; omega)
        fun _ _ h1 h2 => pack_mallocng_errHeap m h1 h2)
  enter_err_from_tier := fun {_ _ _ _ errPOut errSOut} _ _ hp hs _ _ _ _ hextract hk => by
    refine Reaches.mono_pre hextract ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pa => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun sa => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hpa, hsa⟩ => Reaches.mono_pre (by sep_perm)
      (hk m pa sa errPOut errSOut rfl rfl rfl rfl hext hm (by omega) (by omega) fun _ _ h1 h2 => pack_mallocng_errHeap m h1 h2)
  enter_err_no_alloc := fun {_ _ _ _ errPOut errSOut} _ _ hp hs _ _ _ _ hextract hk => by
    refine Reaches.mono_pre hextract ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pa => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun sa => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hpa, hsa⟩ => Reaches.mono_pre (by sep_perm)
      (hk m pa sa errPOut errSOut rfl rfl rfl rfl hext hm (by omega) (by omega) fun _ _ h1 h2 => pack_mallocng_errHeap m h1 h2)
  sub_decode_varint_slice_ok := fun sretPtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_decode_varint_slice_ok hext.prost sretPtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [subDecodeVarintSliceSpec, uSubDecodeVarintSliceSpec]
      cases decodeVarint cur with
      | some _ => exact Entails.rfl
      | none => exact sepExists_mono fun _ => sepExists_mono fun _ => mono_r6 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  sub_decode_varint_slow_ok := fun bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_decode_varint_slow_ok hext bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [subDecodeVarintSlowSpec, uSubDecodeVarintSlowSpec]
      cases decodeVarint cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  sub_int32_merge_ok := fun wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_int32_merge_ok hext.prost wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [subInt32MergeSpec, uSubInt32MergeSpec]
      cases mergeInt32 wt cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  sub_uint64_merge_ok := fun wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_uint64_merge_ok hext.prost wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [subUint64MergeSpec, uSubUint64MergeSpec]
      cases mergeUint64 wt cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  sub_bytes_merge_ok := fun wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_bytes_merge_vec_ok hext.prost wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa)
    · dsimp only [subBytesMergeVecSpec, uSubBytesMergeSpec, prostBytesMergeSubStack, uAllocStack]; exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [subBytesMergeVecSpec, uSubBytesMergeSpec]
      cases mergeBytes wt cur with
      | some _ =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨hr0, hp', hs', hle', hdrop'⟩ =>
            pure_sepConj_intro_left ⟨hr0, hle', hdrop'⟩
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hp' hs'))))
      | none =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨_, _, _, _⟩ => mono_r5 (pack_mallocng_errHeap m (by omega) (by omega))
  sub_skip_field_ok := fun wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_skip_field_ok hext.prost wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [subSkipFieldSpec, uSubSkipFieldSpec]
      cases skipUnknownAt subDepth tag wt cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  grow_104_fresh_ok := fun _ selfPtr oldPtr pa sa => by
    have hp416 : mallocPhysCost (104 * 4) ≤ varintErrPhys := by decide
    have hs416 : mallocSlotsCost (104 * 4) ≤ varintErrSlots := by decide
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (grow_one_chain_fresh_sym_ok m selfPtr oldPtr pa sa hpl halloc hrt hm)
    · exact Nat.le_refl _
    · dsimp only [uGrow104FreshSpec, rawVecGrowOneFreshSpec]
      exact pure_sepConj_elim_left fun ⟨hx0, h16, hpa, hsa⟩ => by
        unfold grow104Phys at hpa; unfold grow104Slots at hsa
        exact pure_sepConj_intro_left ⟨hx0, h16, by decide, by omega, by omega⟩ Entails.rfl
    · dsimp only [uGrow104FreshSpec, rawVecGrowOneFreshSpec]
      exact sepExists_mono fun _ => mono_r5 (by unfold grow104Phys grow104Slots; exact m.Heap_mono (by omega) (by omega))
  grow_104_grow_ok := fun _ selfPtr oldPtr bs oldCap pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (grow_one_chain_grow_sym_ok m selfPtr oldPtr oldCap bs pa sa hpl halloc hrt hm)
    · exact Nat.le_refl _
    · dsimp only [uGrow104GrowSpec, rawVecGrowOneGrowSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, h16, h1, hlt, _, hnz, hbs, hpa, hsa⟩ => ?_
      obtain ⟨hmax, hgp, hgs⟩ := grow104_bounds_mallocng h1 hlt
      exact pure_sepConj_intro_left ⟨hx0, h16, h1, hnz, hbs, hmax, Nat.le_trans hgp hpa, Nat.le_trans hgs hsa⟩ Entails.rfl
    · dsimp only [uGrow104GrowSpec, rawVecGrowOneGrowSpec]
      exact sepExists_mono fun _ => mono_r6 (by
        unfold grow104Phys grow104Slots rawVecGrowOneCap
        have hmc : (2 * oldCap).max 4 = Nat.max 4 (2 * oldCap) := Nat.max_comm _ _
        rw [hmc]
        exact m.Heap_mono (by omega) (by omega))

/-! ## 7. Definitional Cost-Alignment Lemmas for `ProtoMergeEnv.ofMallocng` -/

theorem ofMallocng_chainMergeP_eq (mode : ChainCapMode) (depth : Nat) (wt : WireType)
    (ch : ProtoChainData) (bs : List (BitVec 8)) :
    (ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm).chainMergeP mode depth wt ch bs =
      chainMergePhys depth wt ch bs := by
  unfold ProtoMergeEnv.chainMergeP chainMergePhys; dsimp only [ProtoMergeEnv.ofMallocng]
  refine (genDelimitedCost_congr (mergeChainField depth) (fun ch' tag wt' bs' => ?_) varintErrPhys wt ch bs).trans
    (genDelimitedCost_eq_lengthDelimitedPhys _ _ wt ch bs)
  unfold ProtoMergeEnv.chainFieldP chainFieldPhys; dsimp only [ProtoMergeEnv.ofMallocng]
  match tag with
  | 1 | 2 | 0 | _ + 5 => rfl
  | 3 =>
    refine (genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrPhys wt' _ bs').trans (genDelimitedCost_eq_lengthDelimitedPhys _ _ wt' _ bs')
    unfold ProtoMergeEnv.ckFieldP ckFieldPhys; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 0 | 1 | _ + 3 => rfl
  | 4 =>
    refine congrArg (· + grow104Phys ch'.messageKeys.length)
      ((genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrPhys wt' emptyMessageKey bs').trans (genDelimitedCost_eq_lengthDelimitedPhys _ _ wt' _ bs'))
    unfold ProtoMergeEnv.mkFieldP mkFieldPhys; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 3 | 4 | 5 | 0 | 1 | _ + 6 => rfl

theorem ofMallocng_chainMergeS_eq (mode : ChainCapMode) (depth : Nat) (wt : WireType)
    (ch : ProtoChainData) (bs : List (BitVec 8)) :
    (ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm).chainMergeS mode depth wt ch bs =
      chainMergeSlots depth wt ch bs := by
  unfold ProtoMergeEnv.chainMergeS chainMergeSlots; dsimp only [ProtoMergeEnv.ofMallocng]
  refine (genDelimitedCost_congr (mergeChainField depth) (fun ch' tag wt' bs' => ?_) varintErrSlots wt ch bs).trans
    (genDelimitedCost_eq_lengthDelimitedSlots _ _ wt ch bs)
  unfold ProtoMergeEnv.chainFieldS chainFieldSlots; dsimp only [ProtoMergeEnv.ofMallocng]
  match tag with
  | 1 | 2 | 0 | _ + 5 => rfl
  | 3 =>
    refine (genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrSlots wt' _ bs').trans (genDelimitedCost_eq_lengthDelimitedSlots _ _ wt' _ bs')
    unfold ProtoMergeEnv.ckFieldS ckFieldSlots; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 0 | 1 | _ + 3 => rfl
  | 4 =>
    refine congrArg (· + grow104Slots ch'.messageKeys.length)
      ((genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrSlots wt' emptyMessageKey bs').trans (genDelimitedCost_eq_lengthDelimitedSlots _ _ wt' _ bs'))
    unfold ProtoMergeEnv.mkFieldS mkFieldSlots; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 3 | 4 | 5 | 0 | 1 | _ + 6 => rfl

theorem ofMallocng_ssFieldP_eq (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) :
    (ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm).ssFieldP depth sd tag wt bs =
      ssMergeFieldPhys depth sd tag wt bs := by
  match tag with
  | 2 | 3 | 4 | 13 | 15 | 0 | 1 | 5 | 8 | 10 | 11 | 12 | _ + 16 => rfl
  | 6 =>
    unfold ProtoMergeEnv.ssFieldP ssMergeFieldPhys
    cases sd.senderChain with
    | none => exact ofMallocng_chainMergeP_eq m hext hpl halloc hrt hm .fresh depth wt emptyChain bs
    | some ch => exact ofMallocng_chainMergeP_eq m hext hpl halloc hrt hm .any depth wt ch bs
  | 7 => unfold ProtoMergeEnv.ssFieldP ssMergeFieldPhys; rw [ofMallocng_chainMergeP_eq m hext hpl halloc hrt hm .fresh depth wt emptyChain bs]; rfl
  | 9 =>
    unfold ProtoMergeEnv.ssFieldP ssMergeFieldPhys; dsimp only [ProtoMergeEnv.ofMallocng]
    refine (genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrPhys wt _ bs).trans (genDelimitedCost_eq_lengthDelimitedPhys _ _ wt _ bs)
    unfold ProtoMergeEnv.ppkFieldP ppkFieldPhys; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 0 | 1 | _ + 3 => rfl
  | 14 =>
    unfold ProtoMergeEnv.ssFieldP ssMergeFieldPhys; dsimp only [ProtoMergeEnv.ofMallocng]
    refine (genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrPhys wt _ bs).trans (genDelimitedCost_eq_lengthDelimitedPhys _ _ wt _ bs)
    unfold ProtoMergeEnv.pkbFieldP pkbFieldPhys; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 0 | 1 | _ + 3 => rfl

theorem ofMallocng_ssFieldS_eq (depth : Nat) (sd : ProtoSessionData) (tag : Nat) (wt : WireType)
    (bs : List (BitVec 8)) :
    (ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm).ssFieldS depth sd tag wt bs =
      ssMergeFieldSlots depth sd tag wt bs := by
  match tag with
  | 2 | 3 | 4 | 13 | 15 | 0 | 1 | 5 | 8 | 10 | 11 | 12 | _ + 16 => rfl
  | 6 =>
    unfold ProtoMergeEnv.ssFieldS ssMergeFieldSlots
    cases sd.senderChain with
    | none => exact ofMallocng_chainMergeS_eq m hext hpl halloc hrt hm .fresh depth wt emptyChain bs
    | some ch => exact ofMallocng_chainMergeS_eq m hext hpl halloc hrt hm .any depth wt ch bs
  | 7 => unfold ProtoMergeEnv.ssFieldS ssMergeFieldSlots; rw [ofMallocng_chainMergeS_eq m hext hpl halloc hrt hm .fresh depth wt emptyChain bs]; rfl
  | 9 =>
    unfold ProtoMergeEnv.ssFieldS ssMergeFieldSlots; dsimp only [ProtoMergeEnv.ofMallocng]
    refine (genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrSlots wt _ bs).trans (genDelimitedCost_eq_lengthDelimitedSlots _ _ wt _ bs)
    unfold ProtoMergeEnv.ppkFieldS ppkFieldSlots; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 0 | 1 | _ + 3 => rfl
  | 14 =>
    unfold ProtoMergeEnv.ssFieldS ssMergeFieldSlots; dsimp only [ProtoMergeEnv.ofMallocng]
    refine (genDelimitedCost_congr _ (fun _ t _ _ => ?_) varintErrSlots wt _ bs).trans (genDelimitedCost_eq_lengthDelimitedSlots _ _ wt _ bs)
    unfold ProtoMergeEnv.pkbFieldS pkbFieldSlots; dsimp only [ProtoMergeEnv.ofMallocng]; match t with | 2 | 0 | 1 | _ + 3 => rfl

end OfMallocng

/-! ## 8. Unified `uChainMergeSpec` -/

/-- Unified `AbiSpec` for `Chain::merge` (`P031`) parameterized by `ProtoMergeEnv` and `ChainCapMode`. -/
@[expose] def uChainMergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 256 + E.chainSubStack depth
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧ 2 ≤ depth ∧ depth < 2 ^ 32 ∧
      bs.length ≤ E.lenCap ∧ ch.messageKeys.length + bs.length ≤ E.lenCap ∧
      E.chainMergeP mode depth wt ch bs ≤ physAvail ∧ E.chainMergeS mode depth wt ch bs ≤ slotsAvail⌝ ∗
    ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match LibsignalBinary.Proofs.Protocol.SessionMerge1a.mergeChain depth wt ch bs with
    | some (ch', bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      E.Heap ((physAvail - E.chainMergeP mode depth wt ch bs) + E.errPushP)
        ((slotsAvail - E.chainMergeS mode depth wt ch bs) + E.errPushS)
    | none =>
      ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block chainPtr .full chErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn E.Block 2 rb'.x0 ∗
        E.ErrHeap 1 ((physAvail - E.chainMergeP mode depth wt ch bs) + E.errPushP)
          ((slotsAvail - E.chainMergeS mode depth wt ch bs) + E.errPushS)

@[simp] theorem uChainMergeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (cp bp sp dp : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (uChainMergeSpec E mode wt depth cp bp sp dp dq ch bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases LibsignalBinary.Proofs.Protocol.SessionMerge1a.mergeChain depth wt ch bs <;> rfl⟩

@[simp] theorem uChainMergeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (cp bp sp dp : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (uChainMergeSpec E mode wt depth cp bp sp dp dq ch bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases LibsignalBinary.Proofs.Protocol.SessionMerge1a.mergeChain depth wt ch bs <;> rfl⟩

end LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs
