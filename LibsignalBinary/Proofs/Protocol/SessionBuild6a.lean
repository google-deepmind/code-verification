/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionState::with_receiver_chain` Specs & Relocation Helpers (`Protocol.SessionBuild6a`, `P059`)

`AbiSpec` definitions (`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateWithReceiverChainSpec`
plus exact arbitrary-length variant), destination-agnostic `RelocAny` byte-relocation combinators,
7-chunk `104`-byte split/join lemmas, and `memmove` in-buffer erasure helpers for `P059`
`SessionState::with_receiver_chain` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild6a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_nil
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  emp_sepConj sepConj_emp
  pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  memcpyAtom memmoveAtom memmoveInBufSpec memmove_in_buf_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.LibsignalSession (PublicKey ChainKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData ProtoSessionData
  ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  rawVecGrowOneCap RustVecU8CapOwn rustVecU8CapOwn_to_own
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19with_receiver_chainAtom
)

/-! ## 1. Atom, Symbol, Resource Bounds, & `AbiSpec` Definitions -/

abbrev sessionWithReceiverChainAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19with_receiver_chainAtom

@[expose] def sessionStateWithReceiverChainSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19with_receiver_chain"

@[expose] def chainGrowPhysNeed (len : Nat) : Nat :=
  Nat.max (mallocPhysCost 416) (reallocPhysCost (104 * rawVecGrowOneCap len))

@[expose] def chainGrowSlotsNeed (len : Nat) : Nat :=
  Nat.max (mallocSlotsCost 416) (reallocSlotsCost (104 * rawVecGrowOneCap len))

@[expose] def chainGrowMax5PhysNeed : Nat :=
  Nat.max (mallocPhysCost 416)
    (Nat.max (reallocPhysCost 416)
      (Nat.max (reallocPhysCost 624)
        (Nat.max (reallocPhysCost 832) (reallocPhysCost 1040))))

@[expose] def chainGrowMax5SlotsNeed : Nat :=
  Nat.max (mallocSlotsCost 416)
    (Nat.max (reallocSlotsCost 416)
      (Nat.max (reallocSlotsCost 624)
        (Nat.max (reallocSlotsCost 832) (reallocSlotsCost 1040))))

theorem chainGrow_le_max5_of_le5 {len : Nat} (h5 : len ≤ 5) :
    chainGrowPhysNeed len ≤ chainGrowMax5PhysNeed ∧
    chainGrowSlotsNeed len ≤ chainGrowMax5SlotsNeed ∧
    104 * rawVecGrowOneCap len ≤ MAX_MALLOC_REQ := by
  have hor : len = 0 ∨ len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

@[expose] def sessionStateWithReceiverChainExactPhysNeed (len : Nat) : Nat :=
  mallocPhysCost 32 + 2 * mallocPhysCost 33 + chainGrowPhysNeed len

@[expose] def sessionStateWithReceiverChainExactSlotsNeed (len : Nat) : Nat :=
  mallocSlotsCost 32 + 2 * mallocSlotsCost 33 + chainGrowSlotsNeed len

@[expose] def sessionStateWithReceiverChainPhysNeed : Nat :=
  mallocPhysCost 32 + 2 * mallocPhysCost 33 + chainGrowMax5PhysNeed

@[expose] def sessionStateWithReceiverChainSlotsNeed : Nat :=
  mallocSlotsCost 32 + 2 * mallocSlotsCost 33 + chainGrowMax5SlotsNeed

@[expose] def sessionStateWithReceiverChainStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) : Nat :=
  480 + Nat.max (Nat.max 64 m.reallocStackNeed) (Nat.max m.mallocStackNeed m.freeStackNeed)

/-- `SessionState::with_receiver_chain(selfPtr @ x0, theirEk @ x1, ck @ x2, sret @ x8 : 344 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateWithReceiverChainSpec`). -/
@[expose] def sessionStateWithReceiverChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    SessionStructureOwn block selfPtr .full sd ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newRc : ProtoChainData :=
      { senderRatchetKey := theirEk.serialize
        senderRatchetKeyPrivate := []
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block sretPtr .full
        { sd with receiverChains := (sd.receiverChains ++ [newRc]).drop
                    ((sd.receiverChains.length + 1) - 5) } ∗
      ptsToUninit selfPtr 344 ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap pa sa

@[simp] theorem sessionStateWithReceiverChainSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithReceiverChainSpec heap block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateWithReceiverChainSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithReceiverChainSpec heap block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Exact arbitrary-length `AbiSpec` for `SessionState::with_receiver_chain`. -/
@[expose] def sessionStateWithReceiverChainExactSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    SessionStructureOwn block selfPtr .full sd ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newRc : ProtoChainData :=
      { senderRatchetKey := theirEk.serialize
        senderRatchetKeyPrivate := []
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block sretPtr .full
        { sd with receiverChains :=
            if 5 ≤ sd.receiverChains.length then sd.receiverChains.tail ++ [newRc]
            else sd.receiverChains ++ [newRc] } ∗
      ptsToUninit selfPtr 344 ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap pa sa

@[simp] theorem sessionStateWithReceiverChainExactSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithReceiverChainExactSpec heap block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateWithReceiverChainExactSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithReceiverChainExactSpec heap block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem recvChains_exact_eq_drop_of_le5 (chs : List ProtoChainData) (newRc : ProtoChainData)
    (h5 : chs.length ≤ 5) :
    (if 5 ≤ chs.length then chs.tail ++ [newRc] else chs ++ [newRc]) =
      (chs ++ [newRc]).drop ((chs.length + 1) - 5) := by
  by_cases hge : 5 ≤ chs.length
  · have heq5 : chs.length = 5 := by omega
    simp only [heq5]
    match chs, heq5 with
    | _ :: _, _ => rfl
  · simp only [hge, ↓reduceIte, show (chs.length + 1) - 5 = 0 by omega]; rfl

@[expose] def SessionReceiverFrame (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

/-! ## 2. `ProtoChainSliceOwn` Append & Destination-Agnostic Byte Relocation -/

theorem protoChainSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (dq : Dfrac) :
    ∀ (xs ys : List ProtoChainData),
      ProtoChainSliceOwn block base dq (xs ++ ys) =
        (ProtoChainSliceOwn block base dq xs ∗
         ProtoChainSliceOwn block (base + BitVec.ofNat 64 (104 * xs.length)) dq ys)
  | [], ys => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, ProtoChainSliceOwn, emp_sepConj]
    have h0 : (BitVec.ofNat 64 0) = 0#64 := rfl
    rw [h0, BitVec.add_zero]
  | ch :: rest, ys => by
    simp only [List.cons_append, List.length_cons, ProtoChainSliceOwn]
    rw [protoChainSliceOwn_append block (base + 104#64) dq rest ys]
    have hoff : (base + 104#64) + BitVec.ofNat 64 (104 * rest.length) =
        base + BitVec.ofNat 64 (104 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      have h104 : (104#64 : BitVec 64) = BitVec.ofNat 64 104 := rfl
      rw [h104, ← BitVec.ofNat_add, show 104 + 104 * rest.length = 104 * (rest.length + 1) by omega]
    rw [hoff]
    sep_perm

private theorem dst_add_bnd {dst : BitVec 64} {n1 n2 : Nat}
    (hdst : dst.toNat + (n1 + n2) ≤ 2 ^ 64) :
    dst.toNat + n1 ≤ 2 ^ 64 ∧ (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  refine ⟨by omega, ?_⟩
  by_cases hn1 : n1 = 0
  · subst hn1
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [h0, BitVec.add_zero]; omega
  · by_cases hn2 : n2 = 0
    · subst hn2; have := dst.add (BitVec.ofNat 64 n1) |>.isLt; omega
    · have hn1_lt : n1 < 2 ^ 64 := by omega
      have hmod : (BitVec.ofNat 64 n1).toNat = n1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt]
      have hlt : dst.toNat + (BitVec.ofNat 64 n1).toNat < 2 ^ 64 := by rw [hmod]; omega
      rw [BitVec.toNat_add_of_lt hlt, hmod]; omega

theorem unpack_vecU8_any (block : BitVec 64 → Nat → SepProp) (src : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block src .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ hs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hs.length = 24 ∧ cap < 2 ^ 63 ∧
          hs.take 8 = leBytes64 (BitVec.ofNat 64 cap) ∧
          ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full hs ∗ H) ⊢ RustVecU8CapOwn block dst .full cap bs⌝ ∗
        ptsTo src .full hs ∗ H := by
  dsimp only [RustVecU8Own]
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_hsrc, hlen, h63, hne, hbnd⟩
  let hs := leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length))
  let H : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full bs ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
       else emp)
  have hhdr : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (p + 8#64) .full bufPtr ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length)) =
      ptsTo p .full hs := by
    intro p
    have h16 := ptsToU64_pair_eq (p + 8#64) bufPtr (BitVec.ofNat 64 bs.length)
    rw [show (p + 8#64) + 8#64 = p + 16#64 by simp [BitVec.add_assoc]] at h16
    have h24 := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap))
      (bs2 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) (by simp)
    rw [show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 by simp] at h24
    dsimp only [hs]
    rw [h24]
    change (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
      (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length))) =
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsTo (p + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)))
    rw [h16]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ hs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  have hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hs ∗ H) ⊢ RustVecU8CapOwn block dst .full cap bs := by
    intro dst hdst
    dsimp only [RustVecU8CapOwn]
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [pure_eq_emp ⟨hdst, hlen, h63, hne, hbnd⟩, emp_sepConj, ← hhdr dst]
    dsimp only [H]; sep_perm
  have hhs_len : hs.length = 24 := by dsimp only [hs]; simp
  have hhs_take : hs.take 8 = leBytes64 (BitVec.ofNat 64 cap) := by
    dsimp only [hs]
    rw [List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  rw [pure_eq_emp ⟨hhs_len, h63, hhs_take, hpack⟩, emp_sepConj, ← hhdr src]
  dsimp only [H]; sep_perm

private theorem unpack_vecMk_any (block : BitVec 64 → Nat → SepProp) (src : BitVec 64)
    (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyOwn block src .full mks ⊢
      ∃ₛ hs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hs.length = 24 ∧
          ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full hs ∗ H) ⊢ VecProtoMessageKeyOwn block dst .full mks⌝ ∗
        ptsTo src .full hs ∗ H := by
  dsimp only [VecProtoMessageKeyOwn]
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_hsrc, hlen, h63, h104, hne, hal, hbnd⟩
  let hs := leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 mks.length))
  let H : SepProp :=
    if cap = 0 then emp
    else ProtoMessageKeySliceOwn block bufPtr .full mks ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
         block bufPtr (104 * cap)
       else emp)
  have hhdr : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (p + 8#64) .full bufPtr ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 mks.length)) =
      ptsTo p .full hs := by
    intro p
    have h16 := ptsToU64_pair_eq (p + 8#64) bufPtr (BitVec.ofNat 64 mks.length)
    rw [show (p + 8#64) + 8#64 = p + 16#64 by simp [BitVec.add_assoc]] at h16
    have h24 := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap))
      (bs2 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 mks.length)) (by simp)
    rw [show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 by simp] at h24
    dsimp only [hs]; rw [h24]
    change (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
      (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 mks.length))) =
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsTo (p + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 mks.length)))
    rw [h16]
  refine Entails.trans ?_ (sepExists_intro _ hs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  have hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hs ∗ H) ⊢ VecProtoMessageKeyOwn block dst .full mks := by
    intro dst hdst
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [pure_eq_emp ⟨hdst, hlen, h63, h104, hne, hal, hbnd⟩, emp_sepConj, ← hhdr dst]
    dsimp only [H]; sep_perm
  have hhs_len : hs.length = 24 := by dsimp only [hs]; simp
  rw [pure_eq_emp ⟨hhs_len, hpack⟩, emp_sepConj, ← hhdr src]
  dsimp only [H]; sep_perm

private theorem unpack_optCk_any (block : BitVec 64 → Nat → SepProp) (src : BitVec 64)
    (opt : Option ProtoChainKeyData) :
    OptProtoChainKeyOwn block src .full opt ⊢
      ∃ₛ hs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hs.length = 32 ∧
          ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
            (ptsTo dst .full hs ∗ H) ⊢ OptProtoChainKeyOwn block dst .full opt⌝ ∗
        ptsTo src .full hs ∗ H := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; intro ⟨_hsrc, htail⟩
    let hs := leBytes64 vecNoneNicheWord ++ tail
    have hjoin : ∀ p : BitVec 64,
        (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) = ptsTo p .full hs := by
      intro p
      have h := ptsTo_append (addr := p) (dq := .full)
        (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail) (by simp [htail])
      rw [show (leBytes64 vecNoneNicheWord).length = 8 by simp] at h
      exact h.symm
    refine Entails.trans ?_ (sepExists_intro _ hs)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    have hpack : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
        (ptsTo dst .full hs ∗ emp) ⊢ OptProtoChainKeyOwn block dst .full none := by
      intro dst hdst
      dsimp only [OptProtoChainKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      rw [pure_eq_emp ⟨hdst, htail⟩, emp_sepConj, ← hjoin dst]; sep_perm
    have hhs_len : hs.length = 32 := by dsimp only [hs]; simp [htail]
    rw [pure_eq_emp ⟨hhs_len, hpack⟩, emp_sepConj, sepConj_emp, hjoin src]
    exact Entails.rfl
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]
    apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; intro ⟨_hsrc, hpad⟩
    refine Entails.trans
      (Carbon.sepConj_mono_left _ (unpack_vecU8_any block src ck.key)) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro hs24
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro H24
    have h_assoc :
        ((⌜hs24.length = 24 ∧ cap < 2 ^ 63 ∧ hs24.take 8 = leBytes64 (BitVec.ofNat 64 cap) ∧
            ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
              (ptsTo dst .full hs24 ∗ H24) ⊢ RustVecU8CapOwn block dst .full cap ck.key⌝ ∗
          ptsTo src .full hs24 ∗ H24) ∗
         (ptsToU32 (src + 24#64) .full ck.index ∗ ptsTo (src + 28#64) .full pad)) ⊢
        (⌜hs24.length = 24 ∧ cap < 2 ^ 63 ∧ hs24.take 8 = leBytes64 (BitVec.ofNat 64 cap) ∧
            ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
              (ptsTo dst .full hs24 ∗ H24) ⊢ RustVecU8CapOwn block dst .full cap ck.key⌝ ∗
         (ptsTo src .full hs24 ∗ H24 ∗
          ptsToU32 (src + 24#64) .full ck.index ∗ ptsTo (src + 28#64) .full pad)) := by
      sep_perm
    refine Entails.trans h_assoc ?_
    apply pure_sepConj_elim_left; intro ⟨h24, _, _, hpack24⟩
    let tail8 := leBytes32 ck.index ++ pad
    let hs := hs24 ++ tail8
    have hjoin8 : ∀ p : BitVec 64,
        (ptsToU32 (p + 24#64) .full ck.index ∗ ptsTo (p + 28#64) .full pad) =
        ptsTo (p + 24#64) .full tail8 := by
      intro p
      have h := ptsTo_append (addr := p + 24#64) (dq := .full)
        (bs1 := leBytes32 ck.index) (bs2 := pad) (by simp [hpad])
      rw [show (leBytes32 ck.index).length = 4 by simp,
          show (p + 24#64) + 4#64 = p + 28#64 by simp [BitVec.add_assoc]] at h
      exact h.symm
    have hjoin32 : ∀ p : BitVec 64,
        (ptsTo p .full hs24 ∗ ptsTo (p + 24#64) .full tail8) = ptsTo p .full hs := by
      intro p
      have h := ptsTo_append (addr := p) (dq := .full)
        (bs1 := hs24) (bs2 := tail8) (by dsimp only [tail8]; simp [h24, hpad])
      rw [h24] at h; exact h.symm
    refine Entails.trans ?_ (sepExists_intro _ hs)
    refine Entails.trans ?_ (sepExists_intro _ H24)
    have hpack : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
        (ptsTo dst .full hs ∗ H24) ⊢ OptProtoChainKeyOwn block dst .full (some ck) := by
      intro dst hdst
      dsimp only [OptProtoChainKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad)
      have ⟨hd24, _⟩ := dst_add_bnd (n1 := 24) (n2 := 8) hdst
      rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj, ← hjoin32 dst, ← hjoin8 dst]
      have hp24 := Entails.trans (hpack24 dst hd24) rustVecU8CapOwn_to_own
      sep_rw [hp24]; sep_perm
    have hhs_len : hs.length = 32 := by dsimp only [hs, tail8]; simp [h24, hpad]
    rw [pure_eq_emp ⟨hhs_len, hpack⟩, emp_sepConj, ← hjoin32 src, ← hjoin8 src]
    sep_perm

@[expose] def ProtoChainCap0Own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap0 : Nat) (ch : ProtoChainData) : SepProp :=
  ⌜ptr.toNat + 104 ≤ 2 ^ 64⌝ ∗
  RustVecU8CapOwn block ptr .full cap0 ch.senderRatchetKey ∗
  RustVecU8Own block (ptr + 24#64) .full ch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyOwn block (ptr + 48#64) .full ch.messageKeys ∗
  OptProtoChainKeyOwn block (ptr + 72#64) .full ch.chainKey

theorem protoChainCap0Own_to_own {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {cap0 : Nat} {ch : ProtoChainData} :
    ProtoChainCap0Own block ptr cap0 ch ⊢ ProtoChainOwn block ptr .full ch := by
  dsimp only [ProtoChainCap0Own, ProtoChainOwn]
  sep_rw [rustVecU8CapOwn_to_own]; sep_perm

private theorem elim_pure_2nd {P : Prop} {X Y Z : SepProp}
    (hk : P → ((X ∗ Y) ⊢ Z)) : (X ∗ (⌜P⌝ ∗ Y)) ⊢ Z := by
  have h : (X ∗ (⌜P⌝ ∗ Y)) = (⌜P⌝ ∗ (X ∗ Y)) := by sep_perm
  rw [h]; exact pure_sepConj_elim_left hk

private theorem elim_pure_2nd_l {P : Prop} {X Y W Z : SepProp}
    (hk : P → (((X ∗ Y) ∗ W) ⊢ Z)) : (X ∗ ((⌜P⌝ ∗ Y) ∗ W)) ⊢ Z := by
  have h : (X ∗ ((⌜P⌝ ∗ Y) ∗ W)) = (⌜P⌝ ∗ ((X ∗ Y) ∗ W)) := by sep_perm
  rw [h]; exact pure_sepConj_elim_left hk

/-- Unpacks `ProtoChainOwn block src .full ch` into `104` contiguous bytes `bs`, a spatial frame `H`,
and the head `senderRatchetKey` capacity `cap0 < 2^63` (`bs.take 8 = leBytes64 (BitVec.ofNat 64 cap0)`),
with destination-agnostic reconstruction of `ProtoChainCap0Own` at any `dst`. -/
theorem unpack_protoChain_with_headCap (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (ch : ProtoChainData) :
    ProtoChainOwn block src .full ch ⊢
      ∃ₛ cap0 : Nat, ∃ₛ bs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜bs.length = 104 ∧ cap0 < 2 ^ 63 ∧
          bs.take 8 = leBytes64 (BitVec.ofNat 64 cap0) ∧
          ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ ProtoChainCap0Own block dst cap0 ch⌝ ∗
        ptsTo src .full bs ∗ H := by
  dsimp only [ProtoChainOwn]
  apply pure_sepConj_elim_left; intro _hsrc104
  have hu1 := unpack_vecU8_any block src ch.senderRatchetKey
  have hu2 := unpack_vecU8_any block (src + 24#64) ch.senderRatchetKeyPrivate
  have hu3 := unpack_vecMk_any block (src + 48#64) ch.messageKeys
  have hu4 := unpack_optCk_any block (src + 72#64) ch.chainKey
  refine Entails.trans
    (Carbon.sepConj_mono hu1 (Carbon.sepConj_mono hu2 (Carbon.sepConj_mono hu3 hu4))) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap0
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro b1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨hb1, hcap0, htake0, hp1⟩
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro cap1
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro b2
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro H2
  apply elim_pure_2nd_l; intro ⟨hb2, _, _, hp2⟩
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro b3
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro H3
  apply elim_pure_2nd_l; intro ⟨hb3, hp3⟩
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro b4
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro H4
  apply elim_pure_2nd; intro ⟨hb4, hp4⟩
  let bs := b1 ++ (b2 ++ (b3 ++ b4))
  let H := H1 ∗ H2 ∗ H3 ∗ H4
  have hjoin104 : ∀ p : BitVec 64,
      (ptsTo p .full b1 ∗ ptsTo (p + 24#64) .full b2 ∗
       ptsTo (p + 48#64) .full b3 ∗ ptsTo (p + 72#64) .full b4) =
      ptsTo p .full bs := by
    intro p
    have j34 := ptsTo_append (addr := p + 48#64) (dq := .full) (bs1 := b3) (bs2 := b4)
      (by omega)
    rw [hb3, show (p + 48#64) + 24#64 = p + 72#64 by simp [BitVec.add_assoc]] at j34
    have j234 := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := b2) (bs2 := b3 ++ b4)
      (by simp [hb2, hb3, hb4])
    rw [hb2, show (p + 24#64) + 24#64 = p + 48#64 by simp [BitVec.add_assoc]] at j234
    have j1234 := ptsTo_append (addr := p) (dq := .full) (bs1 := b1) (bs2 := b2 ++ (b3 ++ b4))
      (by simp [hb1, hb2, hb3, hb4])
    rw [hb1] at j1234
    dsimp only [bs]; rw [j1234, j234, j34]
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  have hpack : ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ H) ⊢ ProtoChainCap0Own block dst cap0 ch := by
    intro dst hdst
    have ⟨hd1, hd234⟩ := dst_add_bnd (n1 := 24) (n2 := 80) hdst
    have ⟨hd2, hd34⟩ := dst_add_bnd (n1 := 24) (n2 := 56) hd234
    have ⟨hd3, hd4⟩ := dst_add_bnd (n1 := 24) (n2 := 32) hd34
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd2 hd3 hd4
    dsimp only [ProtoChainCap0Own, H]
    rw [pure_eq_emp hdst, emp_sepConj, ← hjoin104 dst]
    have q1 := hp1 dst hd1
    have q2 := Entails.trans (hp2 (dst + 24#64) hd2) rustVecU8CapOwn_to_own
    have q3 := hp3 (dst + 48#64) hd3
    have q4 := hp4 (dst + 72#64) hd4
    sep_rw [q1]; sep_rw [q2]; sep_rw [q3]; sep_rw [q4]; sep_perm
  have hbs_len : bs.length = 104 := by dsimp only [bs]; simp [hb1, hb2, hb3, hb4]
  have hbs_take : bs.take 8 = leBytes64 (BitVec.ofNat 64 cap0) := by
    dsimp only [bs]
    rw [List.take_append_of_le_length (by omega)]
    exact htake0
  rw [pure_eq_emp ⟨hbs_len, hcap0, hbs_take, hpack⟩, emp_sepConj, ← hjoin104 src]
  dsimp only [H]; sep_perm

/-- Unpacks `ProtoChainSliceOwn block src .full chs` into `104 * chs.length` contiguous bytes `bs`
and a spatial frame `H`, with destination-agnostic reconstruction at any `dst`. -/
theorem unpack_protoChainSlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (chs : List ProtoChainData) (src : BitVec 64),
      104 * chs.length ≤ 2 ^ 64 →
      ProtoChainSliceOwn block src .full chs ⊢
        ∃ₛ bs : List (BitVec 8), ∃ₛ H : SepProp,
          ⌜bs.length = 104 * chs.length ∧
            ∀ dst : BitVec 64, dst.toNat + 104 * chs.length ≤ 2 ^ 64 →
              (ptsTo dst .full bs ∗ H) ⊢ ProtoChainSliceOwn block dst .full chs⌝ ∗
          ptsTo src .full bs ∗ H
  | [], src, _ => by
    simp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    have hpack : ∀ dst : BitVec 64, dst.toNat + 0 ≤ 2 ^ 64 →
        (ptsTo dst .full [] ∗ emp) ⊢ emp := by
      intro dst _; rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl
    rw [pure_eq_emp ⟨rfl, hpack⟩, emp_sepConj, ptsTo_nil, emp_sepConj]
    exact Entails.rfl
  | ch :: rest, src, hbnd => by
    simp only [ProtoChainSliceOwn, List.length_cons] at hbnd ⊢
    have hbnd_rest : 104 * rest.length ≤ 2 ^ 64 := by omega
    have hu_hd := unpack_protoChain_with_headCap block src ch
    have hu_tl := unpack_protoChainSlice block rest (src + 104#64) hbnd_rest
    refine Entails.trans (Carbon.sepConj_mono hu_hd hu_tl) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro _cap0
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bHd
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro HHd
    rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨hbHd, _, _, hpHd⟩
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro bTl
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro HTl
    apply elim_pure_2nd; intro ⟨hbTl, hpTl⟩
    let bs := bHd ++ bTl
    let H := HHd ∗ HTl
    have hjoin : ∀ p : BitVec 64,
        (ptsTo p .full bHd ∗ ptsTo (p + 104#64) .full bTl) = ptsTo p .full bs := by
      intro p
      have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bHd) (bs2 := bTl)
        (by omega)
      rw [hbHd] at h; exact h.symm
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ H)
    have hpack : ∀ dst : BitVec 64, dst.toNat + 104 * (rest.length + 1) ≤ 2 ^ 64 →
        (ptsTo dst .full bs ∗ H) ⊢
          (ProtoChainOwn block dst .full ch ∗
           ProtoChainSliceOwn block (dst + 104#64) .full rest) := by
      intro dst hdst
      have hdst' : dst.toNat + (104 + 104 * rest.length) ≤ 2 ^ 64 := by omega
      have ⟨hd1, hd2⟩ := dst_add_bnd (n1 := 104) (n2 := 104 * rest.length) hdst'
      dsimp only [H]
      rw [← hjoin dst]
      have q1 := Entails.trans (hpHd dst hd1) protoChainCap0Own_to_own
      have q2 := hpTl (dst + 104#64) hd2
      sep_rw [q1]; sep_rw [q2]; sep_perm
    have hbs_len : bs.length = 104 * (rest.length + 1) := by
      dsimp only [bs]; rw [List.length_append, hbHd, hbTl]; omega
    rw [pure_eq_emp ⟨hbs_len, hpack⟩, emp_sepConj, ← hjoin src]
    dsimp only [H]; sep_perm

/-! ## 3. 7-Chunk `104`-Byte Split (`[8, 16, 16, 16, 16, 16, 16]`) & `memmove` Erasure -/

/-- Splits a `104`-byte list `bs` with `bs.take 8 = leBytes64 w0` into `leBytes64 w0` plus six
`16`-byte chunks `c1..c6` matching `+0x2cc .. +0x340` of `with_receiver_chain`. -/
theorem split_104_8_6x16 {bs : List (BitVec 8)} {w0 : BitVec 64}
    (hlen : bs.length = 104) (htake : bs.take 8 = leBytes64 w0) :
    ∃ c1 c2 c3 c4 c5 c6 : List (BitVec 8),
      c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧
      c4.length = 16 ∧ c5.length = 16 ∧ c6.length = 16 ∧
      bs = leBytes64 w0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 := by
  let r1 := bs.drop 8
  let c1 := r1.take 16; let r2 := r1.drop 16
  let c2 := r2.take 16; let r3 := r2.drop 16
  let c3 := r3.take 16; let r4 := r3.drop 16
  let c4 := r4.take 16; let r5 := r4.drop 16
  let c5 := r5.take 16; let c6 := r5.drop 16
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [c1, r1]; simp [hlen]
  · dsimp only [c2, r2, r1]; simp [hlen]
  · dsimp only [c3, r3, r2, r1]; simp [hlen]
  · dsimp only [c4, r4, r3, r2, r1]; simp [hlen]
  · dsimp only [c5, r5, r4, r3, r2, r1]; simp [hlen]
  · dsimp only [c6, r5, r4, r3, r2, r1]; simp [hlen]
  · have h0 : bs = bs.take 8 ++ r1 := (List.take_append_drop 8 bs).symm
    have h1 : r1 = c1 ++ r2 := (List.take_append_drop 16 r1).symm
    have h2 : r2 = c2 ++ r3 := (List.take_append_drop 16 r2).symm
    have h3 : r3 = c3 ++ r4 := (List.take_append_drop 16 r3).symm
    have h4 : r4 = c4 ++ r5 := (List.take_append_drop 16 r4).symm
    have h5 : r5 = c5 ++ c6 := (List.take_append_drop 16 r5).symm
    rw [h0, htake, h1, h2, h3, h4, h5]
    simp only [List.append_assoc]

theorem ptsTo_104_split_7 (p : BitVec 64) (w0 : BitVec 64)
    (c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (h1 : c1.length = 16) (h2 : c2.length = 16) (h3 : c3.length = 16)
    (h4 : c4.length = 16) (h5 : c5.length = 16) (h6 : c6.length = 16) :
    ptsTo p .full (leBytes64 w0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6) =
      (ptsToU64 p .full w0 ∗
       ptsTo (p + 0x08#64) .full c1 ∗
       ptsTo (p + 0x18#64) .full c2 ∗
       ptsTo (p + 0x28#64) .full c3 ∗
       ptsTo (p + 0x38#64) .full c4 ∗
       ptsTo (p + 0x48#64) .full c5 ∗
       ptsTo (p + 0x58#64) .full c6) := by
  have j6 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) (bs2 := c6)
    (by simp [h1, h2, h3, h4, h5, h6])
  have j5 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0 ++ c1 ++ c2 ++ c3 ++ c4) (bs2 := c5)
    (by simp [h1, h2, h3, h4, h5])
  have j4 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0 ++ c1 ++ c2 ++ c3) (bs2 := c4)
    (by simp [h1, h2, h3, h4])
  have j3 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0 ++ c1 ++ c2) (bs2 := c3)
    (by simp [h1, h2, h3])
  have j2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0 ++ c1) (bs2 := c2)
    (by simp [h1, h2])
  have j1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0) (bs2 := c1)
    (by simp [h1])
  simp only [List.length_append, h1, h2, h3, h4, h5,
    show (leBytes64 w0).length = 8 by simp] at j6 j5 j4 j3 j2 j1
  rw [j6, j5, j4, j3, j2, j1]
  dsimp only [ptsToU64]
  simp only [Nat.reduceAdd]
  sep_perm

/-- Result of `memmove(base, base + 104, tailBs.length)` inside `ch0Bs ++ tailBs` (`ch0Bs.length = 104`). -/
theorem writeSlice_erase_104 {ch0Bs tailBs : List (BitVec 8)} (h104 : ch0Bs.length = 104) :
    ∃ rem104 : List (BitVec 8),
      rem104.length = 104 ∧
      Carbon.Pure.writeSlice (ch0Bs ++ tailBs) 0
        (Carbon.Pure.readSlice (ch0Bs ++ tailBs) 104 tailBs.length) =
        tailBs ++ rem104 := by
  have hread : Carbon.Pure.readSlice (ch0Bs ++ tailBs) 104 tailBs.length = tailBs := by
    dsimp only [Carbon.Pure.readSlice]
    rw [← h104, List.drop_left, List.take_length]
  rw [hread]
  dsimp only [Carbon.Pure.writeSlice]
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  refine ⟨(ch0Bs ++ tailBs).drop tailBs.length, ?_, rfl⟩
  simp [h104]

/-- Lifts `VerifiedLibraries.MuslRust.memmove_in_buf_sym_ok` onto persistent `ctx`. -/
theorem memmove_in_buf_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide)
    (hndef_memcpy : pl.undefWeak "memcpy" = false := by decide) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec base bufBs dstOff srcOff) := by
  have hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hboth : ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl := by
    rw [Carbon.pers_dup ctx]
    exact Carbon.sepConj_mono hmemmove hmemcpy
  exact AbiCallOk.mono_ctx hboth
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff
      hsym_memmove hpl.runtime.sym_memcpy hndef_memcpy (hpl.no_veneers memmoveAtom.id 0x68))

end LibsignalBinary.Proofs.Protocol.SessionBuild6a
