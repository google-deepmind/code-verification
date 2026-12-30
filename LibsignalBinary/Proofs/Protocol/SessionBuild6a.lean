/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import

/-!
# `SessionState::with_receiver_chain` Specs & Helpers (`Protocol.SessionBuild6a`, `P059`)

`AbiSpec` definitions (`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateWithReceiverChainSpec`
plus exact arbitrary-length variant) and `memmove` helper for `P059`
`SessionState::with_receiver_chain` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild6a

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  CodeAtomLoaded ptsToUninit emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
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
  PublicKeyAt ChainKeyAt ProtoChainData ProtoSessionData
  ProtoChainSliceOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19with_receiver_chainAtom
)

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

#derive_abi_frames sessionStateWithReceiverChainSpec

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

#derive_abi_frames sessionStateWithReceiverChainExactSpec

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

theorem protoChainSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (dq : Dfrac) :
    ∀ (xs ys : List ProtoChainData),
      ProtoChainSliceOwn block base dq (xs ++ ys) =
        (ProtoChainSliceOwn block base dq xs ∗
         ProtoChainSliceOwn block (base + BitVec.ofNat 64 (104 * xs.length)) dq ys)
  | [], ys => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, ProtoChainSliceOwn, emp_sepConj]
    rw [BitVec.add_zero]
  | x :: xs, ys => by
    simp only [List.cons_append, List.length_cons, ProtoChainSliceOwn]
    rw [protoChainSliceOwn_append block (base + 104#64) dq xs ys, AtomSep.sepConj_assoc]
    congr 2; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]

theorem writeSlice_erase_104 {ch0Bs tailBs : List (BitVec 8)} (h104 : ch0Bs.length = 104) :
    ∃ rem104 : List (BitVec 8),
      rem104.length = 104 ∧
      AtomSep.Pure.writeSlice (ch0Bs ++ tailBs) 0
        (AtomSep.Pure.readSlice (ch0Bs ++ tailBs) 104 tailBs.length) =
        tailBs ++ rem104 := by
  have hread : AtomSep.Pure.readSlice (ch0Bs ++ tailBs) 104 tailBs.length = tailBs := by
    dsimp only [AtomSep.Pure.readSlice]; rw [← h104, List.drop_left, List.take_length]
  rw [hread]; dsimp only [AtomSep.Pure.writeSlice]
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  exact ⟨(ch0Bs ++ tailBs).drop tailBs.length, by simp [h104], rfl⟩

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
    rw [AtomSep.pers_dup ctx]
    exact AtomSep.sepConj_mono hmemmove hmemcpy
  exact AbiCallOk.mono_ctx hboth
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff
      hsym_memmove hpl.runtime.sym_memcpy hndef_memcpy (hpl.no_veneers memmoveAtom.id 0x68))

end LibsignalBinary.Proofs.Protocol.SessionBuild6a
