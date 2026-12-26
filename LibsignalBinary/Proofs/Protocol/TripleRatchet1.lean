/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `TripleRatchet::apply_to_session_state` (`Protocol.TripleRatchet1`, `P119`)

Shared symbol definitions for the `TripleRatchet` / `OutgoingTripleRatchet` subsystem in
[LibsignalBinary](../../../README.md)
and `0-sorry` `AbiCallOk` verification of `P119` (`TripleRatchet::apply_to_session_state`,
`0x268f60`, `rfl`-identical to `Cli.ExtDepsProtocol3.trApplyToSessionStateSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec Dfrac SepProp Entails ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append sepConj_assoc emp_sepConj)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (SenderChain RatchetState TripleRatchet)
open CryptoGames.LibsignalSessionApi (Session)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoSessionData
  SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt
  OptSenderChainAt TripleRatchetOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp
  RelocAt reloc_ptsTo reloc_pure reloc_pair reloc_congr uninit_of_reloc)
open LibsignalBinary.Generated.Protocol (cst16_off3b0Atom cst16_off3b0AtomId
  rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_stateAtom
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_stateAtom
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_stateAtom)

/-! ## 1. Symbols, Pure Update, & Canonical `AbiSpec` (`rfl`-Identical to `Cli.ExtDepsProtocol3`) -/

abbrev otrFromSessionStateAtom :=
  rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_stateAtom

abbrev trFromSessionStateAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_stateAtom

abbrev trApplyToSessionStateAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_stateAtom

@[expose] def otrFromSessionStateSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_state"

@[expose] def trFromSessionStateSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state"

@[expose] def trApplyToSessionStateSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state"

/-- Pure update of `ProtoSessionData` by `TripleRatchet::apply_to_session_state`
(`rfl`-identical to `Cli.ExtDepsProtocol3.applyTrProto`). -/
@[expose] def applyTrProto (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) :
    ProtoSessionData :=
  { sd with
    rootKey := CryptoGames.HMAC.keyToBytes32 tr.ratchet.rootKey
    receiverChains := tr.ratchet.receiverChains.map .ofReceiverChain
    pqRatchetState := tr.pqrState
    senderChain := tr.ratchet.senderChain.map .ofSenderChain
    previousCounter := tr.ratchet.previousCounter }

/-- Soundness of `applyTrProto` against `LibsignalSession.TripleRatchet.applyToSessionState`. -/
theorem applyTrProto_ofSession (tr : TripleRatchet (List (BitVec 8)))
    (s : Session (List (BitVec 8))) :
    applyTrProto tr (.ofSession s) =
      .ofSession { s with state := tr.applyToSessionState s.state } :=
  rfl

/-- Worst-case physical heap budget for `TripleRatchet::apply_to_session_state`. -/
@[expose] def trApplyPhysNeed : Nat :=
  4 * mallocPhysCost 32 + 2 * mallocPhysCost 33

/-- Worst-case slot heap budget for `TripleRatchet::apply_to_session_state`. -/
@[expose] def trApplySlotsNeed : Nat :=
  4 * mallocSlotsCost 32 + 2 * mallocSlotsCost 33

/-- Stack budget for `TripleRatchet::apply_to_session_state`. -/
@[expose] def trApplyStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  224 + max (32 + m.mallocStackNeed) (96 + m.freeStackNeed)

/-- `TripleRatchet::apply_to_session_state(trPtr @ x0 : 264 B, statePtr @ x1 : 344 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.trApplyToSessionStateSpec`). -/
@[expose] def trApplyToSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = trPtr ∧ rb.x1 = statePtr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    TripleRatchetOwn block trPtr .full tr ∗
    SessionStructureOwn block statePtr .full sd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗
      SessionStructureOwn block statePtr .full (applyTrProto tr sd) ∗
      heap pa sa

#derive_abi_frames trApplyToSessionStateSpec

/-! ## 2. Byte-Copy & Uninit Reclamation Helpers for `TripleRatchet` -/

theorem orr_4_of_align16 {x : BitVec 64} (h : x.toNat % 16 = 0) :
    (x ||| 4#64) = x + 4#64 := by
  have hlow : x &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simpa [h] using Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  have hand : x &&& 4#64 = 0#64 := by
    calc x &&& 4#64 = x &&& (15#64 &&& 4#64) := rfl
      _ = (x &&& 15#64) &&& 4#64 := (BitVec.and_assoc x 15#64 4#64).symm
      _ = 0#64 := by rw [hlow]; rfl
  exact (BitVec.add_eq_or_of_and_eq_zero x 4#64 hand).symm

theorem cst16_off3b0_extract (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3b0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
  AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem cst16_off3b0_le128 :
    leBytes128 (word128OfBytesLE cst16_off3b0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by
  decide

theorem tr_forget_iks {trPtr : BitVec 64} (tr : TripleRatchet (List (BitVec 8)))
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) :
    (IdentityKeyAt (trPtr + 0xc8#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (trPtr + 0xe8#64) .full tr.remoteIdentityKey) ⊢
    |==> ptsToUninit (trPtr + 0xc8#64) 64 := by
  have hb64 : (trPtr + 0xc8#64).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0xc8#64 : BitVec 64).toNat = 200 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have r_a : RelocAt (fun q => ptsTo q .full tr.localIdentityKey.publicKey.bytes.toList) .full 32 := by
    have h := reloc_ptsTo .full tr.localIdentityKey.publicKey.bytes.toList
    rwa [tr.localIdentityKey.publicKey.bytes.toList_length] at h
  have r_b : RelocAt (fun q => ptsTo q .full tr.remoteIdentityKey.publicKey.bytes.toList) .full 32 := by
    have h := reloc_ptsTo .full tr.remoteIdentityKey.publicKey.bytes.toList
    rwa [tr.remoteIdentityKey.publicKey.bytes.toList_length] at h
  have hrel : RelocAt (fun q => IdentityKeyAt q .full tr.localIdentityKey ∗
      IdentityKeyAt (q + 32#64) .full tr.remoteIdentityKey) .full 64 := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    refine reloc_congr (fun q => ?_) (reloc_pair (reloc_pure r_a) (reloc_pure r_b))
    simp only [sepConj_assoc]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using uninit_of_reloc hrel (trPtr + 0xc8#64) hb64

theorem tr_forget_rs_tail {trPtr : BitVec 64} (rs : RatchetState) (pad : List (BitVec 8))
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full rs.previousCounter ∗
      ptsTo (trPtr + 0xac#64) .full pad) ⊢
    |==> ptsToUninit (trPtr + 0xa0#64) 16 := by
  have hb16 : (trPtr + 0xa0#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0xa0#64 : BitVec 64).toNat = 160 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have r_pad : RelocAt (fun q => ptsTo q .full pad) .full 4 := by
    have h := reloc_ptsTo .full pad; rwa [hpad4] at h
  have hrel : RelocAt (fun q => ptsToU64 q .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (q + 8#64) .full rs.previousCounter ∗ ptsTo (q + 12#64) .full pad) .full 16 := by
    have hl64 : (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps)).length = 8 := by simp
    have hl32 : (leBytes32 rs.previousCounter).length = 4 := by simp
    refine reloc_congr (fun q => ?_) (reloc_pair (reloc_pair
      (reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps)))
      (reloc_ptsTo .full (leBytes32 rs.previousCounter))) r_pad)
    simp only [hl64, hl32, Nat.reduceAdd, sepConj_assoc]; rfl
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using uninit_of_reloc hrel (trPtr + 0xa0#64) hb16

@[expose] def someScBytes (sc : SenderChain) : List (BitVec 8) :=
  leBytes32 1#32 ++
    (sc.ratchetKey.publicKey.bytes.toList ++
      (sc.ratchetKey.privateKey.bytes.toList ++
        (keyToBytes32 sc.chainKey.key ++ leBytes32 sc.chainKey.index)))

theorem someScBytes_len (sc : SenderChain) : (someScBytes sc).length = 104 := by
  simp [someScBytes, sc.ratchetKey.publicKey.bytes.toList_length,
    sc.ratchetKey.privateKey.bytes.toList_length, keyToBytes32]

theorem optSenderChain_some_eq {p : BitVec 64} (sc : SenderChain)
    (hp : p.toNat + 104 ≤ 2 ^ 64) :
    OptSenderChainAt p .full (some sc) = ptsTo p .full (someScBytes sc) := by
  dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32, someScBytes]
  have hp64 : (p + 4#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hp32a : (p + 4#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp32b : ((p + 4#64) + 32#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp36 : (p + 0x44#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
  rw [pure_eq_emp hp, pure_eq_emp hp64, pure_eq_emp hp32a, pure_eq_emp hp32b, pure_eq_emp hp36]
  simp only [emp_sepConj]
  have l4a : (leBytes32 1#32).length = 4 := by simp
  have l32p : sc.ratchetKey.publicKey.bytes.toList.length = 32 := sc.ratchetKey.publicKey.bytes.toList_length
  have l32s : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  have l32c : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have l4i : (leBytes32 sc.chainKey.index).length = 4 := by simp
  rw [ptsTo_append (by simp [l4a, l32p, l32s, l32c, l4i]), l4a,
      ptsTo_append (by simp [l32p, l32s, l32c, l4i]), l32p,
      ptsTo_append (by simp [l32s, l32c, l4i]), l32s,
      ptsTo_append (by simp [l32c, l4i]), l32c]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

end LibsignalBinary.Proofs.Protocol.TripleRatchet1
