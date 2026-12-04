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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `SignalMessage::new` Header Helpers & Post-Encoding Tail (`+0x3dc..+0x628`, `Protocol.CodecsWireMsg5d`)

Provides stack header/budget helpers and proves the `0-sorry` symbolic execution
`sm_new_tail_from_3dc_ok` of `+0x3dc..+0x628` of `P032` (`SignalMessage::new`), invoking
`SignalMessage::compute_mac`, appending the 8-byte MAC, cloning `ciphertext`/`pq_ratchet`, moving
`addresses`, and composing with `CodecsWireMsg5c.sm_new_epilogue_from_578_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU32 ptsToU64
  ptsToUninit ptsTo_append ptsToUninit_add sepConj_assoc sepConj_mono sepConj_mono_right
  sepExists sepExists_intro sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey SignalMessage
  serializeContent computeMac)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCryptoCtx ProtocolCodecsCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word
  PublicKeyAt IdentityKeyAt SignalMessageResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reaches_bupd_frame ptsTo_demote_eq
  reachesAt_done FindRegsOwn bind_reaches_frame' Simd8Eq simd_ch)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (WireVecSlot OptWireVecSlotAt OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (SerializeAddressesPost)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacPhysAfter computeMacSlotsAfter
  computeMacSpec_frameX16 computeMacSpec_frameX30 compute_mac_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewAtom
  mallocPhysCost_le_stepPhys bytesMergeStepPhys_mono mallocSlotsCost_le_32
  signalMessageNewPhysNeed signalMessageNewSlotsNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b (SmNewAddrSlotOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (AddrOutPayload reaches_contradict_false
  u64_pair_eq u32_pair_eq demote_u64_3 demote_u64_tail sm_new_epilogue_from_578_ok)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  computeMacSpec_frameX16 computeMacSpec_frameX30

private class HasRegsOwn (S : SepProp) (r : outParam MachineRegs) : Prop where
private instance (r : MachineRegs) : HasRegsOwn (regsOwn r) r := ⟨⟩
private instance (priority := 100) {A B : SepProp} {r : MachineRegs} [HasRegsOwn A r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩
private instance (priority := 50) {A B : SepProp} {r : MachineRegs} [HasRegsOwn B r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩

private theorem with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Q : SepProp} {r : MachineRegs} [HasRegsOwn Q r] {post : BitVec 64 → SepProp}
    (hk : let _ := r; Reaches onExit pc Q post) :
    Reaches onExit pc Q post := hk

theorem reachesAt_reg2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {r : MachineRegs} [FindRegsOwn P r] {α : Type}
    {Φ : MachineRegs → α → Prop} {Rest : MachineRegs → α → SepProp}
    (x : α) (hφ : Φ r x) (hrest : P ⊢ Rest r x) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ (r' : MachineRegs) (x' : α), ⌜Φ r' x'⌝ ∗ Rest r' x') :=
  reachesAt_done (Entails.trans (Entails.trans (pure_sepConj_intro_left hφ hrest)
    (sepExists_intro (fun x' => ⌜Φ r x'⌝ ∗ Rest r x') x))
    (sepExists_intro (fun r' => ∃ₛ x', ⌜Φ r' x'⌝ ∗ Rest r' x') r))

/-! ## 1. Stack Header, Address Slot, & Heap Budget Helpers -/

@[expose] def AddrRaw24 (b16 b8 : List (BitVec 8)) (addrBufPtr : BitVec 64) :
    Option (List (BitVec 8)) → Prop
  | none => ∃ tail16 : List (BitVec 8),
      tail16.length = 16 ∧ b16 ++ b8 = leBytes64 vecNoneNicheWord ++ tail16
  | some _ => b16 ++ b8 = leBytes64 36#64 ++ leBytes64 addrBufPtr ++ leBytes64 36#64

theorem smNewAddrSlotOwn_to_16_8 (src addrBufPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) :
    SmNewAddrSlotOwn src addrBufPtr serializedAddrs ⊢
      ∃ₛ b16 b8 : List (BitVec 8),
        ⌜b16.length = 16 ∧ b8.length = 8 ∧ AddrRaw24 b16 b8 addrBufPtr serializedAddrs⌝ ∗
        ptsTo src .full b16 ∗ ptsTo (src + 16#64) .full b8 ∗
        match serializedAddrs with
        | none => emp
        | some bs =>
          ⌜bs.length = 36 ∧ addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
          ptsTo addrBufPtr .full bs := by
  cases serializedAddrs with
  | none =>
    dsimp only [SmNewAddrSlotOwn, AddrRaw24, ptsToU64]
    refine Carbon.sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hs, htl⟩ => ?_
    let full := leBytes64 vecNoneNicheWord ++ tail
    have hfl : full.length = 24 := by simp [full, Carbon.Pure.leBytes64_length, htl]
    have hm : (ptsTo src .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (src + 8#64) .full tail) =
        (ptsTo src .full (full.take 16) ∗ ptsTo (src + 16#64) .full (full.drop 16)) := by
      have h1 : (ptsTo src .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (src + 8#64) .full tail) =
          ptsTo src .full full := by
        dsimp only [full]
        conv_rhs => rw [ptsTo_append (by simp [htl]; try omega)]
        simp [Carbon.Pure.leBytes64_length]
      rw [h1]; conv_lhs => rw [← List.take_append_drop 16 full]
      rw [ptsTo_append (by simp [hfl]; try omega), show (full.take 16).length = 16 by simp [hfl]]
    rw [hm]
    refine Entails.trans ?_ (sepExists_intro _ (full.take 16))
    refine Entails.trans ?_ (sepExists_intro _ (full.drop 16))
    refine pure_sepConj_intro_left ⟨by simp [hfl], by simp [hfl], tail, htl, List.take_append_drop 16 full⟩ ?_
    sep_cancel
  | some bs =>
    dsimp only [SmNewAddrSlotOwn, AddrRaw24, ptsToU64]
    refine pure_sepConj_elim_left fun ⟨hs, hlen, hne, hbnd⟩ => ?_
    let b16 := leBytes64 36#64 ++ leBytes64 addrBufPtr
    let b8 := leBytes64 36#64
    have hm : (ptsTo src .full (leBytes64 36#64) ∗ ptsTo (src + 8#64) .full (leBytes64 addrBufPtr)) =
        ptsTo src .full b16 := by
      dsimp only [b16]
      conv_rhs => rw [ptsTo_append (by simp; try omega)]
      simp [Carbon.Pure.leBytes64_length]
    refine Entails.trans ?_ (sepExists_intro _ b16)
    refine Entails.trans ?_ (sepExists_intro _ b8)
    refine pure_sepConj_intro_left ⟨by simp [b16],
      Carbon.Pure.leBytes64_length _, by simp [b16, b8, List.append_assoc]⟩ ?_
    refine Entails.trans (Entails.of_eq (by rw [← sepConj_assoc, hm])) ?_
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ptsTo src .full b16 ∗ ptsTo (src + 16#64) .full b8 ∗ ptsTo addrBufPtr .full bs)) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (pure_sepConj_intro_left ⟨hlen, hne, hbnd⟩ Entails.rfl))

theorem addrRaw24_to_optWire (dst addrBufPtr : BitVec 64)
    (b16 b8 : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (hdst : dst.toNat + 24 ≤ 2 ^ 64) (hb16 : b16.length = 16) (hb8 : b8.length = 8)
    (hraw : AddrRaw24 b16 b8 addrBufPtr serializedAddrs) :
    (ptsTo dst .full b16 ∗ ptsTo (dst + 16#64) .full b8) ⊢
      OptWireVecSlotAt dst .full (serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩) := by
  have hm : (ptsTo dst .full b16 ∗ ptsTo (dst + 16#64) .full b8) =
      ptsTo dst .full (b16 ++ b8) := by
    conv_rhs => rw [ptsTo_append (by omega), hb16]
  rw [hm]
  cases serializedAddrs with
  | none =>
    rcases hraw with ⟨tail16, htl, heq⟩
    rw [heq, ptsTo_append (by simp [htl]; try omega)]
    try rw [Carbon.Pure.leBytes64_length]
    dsimp only [Option.map, OptWireVecSlotAt, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    exact pure_sepConj_intro_left ⟨hdst, htl⟩ Entails.rfl
  | some _ =>
    change b16 ++ b8 = _ at hraw
    have hlt63 : 36 < 2 ^ 63 :=
      Nat.lt_trans (by decide : 36 < 2 ^ 6) (Nat.pow_lt_pow_right (by decide) (by decide))
    rw [hraw, List.append_assoc,
        ptsTo_append (by simp; try omega)]
    try rw [Carbon.Pure.leBytes64_length]
    rw [ptsTo_append (by simp; try omega)]
    try rw [Carbon.Pure.leBytes64_length]
    rw [show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega]
    dsimp only [Option.map, OptWireVecSlotAt, ptsToU64]
    refine pure_sepConj_intro_left ⟨hdst, hlt63, hlt63⟩ ?_; sep_perm

theorem serializeAddressesPost_to_slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (opt : Option (List (BitVec 8))) (pa sa : Nat) :
    SerializeAddressesPost m sretPtr opt pa sa ⊢
      ∃ₛ addrBufPtr : BitVec 64,
        SmNewAddrSlotOwn sretPtr addrBufPtr opt ∗
        (if opt.isSome then m.Block addrBufPtr 36 else emp) ∗
        m.Heap (if opt.isSome then pa - mallocPhysCost 36 else pa)
               (if opt.isSome then sa - mallocSlotsCost 36 else sa) := by
  cases opt with
  | none =>
    dsimp only [SerializeAddressesPost, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Carbon.sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hs, htl⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ 1#64)
    have hslot : (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsTo (sretPtr + 8#64) .full tail) ⊢
        SmNewAddrSlotOwn sretPtr 1#64 none := by
      dsimp only [SmNewAddrSlotOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hs, htl⟩ Entails.rfl
    sep_rw [hslot]; sep_cancel
  | some bs =>
    dsimp only [SerializeAddressesPost, Option.isSome]; simp only [↓reduceIte]
    refine Carbon.sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hs, h36, hne, hbnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    have hslot : (ptsToU64 sretPtr .full 36#64 ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full 36#64 ∗ ptsTo bufPtr .full bs) ⊢
        SmNewAddrSlotOwn sretPtr bufPtr (some bs) :=
      pure_sepConj_intro_left ⟨hs, h36, hne, hbnd⟩ Entails.rfl
    sep_rw [hslot]; sep_cancel

theorem demote_optWireVecSlot (ptr : BitVec 64) (opt : Option WireVecSlot) :
    OptWireVecSlotAt ptr .full opt ⊢ Carbon.bupd (ptsToUninit ptr 24) := by
  cases opt with
  | none =>
    dsimp only [OptWireVecSlotAt]
    refine Carbon.sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, htl⟩ => ?_
    exact demote_u64_tail ptr vecNoneNicheWord tail 24 (by rw [htl])
  | some s =>
    dsimp only [OptWireVecSlotAt]; refine pure_sepConj_elim_left fun _ => ?_
    exact demote_u64_3 ptr (BitVec.ofNat 64 s.cap) s.bufPtr (BitVec.ofNat 64 s.len)

theorem demote_optU32Word (ptr : BitVec 64) (v : BitVec 32) :
    OptU32WordAt ptr .full (some v) ⊢ Carbon.bupd (ptsToUninit ptr 8) := by
  dsimp only [OptU32WordAt]; refine pure_sepConj_elim_left fun hp => ?_
  rw [u32_pair_eq ptr 1#32 v hp]
  exact ptsTo_demote_eq ptr (leBytes32 1#32 ++ leBytes32 v) (by simp [Carbon.Pure.leBytes32_length])

private theorem demote_smNewAddrSlotOwn_none (ptr addrBufPtr : BitVec 64) :
    SmNewAddrSlotOwn ptr addrBufPtr none ⊢ Carbon.bupd (ptsToUninit ptr 24) := by
  dsimp only [SmNewAddrSlotOwn]; exact Carbon.sepExists_elim fun tail =>
    pure_sepConj_elim_left fun ⟨_, htl⟩ => demote_u64_tail ptr vecNoneNicheWord tail 24 (by rw [htl])
private theorem open_smNewAddrSlotOwn_some (ptr addrBufPtr : BitVec 64) (bs : List (BitVec 8)) :
    SmNewAddrSlotOwn ptr addrBufPtr (some bs) ⊢
      ⌜bs.length = 36 ∧ addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsToU64 ptr .full 36#64 ∗
      ptsTo (ptr + 8#64) .full (leBytes64 addrBufPtr ++ leBytes64 36#64) ∗ ptsTo addrBufPtr .full bs := by
  dsimp only [SmNewAddrSlotOwn]; refine pure_sepConj_elim_left fun ⟨hp, h36, hne, hbnd⟩ => ?_
  rw [show ptr + 16#64 = (ptr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [Entails.of_eq (u64_pair_eq (ptr + 8#64) addrBufPtr 36#64 (by bv_omega))]
  exact pure_sepConj_intro_left ⟨h36, hne, hbnd⟩ (by sep_perm)
private theorem demote_smNewAddrSlot_after_4a0 (ptr addrBufPtr : BitVec 64)
    (hp : (ptr + 8#64).toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 36#64 ∗ ptsTo (ptr + 8#64) .full (leBytes64 addrBufPtr ++ leBytes64 36#64)) ⊢
      Carbon.bupd (ptsToUninit ptr 24) := by
  rw [← u64_pair_eq (ptr + 8#64) addrBufPtr 36#64 hp,
      show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]
  exact demote_u64_3 ptr 36#64 addrBufPtr 36#64

@[expose] def smNewPaB (pa : Nat) (a : Bool) : Nat :=
  (if a then pa - mallocPhysCost 36 else pa) - mallocPhysCost 33
@[expose] def smNewSaB (sa : Nat) (a : Bool) : Nat :=
  (if a then sa - mallocSlotsCost 36 else sa) - mallocSlotsCost 33
@[expose] def smNewPaC (c pa : Nat) (a : Bool) : Nat :=
  if c = 0 then smNewPaB pa a else smNewPaB pa a - mallocPhysCost c
@[expose] def smNewSaC (c sa : Nat) (a : Bool) : Nat :=
  if c = 0 then smNewSaB sa a else smNewSaB sa a - mallocSlotsCost c
@[expose] def smNewPaD (c p pa : Nat) (a : Bool) : Nat :=
  if p = 0 then smNewPaC c pa a else smNewPaC c pa a - mallocPhysCost p
@[expose] def smNewSaD (c p sa : Nat) (a : Bool) : Nat :=
  if p = 0 then smNewSaC c sa a else smNewSaC c sa a - mallocSlotsCost p

@[expose] def smNewSlotsNeed : Nat := 288

theorem sm_new_budgets_ok (ctLen pqLen cap physAvail slotsAvail : Nat) (addrSome : Bool)
    (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail) :
    let paA := if addrSome then physAvail - mallocPhysCost 36 else physAvail
    let saA := if addrSome then slotsAvail - mallocSlotsCost 36 else slotsAvail
    let paEnc := smNewPaD ctLen pqLen physAvail addrSome - mallocPhysCost cap
    let saEnc := smNewSaD ctLen pqLen slotsAvail addrSome - mallocSlotsCost cap
    mallocPhysCost 36 ≤ physAvail ∧ mallocSlotsCost 36 ≤ slotsAvail ∧
    mallocPhysCost 33 ≤ paA ∧ mallocSlotsCost 33 ≤ saA ∧
    mallocPhysCost ctLen ≤ smNewPaB physAvail addrSome ∧ mallocSlotsCost ctLen ≤ smNewSaB slotsAvail addrSome ∧
    mallocPhysCost pqLen ≤ smNewPaC ctLen physAvail addrSome ∧ mallocSlotsCost pqLen ≤ smNewSaC ctLen slotsAvail addrSome ∧
    mallocPhysCost cap ≤ smNewPaD ctLen pqLen physAvail addrSome ∧ mallocSlotsCost cap ≤ smNewSaD ctLen pqLen slotsAvail addrSome ∧
    2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤ paEnc ∧
    2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤ saEnc ∧
    physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
      computeMacPhysAfter paEnc - mallocPhysCost ctLen - mallocPhysCost pqLen ∧
    slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter saEnc - mallocSlotsCost ctLen - mallocSlotsCost pqLen := by
  dsimp only [smNewPaD, smNewSaD, smNewPaC, smNewSaC, smNewPaB, smNewSaB]
  have hp36 : mallocPhysCost 36 ≤ 1081344 := by decide
  have hp33 : mallocPhysCost 33 ≤ 1081344 := by decide
  have hs36 : mallocSlotsCost 36 ≤ 32 := mallocSlotsCost_le_32 36
  have hs33 : mallocSlotsCost 33 ≤ 32 := mallocSlotsCost_le_32 33
  have hpc := mallocPhysCost_le_stepPhys ctLen; have hpp := mallocPhysCost_le_stepPhys pqLen
  have hpcap : mallocPhysCost cap ≤ bytesMergeStepPhys (ctLen + pqLen + 256) :=
    Nat.le_trans (mallocPhysCost_le_stepPhys cap) (bytesMergeStepPhys_mono hcap_le)
  have hsc := mallocSlotsCost_le_32 ctLen; have hsp := mallocSlotsCost_le_32 pqLen
  have hscap := mallocSlotsCost_le_32 cap
  unfold signalMessageNewPhysNeed at hphys ⊢; unfold smNewSlotsNeed at hslots ⊢
  unfold computeMacPhysAfter computeMacSlotsAfter
  generalize (1081344 : Nat) = K at hphys hp36 hp33 ⊢
  generalize mallocPhysCost 36 = m36 at hp36 ⊢; generalize mallocPhysCost 33 = m33 at hp33 ⊢
  generalize mallocSlotsCost 36 = s36 at hs36 ⊢; generalize mallocSlotsCost 33 = s33 at hs33 ⊢
  generalize mallocPhysCost ctLen = mc at hpc ⊢; generalize mallocPhysCost pqLen = mp at hpp ⊢
  generalize mallocPhysCost cap = mcap at hpcap ⊢
  generalize bytesMergeStepPhys ctLen = bc at hphys hpc ⊢; generalize bytesMergeStepPhys pqLen = bp at hphys hpp ⊢
  generalize bytesMergeStepPhys (ctLen + pqLen + 256) = bcap at hphys hpcap ⊢
  generalize mallocSlotsCost ctLen = sc at hsc ⊢; generalize mallocSlotsCost pqLen = sp at hsp ⊢
  generalize mallocSlotsCost cap = scap at hscap ⊢
  cases addrSome <;> by_cases hc0 : ctLen = 0 <;> by_cases hp0 : pqLen = 0 <;>
    simp only [hc0, hp0, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## 2. `+0x3dc..+0x628` Post-Encoding Tail Bridge (`sm_new_tail_from_3dc_ok`) -/

private theorem computeMac_len8 (F : ShaCompress) (localIk remoteIk : IdentityKey)
    (macKey : BitVec 256) (content : List (BitVec 8)) :
    (computeMac F localIk remoteIk macKey content).length = 8 := by
  simp only [computeMac, CryptoGames.HMAC.hmacSha256Trunc8, List.length_take,
    CryptoHmacInit.hmacWith_length]; decide

private theorem signalMessage_new_serialized_eq (F : ShaCompress) (ver : BitVec 8)
    (macKey : BitVec 256) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) :
    (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
      counter prevCounter ct localIk remoteIk pqMsg).serialized =
    serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs ++
      computeMac F localIk remoteIk macKey
        (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs) := rfl

attribute [local irreducible]
  SignalMessage.new computeMac serializeContent protoSignalCodec signalMessageNewPhysNeed

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Executes `+0x3dc..+0x628` of `P032` `SignalMessage::new` (`0-sorry`). -/
theorem sm_new_tail_from_3dc_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ver : BitVec 8) (macKey : BitVec 256) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (srkPtr ctPtr localIkPtr remoteIkPtr macKeyPtr pqMsgPtr
      outPtr rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (paEnc saEnc physAvail slotsAvail : Nat) (addrOwn stackArgsOwn : SepProp)
    (rb r6 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp : rb.sp.toNat % 16 = 0) (h416 : 416 ≤ rb.sp.toNat)
    (hsret120 : rb.x8.toNat + 120 ≤ 2 ^ 64) (hmacNw : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64) (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hmaxReq : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hcLenBound : (serializeContent protoSignalCodec ver srk counter prevCounter
      ct pqMsg serializedAddrs).length + 8 ≤ ct.length + pqMsg.length + 256)
    (hrkNe : rkPtr ≠ 0#64) (hctTmpNe : ctTmpPtr ≠ 0#64) (hpqTmpNe : pqMsg.length ≠ 0 → pqTmpPtr ≠ 0#64)
    (hpa_need : 2 * mallocPhysCost 33 + mallocPhysCost ct.length + mallocPhysCost pqMsg.length ≤ paEnc)
    (hsa_need : 2 * mallocSlotsCost 33 + mallocSlotsCost ct.length + mallocSlotsCost pqMsg.length ≤ saEnc)
    (hpa_post : physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤
      computeMacPhysAfter paEnc - mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
    (hsa_post : slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter saEnc - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length)
    (hr_sp : r6.sp = rb.sp - 416#64) (hr_fp : r6.x29 = (rb.sp - 416#64) + 320#64)
    (hr_19 : r6.x19 = BitVec.ofNat 64 ct.length) (hr_20 : r6.x20 = 32#64) (hr_21 : r6.x21 = 33#64)
    (hr_22 : r6.x22 = if serializedAddrs.isSome then 36#64 else vecNoneNicheWord)
    (hr_24 : r6.x24 = rb.x8)
    (hr_25 : r6.x25 = BitVec.ofNat 64 (serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg serializedAddrs).length)
    (hr_27 : r6.x27 = BitVec.ofNat 64 pqMsg.length) (hsimd6 : Simd8Eq r6 rb) :
    let sp := rb.sp - 416#64
    let stackRem := smNewStackNeed m - 416
    let content := serializeContent protoSignalCodec ver srk counter prevCounter
      ct pqMsg serializedAddrs
    let cap := content.length + 8
    let sm := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
      counter prevCounter ct localIk remoteIk pqMsg
    Reaches onExit (pl.atomAddr signalMessageNewAtom.id + 0x3dc#64)
      (ctx ∗ regsOwn r6 ∗ StackBelow sp stackRem ∗
        ptsToUninit rb.x8 120 ∗ stackArgsOwn ∗ ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
        PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
        IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
        ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn ∗
        VecU8CapOwn (sp + 240#64) outPtr cap content ∗ m.Block outPtr cap ∗
        ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
        (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
        (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
        SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs ∗
        (if serializedAddrs.isSome then m.Block addrBufPtr 36 else emp) ∗
        ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full rkPtr ∗ ptsToU64 (sp + 16#64) .full ctPtr ∗
        ptsToU64 (sp + 24#64) .full pqTmpPtr ∗
        ptsToU32 (sp + 32#64) .full counter ∗ ptsToU32 (sp + 36#64) .full prevCounter ∗
        ptsToU64 (sp + 40#64) .full srkPtr ∗
        ptsTo (sp + 48#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
        ptsToU64 (sp + 64#64) .full macKeyPtr ∗ ptsToU64 (sp + 72#64) .full ctTmpPtr ∗
        ptsToUninit (sp + 80#64) 4 ∗ ptsToU32 (sp + 84#64) .full (ver.zeroExtend 32) ∗
        ptsToU64 (sp + 88#64) .full pqMsgPtr ∗
        ptsToU64 (sp + 96#64) .full (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
        ptsToUninit (sp + 104#64) 96 ∗ ptsToUninit (sp + 224#64) 16 ∗
        ptsToUninit (sp + 264#64) 48 ∗ ptsToUninit (sp + 312#64) 8 ∗
        ptsTo (sp + 320#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp + 336#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (sp + 352#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp + 368#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp + 384#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp + 400#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        m.Heap paEnc saEnc)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (smNewStackNeed m) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
            slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
          SignalMessageResultOwn m.Block rb.x8 .full (.ok (sm, serializedAddrs)) ∗
          stackArgsOwn ∗ ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn ∗ m.Heap pa' sa')) := by
  dsimp only []
  have hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v3f8 := hpl.no_veneers signalMessageNewAtom.id 0x3f8
  have v444 := hpl.no_veneers signalMessageNewAtom.id 0x444; have v450 := hpl.no_veneers signalMessageNewAtom.id 0x450
  have v464 := hpl.no_veneers signalMessageNewAtom.id 0x464; have v46c := hpl.no_veneers signalMessageNewAtom.id 0x46c
  have v478 := hpl.no_veneers signalMessageNewAtom.id 0x478; have v48c := hpl.no_veneers signalMessageNewAtom.id 0x48c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hsp_lt := rb.sp.isLt; have hmax58 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hsp208 : (((rb.sp - 416#64) + 200#64) + 8#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hsp16 : (rb.sp - 416#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h416)]
    change (rb.sp.toNat - 416) % 16 = 0; omega
  have hcm_stack : 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤
      smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have halloc_stack : m.mallocStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  set content := serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs
  set cap := content.length + 8; have hcap_def : cap = content.length + 8 := rfl
  let macBs := computeMac F localIk remoteIk macKey content
  let sm := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
    counter prevCounter ct localIk remoteIk pqMsg
  have hmacLen : macBs.length = 8 := computeMac_len8 F localIk remoteIk macKey content
  have hsmSerEq : sm.serialized = content ++ macBs :=
    signalMessage_new_serialized_eq F ver macKey serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
  have hsmSerLen : sm.serialized.length = cap := by rw [hsmSerEq, List.length_append, hmacLen, hcap_def]
  have hr6 : r6 = { r6 with
      sp := rb.sp - 416#64, x29 := (rb.sp - 416#64) + 320#64,
      x19 := BitVec.ofNat 64 ct.length, x20 := 32#64, x21 := 33#64,
      x22 := if serializedAddrs.isSome then 36#64 else vecNoneNicheWord,
      x24 := rb.x8, x25 := BitVec.ofNat 64 content.length, x27 := BitVec.ofNat 64 pqMsg.length } := by
    cases r6; subst hr_sp hr_fp hr_19 hr_20 hr_21 hr_22 hr_24 hr_25 hr_27; rfl
  conv in (regsOwn r6) => rw [hr6]
  sep_rw [show VecU8CapOwn ((rb.sp - 416#64) + 240#64) outPtr cap content ⊢ _ by
    unfold VecU8CapOwn; exact Entails.rfl]
  sym_open_inv as ⟨_, _, _, hcap63, houtNe, houtBnd⟩; rw [show cap - content.length = 8 by omega]
  dsimp only [ptsToU64]; sym_block to 0x3f8
  rw [show ((rb.sp - 416#64) + 320#64) - 56#64 = (rb.sp - 416#64) + 264#64 by bv_omega]
  have hpure_cm : ((rb.sp - 416#64) + 264#64).toNat + 48 ≤ 2 ^ 64 ∧
      outPtr.toNat + content.length ≤ 2 ^ 64 ∧ content.length < 2 ^ 58 ∧
      2 * mallocPhysCost 33 ≤ paEnc ∧ 2 * mallocSlotsCost 33 ≤ saEnc :=
    ⟨by bv_omega, by omega, by omega, by omega, by omega⟩
  sym_call (compute_mac_atom_ok F m ((rb.sp - 416#64) + 264#64) localIkPtr remoteIkPtr
    macKeyPtr outPtr dqLik dqRik dqMac .full localIk remoteIk macKey content paEnc saEnc
    hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset)
  have hsimd := simd_ch hcs hsimd6
  have hsret16 : (ptsToU64 ((rb.sp - 416#64) + 264#64) .full resultOkNeg2Word ∗
        ptsTo (((rb.sp - 416#64) + 264#64) + 8#64) .full macBs) =
      ptsTo ((rb.sp - 416#64) + 264#64) .full (leBytes64 resultOkNeg2Word ++ macBs) := by
    unfold ptsToU64
    conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length, hmacLen]; try bv_omega)]
    try rw [Carbon.Pure.leBytes64_length]
  sep_rw [Entails.of_eq hsret16]; sym_block to 0x404; sym_branch
  have hsubCap : BitVec.ofNat 64 cap - BitVec.ofNat 64 content.length = 8#64 := by
    apply BitVec.eq_of_toNat_eq
    have hc1 : (BitVec.ofNat 64 content.length).toNat = content.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc2 : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc1, hc2]; omega), hc2, hc1]
    change cap - content.length = 8; omega
  sym_block to 0x414; rw [hsubCap]; sym_branch
  have hadd8 : BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 cap := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
  sym_block to 0x424
  have hmacWord : leBytes64 (word64OfBytesLE macBs 0) = macBs := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [hadd8, hmacWord]
  sym_branch hls; swap
  · exfalso; revert hls; simp; try bv_omega
  have hserMerge : (ptsTo outPtr .full content ∗ ptsTo (outPtr + BitVec.ofNat 64 content.length) .full macBs) =
      ptsTo outPtr .full sm.serialized := by rw [hsmSerEq, ptsTo_append (by rw [hmacLen]; omega)]
  sep_rw [Entails.of_eq hserMerge]
  have hdem240 := demote_u64_3 ((rb.sp - 416#64) + 240#64) (BitVec.ofNat 64 cap) outPtr
    (BitVec.ofNat 64 content.length)
  dsimp only [ptsToU64] at hdem240
  refine reaches_bupd_frame hdem240 (by sep_perm) ?_
  rw [← hsmSerLen]
  refine reaches_bupd_frame (ptsTo_demote_eq (n := 16) ((rb.sp - 416#64) + 264#64)
    (leBytes64 resultOkNeg2Word ++ macBs) (by simp [hmacLen]))
    (by sep_perm) ?_
  sep_rw [Entails.of_eq (show
    (ptsToUninit ((rb.sp - 416#64) + 224#64) 16 ∗ ptsToUninit ((rb.sp - 416#64) + 240#64) 24 ∗
      ptsToUninit ((rb.sp - 416#64) + 264#64) 16 ∗ ptsToUninit (((rb.sp - 416#64) + 264#64) + 16#64) 32 ∗
      ptsToUninit ((rb.sp - 416#64) + 312#64) 8) = ptsToUninit ((rb.sp - 416#64) + 224#64) 96 by
    rw [ptsToUninit_add (addr := (rb.sp - 416#64) + 224#64) (m := 16) (n := 80) (by decide),
        ptsToUninit_add (addr := (rb.sp - 416#64) + 224#64 + 16#64) (m := 24) (n := 56) (by decide),
        ptsToUninit_add (addr := (rb.sp - 416#64) + 224#64 + 16#64 + 24#64) (m := 16) (n := 40) (by decide),
        ptsToUninit_add (addr := (rb.sp - 416#64) + 224#64 + 16#64 + 24#64 + 16#64) (m := 32) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; try sep_perm)]
  sep_rw [Entails.of_eq (u32_pair_eq ((rb.sp - 416#64) + 32#64) counter prevCounter (by bv_omega))]
  let sp := rb.sp - 416#64
  let pa1 := computeMacPhysAfter paEnc
  let sa1 := computeMacSlotsAfter saEnc
  let tgtCt := pl.atomAddr signalMessageNewAtom.id + if pqMsg.isEmpty then 0x55c#64 else 0x46c#64
  let pa2 := if ct.length = 0 then pa1 else pa1 - mallocPhysCost ct.length
  let sa2 := if ct.length = 0 then sa1 else sa1 - mallocSlotsCost ct.length
  let frameCommon : SepProp :=
    ptsToUninit rb.x8 120 ∗ stackArgsOwn ∗ ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    PublicKeyAt srkPtr dqSrk srk ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
    IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ addrOwn ∗
    ptsTo outPtr .full sm.serialized ∗ m.Block outPtr sm.serialized.length ∗
    ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
    (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
    (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
    SmNewAddrSlotOwn (sp + 200#64) addrBufPtr serializedAddrs ∗
    (if serializedAddrs.isSome then m.Block addrBufPtr 36 else emp) ∗
    ptsToUninit sp 8 ∗ ptsTo (sp + 8#64) .full (leBytes64 rkPtr) ∗
    ptsTo (sp + 24#64) .full (leBytes64 pqTmpPtr) ∗
    ptsTo (sp + 32#64) .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
    ptsTo (sp + 40#64) .full (leBytes64 srkPtr) ∗
    ptsTo (sp + 48#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
    ptsTo (sp + 64#64) .full (leBytes64 macKeyPtr) ∗ ptsTo (sp + 72#64) .full (leBytes64 ctTmpPtr) ∗
    ptsToUninit (sp + 80#64) 4 ∗ ptsToU32 (sp + 84#64) .full (ver.zeroExtend 32) ∗
    ptsTo (sp + 96#64) .full
      (leBytes64 (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)) ∗
    ptsToUninit (sp + 104#64) 96 ∗ ptsToUninit (sp + 224#64) 96 ∗
    ptsTo (sp + 320#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (sp + 336#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo (sp + 352#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo (sp + 368#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (sp + 384#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (sp + 400#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let Rct : SepProp := ptsTo pqMsgPtr dqPq pqMsg ∗ ptsTo (sp + 88#64) .full (leBytes64 pqMsgPtr) ∗ frameCommon
  let midCt : SepProp := ∃ₛ rCt : MachineRegs, ∃ₛ ctBoxPtr : BitVec 64,
    ⌜rCt.sp = sp ∧ rCt.x29 = sp + 320#64 ∧ rCt.x19 = BitVec.ofNat 64 ct.length ∧ rCt.x21 = 33#64 ∧
      rCt.x22 = (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord) ∧
      rCt.x24 = rb.x8 ∧ rCt.x25 = ctBoxPtr ∧ rCt.x26 = outPtr ∧
      rCt.x27 = BitVec.ofNat 64 pqMsg.length ∧ rCt.x28 = BitVec.ofNat 64 sm.serialized.length ∧
      Simd8Eq rCt rb ∧ ctBoxPtr ≠ 0#64 ∧ ctBoxPtr.toNat + ct.length ≤ 2 ^ 64⌝ ∗
    ctx ∗ regsOwn rCt ∗ StackBelow sp (smNewStackNeed m - 416) ∗
    ptsTo ctPtr dqCt ct ∗ ptsTo (sp + 16#64) .full (leBytes64 ctPtr) ∗
    (if ct.length = 0 then emp else ptsTo ctBoxPtr .full ct ∗ m.Block ctBoxPtr ct.length) ∗
    m.Heap pa2 sa2 ∗ Rct
  refine bind_reaches_frame' tgtCt emp midCt (Carbon.emp_sepConj _).symm ?_ ?_
  · dsimp only [tgtCt, midCt]
    by_cases hct0 : ct.length = 0
    · simp only [hct0, ↓reduceIte, pa2, sa2]; sym_branch
      cases hpqE : pqMsg.isEmpty
      · have hpqBvNe : BitVec.ofNat 64 pqMsg.length ≠ 0#64 := by
          have hpqPos : 0 < pqMsg.length := by cases pqMsg with | nil => simp at hpqE | cons _ _ => simp
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
          omega
        simp only [Bool.false_eq_true, ↓reduceIte]; sym_block to 0x558; sym_branch hcbnzPq
        · apply reachesAt_reg2 1#64
          · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd, by decide, by decide⟩
          · dsimp only [Rct, frameCommon, sp]; simp only [hct0, hpqE, Bool.false_eq_true, ↓reduceIte]; sep_frame
        · exfalso; simp only [bne_eq_false_iff_eq] at hcbnzPq; exact hpqBvNe hcbnzPq
      · have hpq0 : pqMsg.length = 0 := by cases pqMsg with | nil => rfl | cons _ _ => simp at hpqE
        simp only [↓reduceIte, hpq0]; sym_block to 0x558; sym_branch; apply reachesAt_reg2 1#64
        · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd, by decide, by decide⟩
        · dsimp only [Rct, frameCommon, sp]; simp only [hct0, hpqE, hpq0, ↓reduceIte]; sep_frame
    · have hctPos : 1 ≤ ct.length := Nat.pos_of_ne_zero hct0
      have hct_tn : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hctBvNe : BitVec.ofNat 64 ct.length ≠ 0#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; rw [hct_tn] at ht; exact hct0 ht
      simp only [hct0, ↓reduceIte, pa2, sa2]; sym_branch hcbzCt
      · exfalso; simp only [beq_iff_eq] at hcbzCt; exact hctBvNe hcbzCt
      · sym_call hshim; have hsimd := simd_ch hcs hsimd; sym_block to 0x450
        have hpure_alloc : 1 ≤ (BitVec.ofNat 64 ct.length).toNat ∧
            (BitVec.ofNat 64 ct.length).toNat ≤ MAX_MALLOC_REQ ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 ct.length).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 ct.length).toNat ≤ pa1 ∧
            mallocSlotsCost (BitVec.ofNat 64 ct.length).toNat ≤ sa1 := by
          rw [hct_tn]; exact ⟨hctPos, by omega, by decide, hctPos,
            by unfold pa1 computeMacPhysAfter; omega, by unfold sa1 computeMacSlotsAfter; omega⟩
        sym_call (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm)
        have hsimd := simd_ch hcs hsimd; sym_branch hoomCt
        · simp only [beq_iff_eq] at hoomCt; simp only [hoomCt, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · rw [hct_tn]; sym_open_inv as ⟨hctBoxNe, _, _, hctBoxBnd⟩; sym_block to 0x464
          sym_call (hmemcpy dqCt ct); sym_open_inv as ⟨_⟩; have hsimd := simd_ch hcs hsimd
          cases hpqE : pqMsg.isEmpty
          · have hpqBvNe : BitVec.ofNat 64 pqMsg.length ≠ 0#64 := by
              have hpqPos : 0 < pqMsg.length := by cases pqMsg with | nil => simp at hpqE | cons _ _ => simp
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
              omega
            simp only [Bool.false_eq_true, ↓reduceIte]; sym_branch hcbzPq
            · exfalso; simp only [beq_iff_eq] at hcbzPq; exact hpqBvNe hcbzPq
            · apply reachesAt_reg2 _
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd, hctBoxNe, hctBoxBnd⟩
              · dsimp only [Rct, frameCommon, sp]; simp only [hct0, hpqE, Bool.false_eq_true, ↓reduceIte]; sep_frame
          · have hpq0 : pqMsg.length = 0 := by cases pqMsg with | nil => rfl | cons _ _ => simp at hpqE
            simp only [↓reduceIte, hpq0]; sym_branch; apply reachesAt_reg2 _
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd, hctBoxNe, hctBoxBnd⟩
            · dsimp only [Rct, frameCommon, sp]; simp only [hct0, hpqE, hpq0, ↓reduceIte]; sep_frame
  · dsimp only [tgtCt, midCt]
    refine Reaches.conseq (Entails.of_eq (Carbon.sepConj_emp _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun rCt => Reaches.exists_left fun ctBoxPtr => ?_
    refine Reaches.pure_left fun ⟨hCt_sp, hCt_fp, hCt_19, hCt_21, hCt_22, hCt_24, hCt_25,
      hCt_26, hCt_27, hCt_28, hsimdCt, hctBoxNe, hctBoxBnd⟩ => ?_
    have hrCt : rCt = { rCt with
        sp := sp, x29 := sp + 320#64, x19 := BitVec.ofNat 64 ct.length, x21 := 33#64,
        x22 := if serializedAddrs.isSome then 36#64 else vecNoneNicheWord,
        x24 := rb.x8, x25 := ctBoxPtr, x26 := outPtr,
        x27 := BitVec.ofNat 64 pqMsg.length, x28 := BitVec.ofNat 64 sm.serialized.length } := by
      cases rCt; subst hCt_sp hCt_fp hCt_19 hCt_21 hCt_22 hCt_24 hCt_25 hCt_26 hCt_27 hCt_28; rfl
    conv in (regsOwn rCt) => rw [hrCt]
    dsimp only [Rct]
    let tgtPq := pl.atomAddr signalMessageNewAtom.id + if serializedAddrs.isSome then 0x498#64 else 0x568#64
    let pa3 := if pqMsg.length = 0 then pa2 else pa2 - mallocPhysCost pqMsg.length
    let sa3 := if pqMsg.length = 0 then sa2 else sa2 - mallocSlotsCost pqMsg.length
    let Rpq : SepProp :=
      ptsTo ctPtr dqCt ct ∗ ptsTo (sp + 16#64) .full (leBytes64 ctPtr) ∗
      (if ct.length = 0 then emp else ptsTo ctBoxPtr .full ct ∗ m.Block ctBoxPtr ct.length) ∗ frameCommon
    let midPq : SepProp := ∃ₛ rPq : MachineRegs, ∃ₛ pqVecPtr : BitVec 64,
      ⌜rPq.sp = sp ∧ rPq.x29 = sp + 320#64 ∧ rPq.x19 = BitVec.ofNat 64 ct.length ∧ rPq.x21 = 33#64 ∧
        rPq.x22 = (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord) ∧
        rPq.x23 = pqVecPtr ∧ rPq.x24 = rb.x8 ∧ rPq.x25 = ctBoxPtr ∧ rPq.x26 = outPtr ∧
        rPq.x27 = BitVec.ofNat 64 pqMsg.length ∧ rPq.x28 = BitVec.ofNat 64 sm.serialized.length ∧
        Simd8Eq rPq rb ∧ pqVecPtr ≠ 0#64 ∧ pqVecPtr.toNat + pqMsg.length ≤ 2 ^ 64⌝ ∗
      ctx ∗ regsOwn rPq ∗ StackBelow sp (smNewStackNeed m - 416) ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗ ptsTo (sp + 88#64) .full (leBytes64 pqMsgPtr) ∗
      (if pqMsg.length = 0 then emp else ptsTo pqVecPtr .full pqMsg ∗ m.Block pqVecPtr pqMsg.length) ∗
      m.Heap pa3 sa3 ∗ Rpq
    refine bind_reaches_frame' tgtPq emp midPq (Carbon.emp_sepConj _).symm ?_ ?_
    · dsimp only [tgtPq, midPq]
      cases hpqE : pqMsg.isEmpty
      · have hpqPos : 1 ≤ pqMsg.length := by cases pqMsg with | nil => simp at hpqE | cons _ _ => simp
        have hpqNe0 : pqMsg.length ≠ 0 := by omega
        have hpq_tn : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Bool.false_eq_true, hpqNe0, ↓reduceIte, pa3, sa3]
        sym_call hshim; have hsimd := simd_ch hcs hsimdCt; sym_block to 0x478
        have hpure_alloc : 1 ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
            (BitVec.ofNat 64 pqMsg.length).toNat ≤ MAX_MALLOC_REQ ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ pa2 ∧
            mallocSlotsCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ sa2 := by
          rw [hpq_tn]; refine ⟨hpqPos, by omega, by decide, hpqPos, ?_, ?_⟩
          · dsimp only [pa2, pa1]; unfold computeMacPhysAfter; split <;> omega
          · dsimp only [sa2, sa1]; unfold computeMacSlotsAfter; split <;> omega
        sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm)
        have hsimd := simd_ch hcs hsimd; sym_branch hoomPq
        · simp only [beq_iff_eq] at hoomPq; simp only [hoomPq, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · rw [hpq_tn]; sym_open_inv as ⟨hpqVecNe, _, _, hpqVecBnd⟩; sym_block to 0x48c
          sym_call (hmemcpy dqPq pqMsg); sym_open_inv as ⟨_⟩; have hsimd := simd_ch hcs hsimd
          cases hserS : serializedAddrs.isSome
          · simp only [Bool.false_eq_true, ↓reduceIte]; sym_block to 0x494; sym_branch; apply reachesAt_reg2 _
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd, hpqVecNe, hpqVecBnd⟩
            · dsimp only [Rpq, frameCommon, sp]; simp only [hpqE, hpqNe0, hserS, Bool.false_eq_true, ↓reduceIte]; sep_frame
          · simp only [↓reduceIte]; sym_block to 0x494; sym_branch; apply reachesAt_reg2 _
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd, hpqVecNe, hpqVecBnd⟩
            · dsimp only [Rpq, frameCommon, sp]; simp only [hpqE, hpqNe0, hserS, Bool.false_eq_true, ↓reduceIte]; sep_frame
      · have hpq0 : pqMsg.length = 0 := by cases pqMsg with | nil => rfl | cons _ _ => simp at hpqE
        simp only [hpq0, ↓reduceIte, pa3, sa3]
        cases hserS : serializedAddrs.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]; sym_block to 0x564; sym_branch; apply reachesAt_reg2 1#64
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by (try rw [hpq0]); rfl, rfl, hsimdCt, by decide, by decide⟩
          · dsimp only [Rpq, frameCommon, sp]; simp only [hpqE, hpq0, hserS, Bool.false_eq_true, ↓reduceIte]; sep_frame
        · simp only [↓reduceIte]; sym_block to 0x564; sym_branch; apply reachesAt_reg2 1#64
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by (try rw [hpq0]); rfl, rfl, hsimdCt, by decide, by decide⟩
          · dsimp only [Rpq, frameCommon, sp]; simp only [hpqE, hpq0, hserS, ↓reduceIte]; sep_frame
    · dsimp only [tgtPq, midPq]
      refine Reaches.conseq (Entails.of_eq (Carbon.sepConj_emp _)) (fun _ => Entails.rfl) ?_
      refine Reaches.exists_left fun rPq => Reaches.exists_left fun pqVecPtr => ?_
      refine Reaches.pure_left fun ⟨hPq_sp, hPq_fp, hPq_19, hPq_21, hPq_22, hPq_23,
        hPq_24, hPq_25, hPq_26, hPq_27, hPq_28, hsimdPq, hpqVecNe, hpqVecBnd⟩ => ?_
      have hrPq : rPq = { rPq with
          sp := sp, x29 := sp + 320#64, x19 := BitVec.ofNat 64 ct.length, x21 := 33#64,
          x22 := if serializedAddrs.isSome then 36#64 else vecNoneNicheWord,
          x23 := pqVecPtr, x24 := rb.x8, x25 := ctBoxPtr, x26 := outPtr,
          x27 := BitVec.ofNat 64 pqMsg.length, x28 := BitVec.ofNat 64 sm.serialized.length } := by
        cases rPq
        subst hPq_sp hPq_fp hPq_19 hPq_21 hPq_22 hPq_23 hPq_24 hPq_25 hPq_26 hPq_27 hPq_28; rfl
      conv in (regsOwn rPq) => rw [hrPq]
      dsimp only [Rpq, frameCommon]
      have hpa3_post : physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa3 := by
        dsimp only [pa3, pa2, pa1]; split <;> split <;> omega
      have hsa3_post : slotsAvail - smNewSlotsNeed ≤ sa3 := by
        dsimp only [sa3, sa2, sa1]; split <;> split <;> omega
      have hsub_ep : (slotsAvail - 32) - signalMessageNewSlotsNeed = slotsAvail - smNewSlotsNeed := by
        unfold signalMessageNewSlotsNeed smNewSlotsNeed; omega
      let restPost : SepProp :=
        stackArgsOwn ∗ ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
        ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
        IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn
      cases hser : serializedAddrs with
      | none =>
        simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
        refine reaches_bupd_frame (demote_smNewAddrSlotOwn_none (sp + 200#64) addrBufPtr) (by sep_perm) ?_
        sep_rw [Entails.of_eq (show
          (ptsToUninit (sp + 104#64) 96 ∗ ptsToUninit (sp + 200#64) 24 ∗ ptsToUninit (sp + 224#64) 96) =
          ptsToUninit (sp + 104#64) 216 by
          rw [ptsToUninit_add (addr := sp + 104#64) (m := 96) (n := 120) (by decide),
              ptsToUninit_add (addr := (sp + 104#64) + 96#64) (m := 24) (n := 96) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; try sep_perm)]
        sym_block to 0x578; apply with_regs; intro r578
        refine Reaches.mono_pre ?_
          (Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepExists_mono fun _ => sepExists_mono fun _ => by rw [hsub_ep]; dsimp only [restPost]; sep_perm)))))
            (sm_new_epilogue_from_578_ok F m ver macKey none srk counter prevCounter
              ct pqMsg localIk remoteIk srkPtr ctPtr localIkPtr remoteIkPtr macKeyPtr pqMsgPtr
              outPtr ctBoxPtr pqVecPtr 0#64 rPq.x20 rkPtr ctTmpPtr pqTmpPtr dqSrk
              pa3 sa3 physAvail (slotsAvail - 32) restPost rb r578
              hpl hcode hrt hm hsp h416 hsret120 (by omega) (by omega)
              (by dsimp only [sm] at hsmSerLen; rw [hser] at hsmSerLen; omega)
              (by dsimp only [sm] at hsmSerLen; rw [hser] at hsmSerLen; omega)
              houtNe (by dsimp only [sm] at hsmSerLen; rw [hser] at hsmSerLen; omega)
              hctBoxNe hctBoxBnd hpqVecNe hpqVecBnd hrkNe hctTmpNe hpqTmpNe
              hpa3_post (by rw [hsub_ep]; exact hsa3_post)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by dsimp only [r578]; simp only [sm, hser]) hsimdPq))
        dsimp only [AddrOutPayload, restPost, ptsToU32, ptsToU64, r578, sm, sp]; simp only [hser]; sep_frame
      | some addrBs =>
        simp only [Option.isSome, ↓reduceIte]
        sep_rw [open_smNewAddrSlotOwn_some (sp + 200#64) addrBufPtr addrBs]
        sym_open_inv as ⟨haddr36, haddrNe, haddrBnd⟩
        sym_block to 0x4a0; sym_branch
        refine reaches_bupd_frame (demote_smNewAddrSlot_after_4a0 (sp + 200#64) addrBufPtr hsp208)
          (by sep_perm) ?_
        sep_rw [Entails.of_eq (show
          (ptsToUninit (sp + 104#64) 96 ∗ ptsToUninit (sp + 200#64) 24 ∗ ptsToUninit (sp + 224#64) 96) =
          ptsToUninit (sp + 104#64) 216 by
          rw [ptsToUninit_add (addr := sp + 104#64) (m := 96) (n := 120) (by decide),
              ptsToUninit_add (addr := (sp + 104#64) + 96#64) (m := 24) (n := 96) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; try sep_perm)]
        apply with_regs; intro r578
        refine Reaches.mono_pre ?_
          (Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepExists_mono fun _ => sepExists_mono fun _ => by rw [hsub_ep]; dsimp only [restPost]; sep_perm)))))
            (sm_new_epilogue_from_578_ok F m ver macKey (some addrBs) srk counter prevCounter
              ct pqMsg localIk remoteIk srkPtr ctPtr localIkPtr remoteIkPtr macKeyPtr pqMsgPtr
              outPtr ctBoxPtr pqVecPtr addrBufPtr 36#64 rkPtr ctTmpPtr pqTmpPtr dqSrk
              pa3 sa3 physAvail (slotsAvail - 32) restPost rb r578
              hpl hcode hrt hm hsp h416 hsret120 (by omega) (by omega)
              (by dsimp only [sm] at hsmSerLen; rw [hser] at hsmSerLen; omega)
              (by dsimp only [sm] at hsmSerLen; rw [hser] at hsmSerLen; omega)
              houtNe (by dsimp only [sm] at hsmSerLen; rw [hser] at hsmSerLen; omega)
              hctBoxNe hctBoxBnd hpqVecNe hpqVecBnd hrkNe hctTmpNe hpqTmpNe
              hpa3_post (by rw [hsub_ep]; exact hsa3_post)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by dsimp only [r578]; simp only [sm, hser]) hsimdPq))
        have hap : (ptsTo addrBufPtr .full addrBs ∗ m.Block addrBufPtr 36) ⊢
            AddrOutPayload m.Block addrBufPtr 36#64 (some addrBs) :=
          pure_sepConj_intro_left ⟨haddr36, haddrNe, haddrBnd, rfl⟩ Entails.rfl
        dsimp only [restPost, ptsToU32, ptsToU64, r578, sm, sp]; simp only [hser]; sep_rw [hap]; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
