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
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2f -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.PanicFmt
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `RatchetState::consume_message_key` Skipped-Key Loop (`Protocol.DoubleRatchet2h`)

Proves single-step skipped-key insertion and chain-key advancement (`store_skipped_and_step_360`,
`+0x360 .. +0x508`), the `find_receiver_chain_index == None` panic exit (`advance_chain_panic_none_360`,
`+0x360 .. +0x9a8`), and the full `advance_chain` loop (`advance_chain_loop_360`) of `P109` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2h

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsToUninit_zero sepExists_intro sepExists_elim sepExists_mono sepImp_intro sepImp_mp
  sepImp_mp_symm pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc emp_sepConj
  sepConj_emp sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memmoveInBufSpec memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open VerifiedLibraries.RustStd (rustAllocSym divergeSpec divergeSpec_frameX16 divergeSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (chainHmac messageKeySeed chainKeySeed)
open CryptoGames.LibsignalSession (ShaCompress PublicKey ChainKey MessageKeyGenerator ReceiverChain RatchetState maxMessageKeys)
open CryptoVerification.SessionModel (ChainsOk chainStepN skippedKeys)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1 findIdx?_go_set_of_eq
  index_ne_allOnes_of_add_succ_eq step1_index_toNat_add mem_of_getElem?_some
  chainStepN_index_eq index_toNat_add_sub_eq)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym optionExpectFailedSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.PanicFmt (option_expect_failed_in_runtime_ctx)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt ChainKeyAt RustVecU8Own ProtoMessageKeyData
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn RatchetStateOwn)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Atom hmacSha256Spec hmacSha256Spec_frameX16 hmacSha256Spec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false reaches_forget_ptsTo
  reaches_merge_uninit reaches_strip_alloc_pure ptsToU64_pair_eq alloc_u8_pure SimdCsEq simdCsEq_upd simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed leBytes128_pair_of_len32)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (keyToBytes32_bytesToKey32_of_len32)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (findRecvChainIdxAtom ratchetConsumeMessageKeyAtom
  FindIdxRetRegs findReceiverChainIndexSpec findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  protoChainSliceOwn_split findIdx_lt_length)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (growCredits growCredits_le_11 protoChainSliceOwn_set
  pack_ratchetState_full vecProtoChain_payload_split)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2f (halfDq VecProtoMessageKeyCapOwn vecProtoMessageKeyCapOwn_to_own
  vecProtoMessageKeyOwn_eq_exists_cap rustVecU8Own_borrow vecProtoMessageKeyCapOwn_borrow optProtoChainKeyOwn_borrow protoChainSliceOwn_borrow)

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  divergeSpec_frameX16 divergeSpec_frameX30

/-! ## 1. Cost Constants, Pure `skippedKeys` Bridges, & Fractional Chain Borrow -/

theorem reallocPhysCost_20000_eq : reallocPhysCost 20000 = 1081344 := by decide

theorem reallocSlotsCost_20000_eq : reallocSlotsCost 20000 = 36 := by decide

private theorem req_32_le_max : 32 ≤ MAX_MALLOC_REQ := by decide

attribute [local irreducible]
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost growCredits

private theorem reaches_at_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} (h : P ⊢ Q) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.mono_pre h (Reaches.refl onExit pc Q)

private theorem simdCsEq_after_call {r0 r1 rPre rPost : MachineRegs}
    (h1 : SimdCsEq r0 r1) (hcsp : CalleeSavedPreserved rPre rPost)
    (h8 : rPre.simd.v8 = r1.simd.v8 := by rfl) (h9 : rPre.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : rPre.simd.v10 = r1.simd.v10 := by rfl) (h11 : rPre.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : rPre.simd.v12 = r1.simd.v12 := by rfl) (h13 : rPre.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : rPre.simd.v14 = r1.simd.v14 := by rfl) (h15 : rPre.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 rPost :=
  simdCsEq_step (simdCsEq_v8_15 h1 h8 h9 h10 h11 h12 h13 h14 h15) hcsp

private theorem take_append_take_le {α : Type} :
    ∀ (ys xs : List α) {n m : Nat}, n ≤ m → (ys ++ xs.take m).take n = (ys ++ xs).take n
  | [], xs, n, m, h => by simp [List.take_take, Nat.min_eq_left h]
  | _ :: _, _, 0, _, _ => rfl
  | y :: ys, xs, n + 1, m + 1, h =>
    congrArg (y :: ·) (take_append_take_le ys xs (by omega))

theorem skippedKeys_step_take (F : ShaCompress) (rem : Nat) (ck : ChainKey)
    (mks : List MessageKeyGenerator) :
    (skippedKeys F rem (step1 F ck) ++ ((ck.messageKeys F :: mks).take maxMessageKeys)).take maxMessageKeys =
      (skippedKeys F (rem + 1) ck ++ mks).take maxMessageKeys := by
  change (skippedKeys F rem (step1 F ck) ++ (([ck.messageKeys F] ++ mks).take maxMessageKeys)).take maxMessageKeys =
    ((skippedKeys F rem (step1 F ck) ++ [ck.messageKeys F]) ++ mks).take maxMessageKeys
  rw [take_append_take_le _ _ (Nat.le_refl _), List.append_assoc]

private theorem map_set_eq {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (x : α), (xs.set i x).map f = (xs.map f).set i (f x)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, v => congrArg (f x :: ·) (map_set_eq f xs i v)

private theorem borrow_pair {A1 A2 B1 B2 : SepProp}
    (h1 : A1 ⊢ B1 ∗ (B1 -∗ A1)) (h2 : A2 ⊢ B2 ∗ (B2 -∗ A2)) :
    (A1 ∗ A2) ⊢ (B1 ∗ B2) ∗ ((B1 ∗ B2) -∗ (A1 ∗ A2)) := by
  refine Entails.trans (sepConj_mono h1 h2) ?_
  have hp1 : ((B1 ∗ (B1 -∗ A1)) ∗ (B2 ∗ (B2 -∗ A2))) =
      ((B1 ∗ B2) ∗ ((B1 -∗ A1) ∗ (B2 -∗ A2))) := by sep_perm
  rw [hp1]; refine sepConj_mono_right _ (sepImp_intro ?_)
  have hp2 : (((B1 -∗ A1) ∗ (B2 -∗ A2)) ∗ (B1 ∗ B2)) =
      ((B1 ∗ (B1 -∗ A1)) ∗ (B2 ∗ (B2 -∗ A2))) := by sep_perm
  rw [hp2]; exact sepConj_mono (sepImp_mp_symm B1 A1) (sepImp_mp_symm B2 A2)

/-- Split `ProtoChainSliceOwn` around index `ci` with explicit `mkCap` on `messageKeys`. -/
@[expose] def ChainSplitAtCi (block : BitVec 64 → Nat → SepProp)
    (rcBuf : BitVec 64) (rcs0 : List ReceiverChain) (ci : Nat)
    (ch0 : ReceiverChain) (mkCap : Nat) (mksCur : List MessageKeyGenerator) : SepProp :=
  let elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
  ProtoChainSliceOwn block rcBuf .full ((rcs0.map .ofReceiverChain).take ci) ∗
  RustVecU8Own block elemPtr .full ch0.senderRatchetKey.serialize ∗
  RustVecU8Own block (elemPtr + 24#64) .full [] ∗
  VecProtoMessageKeyCapOwn block (elemPtr + 48#64) .full mkCap (mksCur.map .ofGenerator) ∗
  OptProtoChainKeyOwn block (elemPtr + 72#64) .full (ch0.chainKey.map .ofChainKey) ∗
  ProtoChainSliceOwn block (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))) .full
    ((rcs0.map .ofReceiverChain).drop (ci + 1))

/-- Borrows a `halfDq` read-only `ProtoChainSliceOwn` for `rcs0.set ci { ch0 with messageKeys := mksCur }`
while preserving the exact `mkCap` of `VecProtoMessageKeyCapOwn` across the wand. -/
theorem chainSplitAtCi_borrow (block : BitVec 64 → Nat → SepProp)
    (rcBuf : BitVec 64) (rcs0 : List ReceiverChain) (ci : Nat)
    (ch0 : ReceiverChain) (mkCap : Nat) (mksCur : List MessageKeyGenerator)
    (hci : ci < rcs0.length)
    (helem104 : (rcBuf + BitVec.ofNat 64 (104 * ci)).toNat + 104 ≤ 2 ^ 64) :
    ChainSplitAtCi block rcBuf rcs0 ci ch0 mkCap mksCur ⊢
      ProtoChainSliceOwn block rcBuf halfDq
        ((rcs0.set ci { ch0 with messageKeys := mksCur }).map .ofReceiverChain) ∗
      (ProtoChainSliceOwn block rcBuf halfDq
          ((rcs0.set ci { ch0 with messageKeys := mksCur }).map .ofReceiverChain) -∗
        ChainSplitAtCi block rcBuf rcs0 ci ch0 mkCap mksCur) := by
  set chCur : ReceiverChain := { ch0 with messageKeys := mksCur }
  dsimp only [ChainSplitAtCi]
  set elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
  have hch_half :
      ProtoChainOwn block elemPtr halfDq (.ofReceiverChain chCur) =
        (RustVecU8Own block elemPtr halfDq ch0.senderRatchetKey.serialize ∗
          RustVecU8Own block (elemPtr + 24#64) halfDq [] ∗
          VecProtoMessageKeyOwn block (elemPtr + 48#64) halfDq (mksCur.map .ofGenerator) ∗
          OptProtoChainKeyOwn block (elemPtr + 72#64) halfDq (ch0.chainKey.map .ofChainKey)) := by
    dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain, chCur]
    rw [pure_eq_emp helem104, emp_sepConj]
  have hset_half :
      (ProtoChainSliceOwn block rcBuf halfDq ((rcs0.map .ofReceiverChain).take ci) ∗
        RustVecU8Own block elemPtr halfDq ch0.senderRatchetKey.serialize ∗
        RustVecU8Own block (elemPtr + 24#64) halfDq [] ∗
        VecProtoMessageKeyOwn block (elemPtr + 48#64) halfDq (mksCur.map .ofGenerator) ∗
        OptProtoChainKeyOwn block (elemPtr + 72#64) halfDq (ch0.chainKey.map .ofChainKey) ∗
        ProtoChainSliceOwn block (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))) halfDq
          ((rcs0.map .ofReceiverChain).drop (ci + 1))) =
      ProtoChainSliceOwn block rcBuf halfDq ((rcs0.set ci chCur).map .ofReceiverChain) := by
    have hs := protoChainSliceOwn_set block halfDq (rcs0.map .ofReceiverChain) rcBuf ci
      (.ofReceiverChain chCur) (by simp [hci])
    rw [hch_half, ← map_set_eq] at hs
    simpa only [sepConj_assoc] using hs
  have hb :=
    borrow_pair (protoChainSliceOwn_borrow block ((rcs0.map .ofReceiverChain).take ci) rcBuf)
      (borrow_pair (rustVecU8Own_borrow block elemPtr ch0.senderRatchetKey.serialize)
        (borrow_pair (rustVecU8Own_borrow block (elemPtr + 24#64) [])
          (borrow_pair
            (vecProtoMessageKeyCapOwn_borrow block (elemPtr + 48#64) mkCap (mksCur.map .ofGenerator))
            (borrow_pair
              (optProtoChainKeyOwn_borrow block (elemPtr + 72#64) (ch0.chainKey.map .ofChainKey))
              (protoChainSliceOwn_borrow block ((rcs0.map .ofReceiverChain).drop (ci + 1))
                (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))))))))
  rw [← hset_half]
  exact hb

/-- Repacks `ChainSplitAtCi` back into a full `ProtoChainSliceOwn` (dropping `mkCap`). -/
theorem chainSplitAtCi_to_slice (block : BitVec 64 → Nat → SepProp)
    (rcBuf : BitVec 64) (rcs0 : List ReceiverChain) (ci : Nat)
    (ch0 : ReceiverChain) (mkCap : Nat) (mksCur : List MessageKeyGenerator)
    (hci : ci < rcs0.length)
    (helem104 : (rcBuf + BitVec.ofNat 64 (104 * ci)).toNat + 104 ≤ 2 ^ 64) :
    ChainSplitAtCi block rcBuf rcs0 ci ch0 mkCap mksCur ⊢
      ProtoChainSliceOwn block rcBuf .full
        ((rcs0.set ci { ch0 with messageKeys := mksCur }).map .ofReceiverChain) := by
  dsimp only [ChainSplitAtCi]
  set elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
  sep_rw [vecProtoMessageKeyCapOwn_to_own]
  have hch_full :
      (RustVecU8Own block elemPtr .full ch0.senderRatchetKey.serialize ∗
        RustVecU8Own block (elemPtr + 24#64) .full [] ∗
        VecProtoMessageKeyOwn block (elemPtr + 48#64) .full (mksCur.map .ofGenerator) ∗
        OptProtoChainKeyOwn block (elemPtr + 72#64) .full (ch0.chainKey.map .ofChainKey)) ⊢
      ProtoChainOwn block elemPtr .full (.ofReceiverChain { ch0 with messageKeys := mksCur }) := by
    dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
    exact pure_sepConj_intro_left helem104 Entails.rfl
  sep_rw [hch_full]
  rw [map_set_eq, ← protoChainSliceOwn_set block .full (rcs0.map .ofReceiverChain) rcBuf ci
    (.ofReceiverChain { ch0 with messageKeys := mksCur }) (by simp [hci])]
  sep_frame

/-! ## 2. `optionExpectAtSpec` & `+0x360 .. +0x9a8` Panic Branch -/

/-- Call-site `AbiSpec` for `core::option::expect_failed` with persistent `.rodata` absorbed in `ctx`. -/
@[expose] def optionExpectAtSpec (heap : Nat → Nat → SepProp) (stackNeed : Nat)
    (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) (pa sa : Nat) (abortPre : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msgLen ∧ rb.x2 = locPtr⌝ ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

@[simp] theorem optionExpectAtSpec_frameX16 (h : Nat → Nat → SepProp) (s : Nat) (mp : BitVec 64) (ml : Nat)
    (lp : BitVec 64) (pa sa : Nat) (P : SepProp) :
    (optionExpectAtSpec h s mp ml lp pa sa P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem optionExpectAtSpec_frameX30 (h : Nat → Nat → SepProp) (s : Nat) (mp : BitVec 64) (ml : Nat)
    (lp : BitVec 64) (pa sa : Nat) (P : SepProp) :
    (optionExpectAtSpec h s mp ml lp pa sa P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp] optionExpectAtSpec_frameX16 optionExpectAtSpec_frameX30

theorem optionExpectAt_of_hook {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (panicStack : Nat)
    (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) (pa sa : Nat) (abortPre : SepProp)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre)) :
    AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
      (optionExpectAtSpec heap (240 + panicStack) msgPtr msgLen locPtr pa sa abortPre) :=
  AbiCallOk.conseq (spec := divergeSpec (240 + panicStack) abortPre) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
    (fun _ _ => Entails.rfl) (option_expect_failed_in_runtime_ctx panicStack abortPre hpl.runtime hrt hhook)

set_option maxHeartbeats 300000 in
/-- Core `+0x360 .. +0x9a8` `findReceiverChainIndex = none` branch parameterized by `optionExpectAtSpec`. -/
theorem advance_chain_panic_none_at_360 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (abortPre : SepProp)
    (rL : MachineRegs) (spF rsPtr theirEkPtr ckPtr : BitVec 64) (dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (pa sa panicStack stackRem : Nat) (R : SepProp) (post : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hhmac : ∀ paH saH sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
        (hmacSha256Spec F (m.Heap paH saH) sretPtr keyPtr dataPtr dqKey dqData key data))
    (hfindIdx : ∀ bufPtr dqRs rcs,
      AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hexpect : AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
      (optionExpectAtSpec m.Heap (240 + panicStack)
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id) 47
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) abortPre))
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 384 ≤ 2 ^ 64)
    (hstack_hmac : 5120 ≤ stackRem)
    (hstack_alloc : m.mallocStackNeed ≤ stackRem)
    (hstack_panic : 240 + panicStack ≤ stackRem)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hnone : rs.findReceiverChainIndex theirEk = none)
    (hsp : rL.sp = spF) (hfp : rL.x29 = spF + 384#64)
    (hx19 : rL.x19 = 1#64) (hx21 : rL.x21 = ckPtr)
    (hx23 : rL.x23 = rsPtr) (hx26 : rL.x26 = theirEkPtr) (hx27 : rL.x27 = spF + 256#64) :
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
      (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
        ptsToUninit (spF + 160#64) 32 ∗
        ptsToUninit (spF + 256#64) 32 ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗
        ChainKeyAt ckPtr .full ck ∗
        abortPre ∗ m.Heap pa sa ∗ R)
      post := by
  have hven378 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x378
  have hven37c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x37c
  have hven388 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x388
  have hven3ac := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x3ac
  have hven9a8 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x9a8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  dsimp only [ChainKeyAt]
  sym_open_inv as ⟨hckBnd⟩
  have hsp160 : ptsToUninit (spF + 160#64) 32 =
      (ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 31) (by decide)
  sep_rw [Entails.of_eq hsp160]
  have hrL : rL = { rL with
      sp := spF, x29 := spF + 384#64, x19 := 1#64,
      x21 := ckPtr, x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases rL; dsimp only at *; rw [hsp, hfp, hx19, hx21, hx23, hx26, hx27]
  rw [hrL]
  sym_steps to 0x378
  have hfp_sub : (spF + 384#64) - 128#64 = spF + 256#64 := by bv_omega
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  rw [hfp_sub, show BitVec.truncate 8 (1#64 : BitVec 64) = 0x01#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
        BitVec.ofNat 64 (keyToBytes32 ck.key).length by rw [hkey32]; rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  have hh_pre1 : (spF + 256#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hh_pre2 : ckPtr.toNat + (keyToBytes32 ck.key).length ≤ 2 ^ 64 := by
    simp [keyToBytes32]; omega
  have hh_pre3 : (keyToBytes32 ck.key).length < 2 ^ 60 := by simp [keyToBytes32]
  have hh_pre4 : (spF + 160#64).toNat + ([0x01#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp; bv_omega
  have hh_pre5 : ([0x01#8] : List (BitVec 8)).length < 2 ^ 59 := by decide
  have hcall_h1 := hhmac pa sa (spF + 256#64) ckPtr (spF + 160#64) .full .full
    (keyToBytes32 ck.key) [0x01#8]
  sym_call hcall_h1
  sym_call hshim
  sym_steps to 0x388
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa)
    (n := 32) (by decide) req_32_le_max hpa32 hsa32
  sym_call (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
  sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom
    simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let seedBuf := rb_ret.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := seedBuf) (n := 32) (by sep_frame; exact Entails.rfl)
      fun _hseedNe _ hseedBnd => ?_
    dsimp only [RatchetStateOwn, VecProtoChainOwn]
    sym_open_inv as ⟨_padRs, rcCap, rcBuf, _hrs176, _hpadRs, _hrs24, hrcLe, _hrc63, hrc104_63, _hrcNz, _hrcAl, hrcBnd⟩
    have hml_rc : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length =
        rs.receiverChains.length := List.length_map _
    rw [hml_rc] at hrcLe ⊢
    sep_rw [Entails.of_eq (vecProtoChain_payload_split m.Block rcBuf rcCap rs.receiverChains hrcLe)]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rs.receiverChains.length))]
    have hseed32 : (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length = 32 :=
      hmacWith_length F (keyToBytes32 ck.key) [0x01#8]
    sym_steps to 0x3ac
    have hf_pre1 : 104 * rs.receiverChains.length < 2 ^ 63 := by omega
    have hf_pre2 : rs.receiverChains.length = 0 ∨ rcBuf.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 := by
      by_cases h0 : rcCap = 0
      · left; omega
      · right; omega
    sym_call (hfindIdx rcBuf .full rs.receiverChains)
    sym_open_inv as ⟨hret_find⟩
    have hfind_eq : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
        rs.findReceiverChainIndex theirEk := rfl
    rw [hfind_eq, hnone] at hret_find
    dsimp only [FindIdxRetRegs] at hret_find
    sym_steps to 0x3b4
    sym_branch hne1
    · sym_steps to 0x9a8
      sym_call hexpect
      exact reaches_contradict_false (by sep_cancel)
    · exfalso; rw [hret_find] at hne1; simp at hne1

/-! ## 3. `+0x360 .. +0x508`: Single Iteration & Full `advance_chain` Loop -/

/-- Register invariant at loop head `+0x360` and loop exit `+0x50c`. -/
@[expose] def StepIterRegs (rb0 : MachineRegs) (spF rsPtr theirEkPtr ckPtr : BitVec 64)
    (ckIdx : BitVec 32) (r : MachineRegs) : Prop :=
  r.sp = spF ∧ r.x29 = spF + 384#64 ∧ r.x19 = 1#64 ∧
  r.x21 = ckPtr ∧ r.x23 = rsPtr ∧ r.x26 = theirEkPtr ∧
  r.x27 = spF + 256#64 ∧ r.x28.truncate 32 = ckIdx ∧ SimdCsEq rb0 r

/-- Generalized spatial loop invariant parameterized by an arbitrary `block` and `heapRes`. -/
@[expose] def StepIterStateGen (block : BitVec 64 → Nat → SepProp) (heapRes : SepProp)
    (spF rsPtr rcBuf theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rcs0 : List ReceiverChain) (theirEk : PublicKey)
    (ch0 : ReceiverChain) (ckCur : ChainKey) (counter : BitVec 32)
    (ci mkCap : Nat) (mksCur : List MessageKeyGenerator) : SepProp :=
  ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
  ptsToU32 (spF + 124#64) .full counter ∗
  ptsToUninit (spF + 160#64) 32 ∗
  ptsToUninit (spF + 256#64) 32 ∗
  ptsTo (rsPtr + 8#64) .full (leBytes64 rcBuf ++ leBytes64 (BitVec.ofNat 64 rcs0.length)) ∗
  ChainSplitAtCi block rcBuf rcs0 ci ch0 mkCap mksCur ∗
  PublicKeyAt theirEkPtr dqEk theirEk ∗
  ChainKeyAt ckPtr .full ckCur ∗
  heapRes

/-- Spatial loop invariant for `store_skipped_and_step_360` and `advance_chain_loop_360`. -/
@[expose] def StepIterState {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF rsPtr rcBuf theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rcs0 : List ReceiverChain) (theirEk : PublicKey)
    (ch0 : ReceiverChain) (ckCur : ChainKey) (counter : BitVec 32)
    (ci mkCap : Nat) (mksCur : List MessageKeyGenerator) (pa sa : Nat) : SepProp :=
  StepIterStateGen m.Block (m.Heap pa sa) spF rsPtr rcBuf theirEkPtr ckPtr
    dqEk rcs0 theirEk ch0 ckCur counter ci mkCap mksCur

/-- Parametric `rust_alloc(32, 1)` specification for the 32-byte skipped-key seed allocation
(`rfl`-identical to `PoolAllocRatchet2.rdlAllocSeed32Spec` when instantiated to `RatchetPoolHeap`). -/
@[expose] def seed32AllocSpec (heapIn heapOut : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = 32#64 ∧ rb.x1 = 1#64⌝ ∗ heapIn
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + 32 ≤ USER_VA_LIMIT ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr 32 ∗ block ptr 32 ∗ heapOut

@[simp] theorem seed32AllocSpec_frameX16 (hIn hOut : SepProp) (b : BitVec 64 → Nat → SepProp) (sn : Nat) :
    (seed32AllocSpec hIn hOut b sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem seed32AllocSpec_frameX30 (hIn hOut : SepProp) (b : BitVec 64 → Nat → SepProp) (sn : Nat) :
    (seed32AllocSpec hIn hOut b sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp] seed32AllocSpec_frameX16 seed32AllocSpec_frameX30

theorem seed32Alloc_of_rdlAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (seed32AllocSpec (m.Heap pa sa) (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        m.Block m.mallocStackNeed) := by
  intro rb cap hsp hle
  dsimp only [seed32AllocSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = 32#64 ∧ rb.x1 = 1#64⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcall := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm rb cap hsp hle
  dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec] at hcall
  refine Reaches.conseq ?_ (fun _ => ?_) hcall
  · rw [hx0, hx1]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨by decide, req_32_le_max, by decide, by decide, hpa32, hsa32⟩ Entails.rfl)))
  · rw [hx0]; exact Entails.rfl

private theorem forget_sp160_1_to_32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (b : BitVec 8)
    (hperm : P ⊢ (ptsTo (spF + 160#64) .full [b] ∗ ptsToUninit (spF + 161#64) 31) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 160#64) 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_ptsTo (spF + 160#64) 1
    (Entails.trans hperm (by sep_frame; exact Entails.rfl)) rfl ?_
  have hm : (ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31) =
      ptsToUninit (spF + 160#64) 32 := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 31) (by decide)).symm
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hm]; sep_frame) hk

private theorem trunc32_zext64_add1 (idx : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (idx + BitVec.truncate 32 1#64)) = idx + 1 := by
  change BitVec.truncate 32 (BitVec.zeroExtend 64 (idx + 1#32)) = idx + 1#32
  bv_omega

private theorem lo_false_of_add_one {idx counter : BitVec 32}
    (hrem : idx.toNat + 1 = counter.toNat)
    (hlo : decide (idx + BitVec.truncate 32 1#64 < counter) = true) : False := by
  simp only [decide_eq_true_eq] at hlo
  change idx + 1#32 < counter at hlo
  bv_omega

private theorem lo_true_of_add_succ_succ {idx counter : BitVec 32} {r : Nat}
    (hrem : idx.toNat + (r + 2) = counter.toNat)
    (hlo : decide (idx + BitVec.truncate 32 1#64 < counter) = false) : False := by
  simp only [decide_eq_false_iff_not] at hlo
  apply hlo
  change idx + 1#32 < counter
  bv_omega

set_option maxHeartbeats 300000 in
/-- Generalized single iteration `+0x360 .. +0x4f4` (via `+0x4f8 .. +0x508` when growing
`Vec<MessageKey>`), stepping to `+0x50c` when `rem = 0` or back to `+0x360` when `rem > 0`,
parameterized over arbitrary heap predicates, seed-32 allocation, and `+0x3cc .. +0x4a4` prepend/trim. -/
theorem store_skipped_and_step_gen_360 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (heapIn heapMid : SepProp)
    (heapOut : Nat → Nat → SepProp) (allocStackNeed : Nat)
    (PostCond : Nat → Nat → Nat → Prop) (F : ShaCompress)
    (rb0 rL : MachineRegs) (spF rsPtr rcBuf theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rcs0 : List ReceiverChain) (theirEk : PublicKey)
    (ch0 : ReceiverChain) (ckCur : ChainKey) (counter : BitVec 32)
    (ci rem mkCap : Nat) (mksCur : List MessageKeyGenerator) (stackRem : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hhmacIn : ∀ sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
        (hmacSha256Spec F heapIn sretPtr keyPtr dataPtr dqKey dqData key data))
    (hhmacOut : ∀ pa2 sa2 sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
        (hmacSha256Spec F (heapOut pa2 sa2) sretPtr keyPtr dataPtr dqKey dqData key data))
    (hallocSeed32 : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (seed32AllocSpec heapIn heapMid block allocStackNeed))
    (hfindIdx : ∀ bufPtr dqRs rcs,
      AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
        (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hprependTrim : ∀ (r3cc : MachineRegs) (seedBuf : BitVec 64),
      (ckCur.messageKeys F).seed.length = 32 → seedBuf ≠ 0#64 → seedBuf.toNat + 32 ≤ 2 ^ 64 →
      r3cc.sp = spF → r3cc.x29 = spF + 384#64 → r3cc.x19 = 1#64 → r3cc.x20 = seedBuf →
      r3cc.x25 = rcBuf + BitVec.ofNat 64 (104 * ci) → r3cc.x27 = spF + 256#64 →
      r3cc.x28.truncate 32 = (ckCur.messageKeys F).counter → SimdCsEq rb0 r3cc →
      ReachesAt onExit
        (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x3cc#64)
        (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x4a4#64)
        (ctx ∗ regsOwn r3cc ∗ StackBelow spF stackRem ∗
          ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
          VecProtoMessageKeyCapOwn block ((rcBuf + BitVec.ofNat 64 (104 * ci)) + 48#64) .full mkCap
            (mksCur.map .ofGenerator) ∗
          ptsTo seedBuf .full (ckCur.messageKeys F).seed ∗ block seedBuf 32 ∗ heapMid)
        (∃ₛ r4a4 : MachineRegs, ∃ₛ mkCap' pa2 sa2 : Nat,
          ⌜r4a4.sp = spF ∧ r4a4.x29 = spF + 384#64 ∧ r4a4.x19 = 1#64 ∧
            r4a4.x21 = r3cc.x21 ∧ r4a4.x22 = r3cc.x22 ∧ r4a4.x23 = r3cc.x23 ∧
            r4a4.x27 = spF + 256#64 ∧ SimdCsEq rb0 r4a4 ∧ PostCond mkCap' pa2 sa2⌝ ∗
          regsOwn r4a4 ∗ StackBelow spF stackRem ∗
          ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
          VecProtoMessageKeyCapOwn block ((rcBuf + BitVec.ofNat 64 (104 * ci)) + 48#64) .full mkCap'
            (((ckCur.messageKeys F :: mksCur).take maxMessageKeys).map .ofGenerator) ∗
          heapOut pa2 sa2))
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 384 ≤ 2 ^ 64)
    (hstack_hmac : 5120 ≤ stackRem)
    (hstack_alloc : allocStackNeed ≤ stackRem)
    (hci_find : rcs0.findIdx? (fun c => c.senderRatchetKey == theirEk) = some ci)
    (hch0 : rcs0[ci]? = some ch0)
    (hrc104_63 : 104 * rcs0.length < 2 ^ 63)
    (hrcBnd : rcBuf.toNat + 104 * rcs0.length ≤ 2 ^ 64)
    (hrem : ckCur.index.toNat + (rem + 1) = counter.toNat)
    (hregs : StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ckCur.index rL) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
      (if rem = 0 then pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64
       else pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
      (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
        StepIterStateGen block heapIn spF rsPtr rcBuf theirEkPtr ckPtr dqEk rcs0 theirEk
          ch0 ckCur counter ci mkCap mksCur)
      (∃ₛ rOut : MachineRegs, ∃ₛ mkCap' pa' sa' : Nat,
        ⌜StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr (step1 F ckCur).index rOut ∧
          PostCond mkCap' pa' sa'⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗
        StepIterStateGen block (heapOut pa' sa') spF rsPtr rcBuf theirEkPtr ckPtr dqEk rcs0 theirEk
          ch0 (step1 F ckCur) counter ci mkCap'
          ((ckCur.messageKeys F :: mksCur).take maxMessageKeys)) := by
  obtain ⟨hsp, hfp, hx19, hx21, hx23, hx26, hx27, hw28, hsimd⟩ := hregs
  have hci_lt : ci < rcs0.length := findIdx_lt_length hci_find
  set elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
  have helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [elemPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 104 * ci < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rcBuf.toNat + 104 * ci < 2 ^ 64)]
    omega
  have hven378 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x378
  have hven37c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x37c
  have hven388 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x388
  have hven3ac := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x3ac
  have hven4c0 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x4c0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hidx_ne : ckCur.index ≠ BitVec.allOnes 32 :=
    index_ne_allOnes_of_add_succ_eq ckCur counter rem hrem
  unfold ReachesAt
  conv => enter [3]; dsimp only [StepIterStateGen, ChainKeyAt]
  sym_open_inv as ⟨hckBnd⟩
  have hsp160 : ptsToUninit (spF + 160#64) 32 =
      (ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 31) (by decide)
  sep_rw [Entails.of_eq hsp160]
  have hrL : rL = { rL with
      sp := spF, x29 := spF + 384#64, x19 := 1#64,
      x21 := ckPtr, x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases rL; dsimp only at *; rw [hsp, hfp, hx19, hx21, hx23, hx26, hx27]
  rw [hrL]
  sym_steps to 0x378
  have hfp_sub : (spF + 384#64) - 128#64 = spF + 256#64 := by bv_omega
  have hkey32 : (keyToBytes32 ckCur.key).length = 32 := by simp [keyToBytes32]
  rw [hfp_sub, show BitVec.truncate 8 (1#64 : BitVec 64) = 0x01#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
        BitVec.ofNat 64 (keyToBytes32 ckCur.key).length by rw [hkey32]; rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  have hh1_p1 : (spF + 256#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hh1_p2 : ckPtr.toNat + (keyToBytes32 ckCur.key).length ≤ 2 ^ 64 := by
    simp [keyToBytes32]; omega
  have hh1_p3 : (keyToBytes32 ckCur.key).length < 2 ^ 60 := by simp [keyToBytes32]
  have hh1_p4 : (spF + 160#64).toNat + ([0x01#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp; bv_omega
  have hh1_p5 : ([0x01#8] : List (BitVec 8)).length < 2 ^ 59 := by decide
  sym_call (hhmacIn (spF + 256#64) ckPtr (spF + 160#64) .full .full (keyToBytes32 ckCur.key) [0x01#8])
  have hs1 := simdCsEq_step (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
  refine forget_sp160_1_to_32 spF 0x01#8 (by sep_frame; exact Entails.rfl) ?_
  sym_call hshim
  have hs2 := simdCsEq_step hs1 ‹CalleeSavedPreserved _ _›
  sym_steps to 0x388
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  sym_call hallocSeed32
  have hs3 := simdCsEq_step hs2 ‹CalleeSavedPreserved _ _›
  sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom
    simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let seedBuf := rb_ret.x0
    refine reaches_strip_alloc_pure (o := seedBuf) (n := 32) (by sep_frame; exact Entails.rfl)
      fun hseedNe _ hseedBnd => ?_
    set chCur : ReceiverChain := { ch0 with messageKeys := mksCur }
    set rcsCur : List ReceiverChain := rcs0.set ci chCur
    have hrcs_len : rcsCur.length = rcs0.length := List.length_set
    sep_rw [chainSplitAtCi_borrow block rcBuf rcs0 ci ch0 mkCap mksCur hci_lt helem104]
    have hseed32 : (hmacWith F (keyToBytes32 ckCur.key) [0x01#8]).length = 32 :=
      hmacWith_length F (keyToBytes32 ckCur.key) [0x01#8]
    sym_steps to 0x3ac
    rw [leBytes128_pair_of_len32 hseed32]
    refine reaches_forget_ptsTo (spF + 256#64) 32 (by sep_frame; exact Entails.rfl) hseed32 ?_
    have hf_p1 : 104 * rcsCur.length < 2 ^ 63 := by rw [hrcs_len]; exact hrc104_63
    have hf_p2 : rcsCur.length = 0 ∨ rcBuf.toNat + 104 * rcsCur.length ≤ 2 ^ 64 := by
      right; rw [hrcs_len]; exact hrcBnd
    have hcall_find : AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
        (findReceiverChainIndexSpec block rcBuf theirEkPtr halfDq dqEk rcsCur theirEk) :=
      hfindIdx rcBuf halfDq rcsCur
    rw [← hrcs_len]
    sym_call hcall_find
    rw [hrcs_len]
    have hs4 := simdCsEq_after_call hs3 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hret_find⟩
    have hcur_find : rcsCur.findIdx? (fun c => c.senderRatchetKey == theirEk) = some ci := by
      have hg : List.findIdx?.go (fun c : ReceiverChain => c.senderRatchetKey == theirEk)
          (rcs0.set ci chCur) 0 =
        List.findIdx?.go (fun c : ReceiverChain => c.senderRatchetKey == theirEk) rcs0 0 :=
        findIdx?_go_set_of_eq _ rcs0 ci 0 chCur ⟨ch0, hch0, rfl⟩
      exact hg.trans hci_find
    rw [hcur_find] at hret_find
    obtain ⟨hx0_1, hx1_ci⟩ := hret_find
    have hwand_back :
        (ProtoChainSliceOwn block rcBuf halfDq (rcsCur.map .ofReceiverChain) ∗
          (ProtoChainSliceOwn block rcBuf halfDq (rcsCur.map .ofReceiverChain) -∗
            ChainSplitAtCi block rcBuf rcs0 ci ch0 mkCap mksCur)) ⊢
        ChainSplitAtCi block rcBuf rcs0 ci ch0 mkCap mksCur :=
      sepImp_mp_symm _ _
    sep_rw [hwand_back]
    sym_steps to 0x3b4
    sym_branch hne1
    · exfalso; rw [hx0_1] at hne1; simp at hne1
    · sym_steps to 0x3bc
      sym_branch hhs
      · exfalso
        rw [hx1_ci] at hhs
        have hlen_lt : rcs0.length < 2 ^ 63 := by omega
        simp only [decide_eq_true_eq] at hhs; bv_omega
      · sym_steps to 0x3cc
        sym_bind_regs r3cc
        have hx25_3cc : r3cc.x25 = elemPtr := by
          dsimp only [r3cc, elemPtr]
          rw [hx1_ci]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          change (ci % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ci) % 2 ^ 64
          omega
        have hw28_3cc : r3cc.x28.truncate 32 = (ckCur.messageKeys F).counter := hw28
        dsimp only [ChainSplitAtCi]
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (hprependTrim r3cc seedBuf hseed32 hseedNe hseedBnd
            rfl rfl rfl rfl hx25_3cc rfl hw28_3cc (simdCsEq_v8_15 hs4)) ?_
        sym_open_inv as ⟨r4a4, mkCap', pa2, sa2, h4_sp, h4_fp, h4_19, h4_21, h4_22, h4_23, h4_27, hs5, hpost⟩
        have hx21_4 : r4a4.x21 = ckPtr := h4_21
        have hx22_4 : r4a4.x22 = theirEkPtr := h4_22
        have hx23_4 : r4a4.x23 = rsPtr := h4_23
        clear h4_21 h4_22 h4_23 hx25_3cc hw28_3cc r3cc
        have hpack_split :
            (ProtoChainSliceOwn block rcBuf .full ((rcs0.map .ofReceiverChain).take ci) ∗
              RustVecU8Own block elemPtr .full ch0.senderRatchetKey.serialize ∗
              RustVecU8Own block (elemPtr + 24#64) .full [] ∗
              VecProtoMessageKeyCapOwn block (elemPtr + 48#64) .full mkCap'
                (((ckCur.messageKeys F :: mksCur).take maxMessageKeys).map .ofGenerator) ∗
              OptProtoChainKeyOwn block (elemPtr + 72#64) .full (ch0.chainKey.map .ofChainKey) ∗
              ProtoChainSliceOwn block (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))) .full
                ((rcs0.map .ofReceiverChain).drop (ci + 1))) ⊢
            ChainSplitAtCi block rcBuf rcs0 ci ch0 mkCap'
              ((ckCur.messageKeys F :: mksCur).take maxMessageKeys) := Entails.rfl
        sep_rw [hpack_split]
        sep_rw [Entails.of_eq hsp160]
        have hr4 : r4a4 = { r4a4 with
            sp := spF, x29 := spF + 384#64, x19 := 1#64,
            x21 := ckPtr, x22 := theirEkPtr, x23 := rsPtr, x27 := spF + 256#64 } := by
          cases r4a4; dsimp only at *; rw [h4_sp, h4_fp, h4_19, hx21_4, hx22_4, hx23_4, h4_27]
        rw [hr4]
        sym_steps to 0x4c0
        rw [hfp_sub, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) =
            0x02#8 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
              BitVec.ofNat 64 (keyToBytes32 ckCur.key).length by rw [hkey32]; rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
        have hh2_p4 : (spF + 160#64).toNat + ([0x02#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
          simp; bv_omega
        have hh2_p5 : ([0x02#8] : List (BitVec 8)).length < 2 ^ 59 := by decide
        sym_call (hhmacOut pa2 sa2 (spF + 256#64) ckPtr (spF + 160#64) .full .full
          (keyToBytes32 ckCur.key) [0x02#8])
        have hs6 := simdCsEq_step (simdCsEq_v8_15 hs5) ‹CalleeSavedPreserved _ _›
        refine forget_sp160_1_to_32 spF 0x02#8 (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x4cc
        sym_branch hovf
        · exfalso
          apply hidx_ne
          revert hovf
          simp only [beq_iff_eq]
          intro h
          change ckCur.index = 0xffffffff#32
          bv_omega
        · have hnext32 : (hmacWith F (keyToBytes32 ckCur.key) [0x02#8]).length = 32 :=
            hmacWith_length F (keyToBytes32 ckCur.key) [0x02#8]
          refine reaches_forget_ptsTo ckPtr 32 (by sep_frame; exact Entails.rfl)
            (by simp [keyToBytes32]) ?_
          refine reaches_forget_ptsTo (ckPtr + 0x20#64) 4 (by sep_frame; exact Entails.rfl)
            (by simp) ?_
          sym_steps to 0x4f0
          rw [leBytes128_pair_of_len32 hnext32]
          refine reaches_forget_ptsTo (spF + 160#64) 32 (by sep_frame; exact Entails.rfl)
            hnext32 ?_
          refine reaches_forget_ptsTo (spF + 256#64) 32 (by sep_frame; exact Entails.rfl)
            hnext32 ?_
          have hpack_ck_next :
              (ptsTo ckPtr .full (hmacWith F (keyToBytes32 ckCur.key) [0x02#8]) ∗
                ptsTo (ckPtr + 0x20#64) .full (leBytes32 (ckCur.index + BitVec.truncate 32 1#64))) ⊢
              ChainKeyAt ckPtr .full (step1 F ckCur) := by
            dsimp only [ChainKeyAt, step1, chainHmac]
            change (ptsTo ckPtr .full (hmacWith F (keyToBytes32 ckCur.key) [chainKeySeed]) ∗
              ptsToU32 (ckPtr + 0x20#64) .full (ckCur.index + 1)) ⊢ _
            rw [keyToBytes32_bytesToKey32_of_len32 (hmacWith_length F (keyToBytes32 ckCur.key) [chainKeySeed])]
            exact pure_sepConj_intro_left hckBnd Entails.rfl
          sep_rw [hpack_ck_next]
          sym_bind_regs r4f0
          have hw28_out : r4f0.x28.truncate 32 = (step1 F ckCur).index :=
            trunc32_zext64_add1 ckCur.index
          have hregs_out : StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr (step1 F ckCur).index r4f0 :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw28_out, simdCsEq_v8_15 hs6⟩
          sym_branch hlo
          · cases rem with
            | zero => exact False.elim (lo_false_of_add_one hrem hlo)
            | succ r =>
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              refine reaches_at_here ?_
              refine Entails.trans ?_ (sepExists_intro _ r4f0)
              refine Entails.trans ?_ (sepExists_intro _ mkCap')
              refine Entails.trans ?_ (sepExists_intro _ pa2)
              refine Entails.trans ?_ (sepExists_intro _ sa2)
              rw [pure_eq_emp ⟨hregs_out, hpost⟩, emp_sepConj]
              dsimp only [StepIterStateGen]
              sep_frame
          · cases rem with
            | zero =>
              simp only [↓reduceIte]
              sym_steps to 0x50c
              sym_bind_regs r50c
              have hregs_50c : StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr (step1 F ckCur).index r50c :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw28_out, simdCsEq_v8_15 hs6⟩
              refine reaches_at_here ?_
              refine Entails.trans ?_ (sepExists_intro _ r50c)
              refine Entails.trans ?_ (sepExists_intro _ mkCap')
              refine Entails.trans ?_ (sepExists_intro _ pa2)
              refine Entails.trans ?_ (sepExists_intro _ sa2)
              rw [pure_eq_emp ⟨hregs_50c, hpost⟩, emp_sepConj]
              dsimp only [StepIterStateGen]
              sep_frame
            | succ r => exact False.elim (lo_true_of_add_succ_succ hrem hlo)

/-- Generic multi-step `advance_chain` loop induction (`+0x360 .. +0x50c`), unifying
`DoubleRatchet2i` and `PoolAllocRatchet2a`. -/
theorem advance_chain_iter_gen_360 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (heapAt : Nat → Nat → Nat → SepProp)
    (Pre : Nat → Nat → Nat → Nat → Prop)
    (StepPost : Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    (LoopPost : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    (F : ShaCompress) (rb0 : MachineRegs) (spF rsPtr rcBuf theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rcs0 : List ReceiverChain) (theirEk : PublicKey)
    (ch0 : ReceiverChain) (counter : BitVec 32) (ci stackRem : Nat)
    (hbase : ∀ mkCap pa sa mkCap' pa' sa', Pre 0 mkCap pa sa →
      StepPost mkCap pa sa mkCap' pa' sa' → LoopPost 0 mkCap pa sa mkCap' pa' sa')
    (hnext : ∀ r mkCap pa sa mkCap1 pa1 sa1, Pre (r + 1) mkCap pa sa →
      StepPost mkCap pa sa mkCap1 pa1 sa1 → Pre r mkCap1 pa1 sa1)
    (htrans : ∀ r mkCap pa sa mkCap1 pa1 sa1 mkCap2 pa2 sa2, Pre (r + 1) mkCap pa sa →
      StepPost mkCap pa sa mkCap1 pa1 sa1 → LoopPost r mkCap1 pa1 sa1 mkCap2 pa2 sa2 →
      LoopPost (r + 1) mkCap pa sa mkCap2 pa2 sa2)
    (hstep : ∀ (rem : Nat) (rL : MachineRegs) (ckCur : ChainKey) (mkCap : Nat)
      (mksCur : List MessageKeyGenerator) (pa sa : Nat),
      mksCur.length ≤ maxMessageKeys → ckCur.index.toNat + (rem + 1) = counter.toNat →
      Pre rem mkCap pa sa → StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ckCur.index rL →
      ReachesAt onExit
        (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
        (if rem = 0 then pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64
         else pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
        (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
          StepIterStateGen block (heapAt (rem + 1) pa sa) spF rsPtr rcBuf theirEkPtr ckPtr dqEk
            rcs0 theirEk ch0 ckCur counter ci mkCap mksCur)
        (∃ₛ rOut : MachineRegs, ∃ₛ mkCap' pa' sa' : Nat,
          ⌜StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr (step1 F ckCur).index rOut ∧
            StepPost mkCap pa sa mkCap' pa' sa'⌝ ∗
          regsOwn rOut ∗ StackBelow spF stackRem ∗
          StepIterStateGen block (heapAt rem pa' sa') spF rsPtr rcBuf theirEkPtr ckPtr dqEk
            rcs0 theirEk ch0 (step1 F ckCur) counter ci mkCap'
            ((ckCur.messageKeys F :: mksCur).take maxMessageKeys))) :
    ∀ (rem : Nat) (rL : MachineRegs) (ckCur : ChainKey) (mkCap : Nat)
      (mksCur : List MessageKeyGenerator) (pa sa : Nat),
      mksCur.length ≤ maxMessageKeys → ckCur.index.toNat + (rem + 1) = counter.toNat →
      Pre rem mkCap pa sa → StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ckCur.index rL →
      ReachesAt onExit
        (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
        (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
        (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
          StepIterStateGen block (heapAt (rem + 1) pa sa) spF rsPtr rcBuf theirEkPtr ckPtr dqEk
            rcs0 theirEk ch0 ckCur counter ci mkCap mksCur)
        (∃ₛ rOut : MachineRegs, ∃ₛ mkCap' pa' sa' : Nat,
          ⌜StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr (chainStepN F (rem + 1) ckCur).index rOut ∧
            LoopPost rem mkCap pa sa mkCap' pa' sa'⌝ ∗
          regsOwn rOut ∗ StackBelow spF stackRem ∗
          StepIterStateGen block (heapAt 0 pa' sa') spF rsPtr rcBuf theirEkPtr ckPtr dqEk
            rcs0 theirEk ch0 (chainStepN F (rem + 1) ckCur) counter ci mkCap'
            ((skippedKeys F (rem + 1) ckCur ++ mksCur).take maxMessageKeys))
  | 0, rL, ckCur, mkCap, mksCur, pa, sa, hmks, hrem, hpre, hregs => by
    have hs := hstep 0 rL ckCur mkCap mksCur pa sa hmks hrem hpre hregs
    simp only [↓reduceIte] at hs
    refine Reaches.mono_post ?_ hs
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun rOut => sepExists_mono fun mkCap' =>
      sepExists_mono fun pa' => sepExists_mono fun sa' => ?_)
    refine pure_sepConj_elim_left fun ⟨hr, hsp⟩ => ?_
    exact pure_sepConj_intro_left ⟨hr, hbase mkCap pa sa mkCap' pa' sa' hpre hsp⟩ Entails.rfl
  | r + 1, rL, ckCur, mkCap, mksCur, pa, sa, hmks, hrem, hpre, hregs => by
    unfold ReachesAt
    have hstep1 := hstep (r + 1) rL ckCur mkCap mksCur pa sa hmks hrem hpre hregs
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hstep1
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hstep1 ?_
    sym_open_inv as ⟨r1, mkCap1, pa1, sa1, hregs1, hsp1⟩
    have hmks1 : ((ckCur.messageKeys F :: mksCur).take maxMessageKeys).length ≤ maxMessageKeys :=
      List.length_take_le _ _
    have hrem1 : (step1 F ckCur).index.toNat + (r + 1) = counter.toNat :=
      step1_index_toNat_add F ckCur counter (r + 1) hrem
    have hih := advance_chain_iter_gen_360 block heapAt Pre StepPost LoopPost F rb0 spF rsPtr rcBuf
      theirEkPtr ckPtr dqEk rcs0 theirEk ch0 counter ci stackRem hbase hnext htrans hstep
      r r1 (step1 F ckCur) mkCap1 ((ckCur.messageKeys F :: mksCur).take maxMessageKeys) pa1 sa1
      hmks1 hrem1 (hnext r mkCap pa sa mkCap1 pa1 sa1 hpre hsp1) hregs1
    refine Reaches.mono_pre (by sep_frame) (Reaches.mono_post ?_ hih)
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun rOut => sepExists_mono fun mkCap2 =>
      sepExists_mono fun pa2 => sepExists_mono fun sa2 => ?_)
    rw [skippedKeys_step_take F (r + 1) ckCur mksCur]
    have hstep_eq : chainStepN F (r + 1) (step1 F ckCur) = chainStepN F (r + 1 + 1) ckCur := rfl
    rw [hstep_eq]
    refine pure_sepConj_elim_left fun ⟨hregs2, hlp2⟩ => ?_
    exact pure_sepConj_intro_left ⟨hregs2, htrans r mkCap pa sa mkCap1 pa1 sa1 mkCap2 pa2 sa2 hpre hsp1 hlp2⟩ Entails.rfl

/-- Generic `some ci` branch of `advance_chain_loop_360` unpacking/repacking `RatchetStateOwn`
around an arbitrary loop runner `hrun`. -/
theorem advance_chain_loop_some_gen_360 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (heapIn : SepProp)
    (heapOut : Nat → Nat → SepProp) (OutPred : Nat → Nat → Prop)
    (F : ShaCompress) (rb0 rL : MachineRegs) (spF rsPtr theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (ci stackRem : Nat)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hlt : ck.index < counter) (hchains : ChainsOk rs)
    (hci_opt : rs.findReceiverChainIndex theirEk = some ci)
    (hrun : ∀ (ch0 : ReceiverChain) (rcBuf : BitVec 64) (mkCap0 : Nat),
      rs.receiverChains[ci]? = some ch0 → ch0.messageKeys.length ≤ maxMessageKeys →
      104 * rs.receiverChains.length < 2 ^ 63 → rcBuf.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 →
      ReachesAt onExit
        (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
        (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
        (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
          StepIterStateGen block heapIn spF rsPtr rcBuf theirEkPtr ckPtr dqEk
            rs.receiverChains theirEk ch0 ck counter ci mkCap0 ch0.messageKeys)
        (∃ₛ r50c : MachineRegs, ∃ₛ mkCapF pa1 sa1 : Nat,
          ⌜StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr
              (chainStepN F (counter - ck.index).toNat ck).index r50c ∧ OutPred pa1 sa1⌝ ∗
          regsOwn r50c ∗ StackBelow spF stackRem ∗
          StepIterStateGen block (heapOut pa1 sa1) spF rsPtr rcBuf theirEkPtr ckPtr dqEk
            rs.receiverChains theirEk ch0 (chainStepN F (counter - ck.index).toNat ck) counter ci mkCapF
            ((skippedKeys F (counter - ck.index).toNat ck ++ ch0.messageKeys).take maxMessageKeys)))
    (hcont : ∀ (ch0 : ReceiverChain) (r50c : MachineRegs) (pa1 sa1 : Nat),
      rs.receiverChains[ci]? = some ch0 →
      StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr counter r50c →
      OutPred pa1 sa1 →
      Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
        (ctx ∗ regsOwn r50c ∗ StackBelow spF stackRem ∗
          ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
          ptsToU32 (spF + 124#64) .full counter ∗
          ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
          RatchetStateOwn block rsPtr .full
            { rs with
              receiverChains := rs.receiverChains.set ci
                { ch0 with
                  messageKeys := (skippedKeys F (counter - ck.index).toNat ck ++ ch0.messageKeys).take maxMessageKeys } } ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗
          ChainKeyAt ckPtr .full (chainStepN F (counter - ck.index).toNat ck) ∗
          heapOut pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
      (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU32 (spF + 124#64) .full counter ∗
        ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
        RatchetStateOwn block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        ChainKeyAt ckPtr .full ck ∗ heapIn ∗ Frame) post := by
  set jump := (counter - ck.index).toNat
  have hle : ck.index ≤ counter := BitVec.le_of_lt hlt
  have hci_lt : ci < rs.receiverChains.length := findIdx_lt_length hci_opt
  obtain ⟨ch0, hch0⟩ : ∃ ch0, rs.receiverChains[ci]? = some ch0 :=
    Option.isSome_iff_exists.mp (by simp [hci_lt])
  have hmks2000 : ch0.messageKeys.length ≤ maxMessageKeys :=
    (hchains ch0 (mem_of_getElem?_some rs.receiverChains ci ch0 hch0)).1
  dsimp only [RatchetStateOwn, VecProtoChainOwn]
  sym_open_inv as ⟨padRs, rcCap, rcBuf, hrs176, hpadRs, hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩
  rw [List.length_map] at hrcLe ⊢
  have hrcCap_ne0 : ¬ rcCap = 0 := by omega
  simp only [hrcCap_ne0, ↓reduceIte]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rs.receiverChains.length))]
  have hmap_ch0 : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[ci]? =
      some (.ofReceiverChain ch0) := by simp [hch0]
  sep_rw [Entails.of_eq (protoChainSliceOwn_split block .full
    (rs.receiverChains.map ProtoChainData.ofReceiverChain) rcBuf ci (.ofReceiverChain ch0) hmap_ch0)]
  dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]; sym_open_inv as ⟨helem104⟩
  sep_rw [Entails.of_eq (vecProtoMessageKeyOwn_eq_exists_cap block
    ((rcBuf + BitVec.ofNat 64 (104 * ci)) + 48#64) .full (ch0.messageKeys.map .ofGenerator))]
  sym_open_inv as ⟨mkCap0⟩
  have hpack_init :
      (ProtoChainSliceOwn block rcBuf .full ((rs.receiverChains.map ProtoChainData.ofReceiverChain).take ci) ∗
        RustVecU8Own block (rcBuf + BitVec.ofNat 64 (104 * ci)) .full ch0.senderRatchetKey.serialize ∗
        RustVecU8Own block ((rcBuf + BitVec.ofNat 64 (104 * ci)) + 24#64) .full [] ∗
        VecProtoMessageKeyCapOwn block ((rcBuf + BitVec.ofNat 64 (104 * ci)) + 48#64) .full mkCap0
          (ch0.messageKeys.map .ofGenerator) ∗
        OptProtoChainKeyOwn block ((rcBuf + BitVec.ofNat 64 (104 * ci)) + 72#64) .full
          (ch0.chainKey.map .ofChainKey) ∗
        ProtoChainSliceOwn block (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))) .full
          ((rs.receiverChains.map ProtoChainData.ofReceiverChain).drop (ci + 1))) ⊢
      ChainSplitAtCi block rcBuf rs.receiverChains ci ch0 mkCap0 ch0.messageKeys := Entails.rfl
  sep_rw [hpack_init]
  have hpack_state_init :
      (ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU32 (spF + 124#64) .full counter ∗ ptsToUninit (spF + 160#64) 32 ∗
        ptsToUninit (spF + 256#64) 32 ∗
        ptsTo (rsPtr + 8#64) .full (leBytes64 rcBuf ++ leBytes64 (BitVec.ofNat 64 rs.receiverChains.length)) ∗
        ChainSplitAtCi block rcBuf rs.receiverChains ci ch0 mkCap0 ch0.messageKeys ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr .full ck ∗ heapIn) ⊢
      StepIterStateGen block heapIn spF rsPtr rcBuf theirEkPtr ckPtr dqEk rs.receiverChains theirEk
        ch0 ck counter ci mkCap0 ch0.messageKeys := Entails.rfl
  sep_rw [hpack_state_init]
  have hiter := hrun ch0 rcBuf mkCap0 hch0 hmks2000
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 104 hrcLe) hrc104_63)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 104 hrcLe) _) hrcBnd)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hiter ?_
  sym_open_inv as ⟨r50c, mkCapF, pa1, sa1, hregsF, hout⟩
  have hidxF : (chainStepN F jump ck).index = counter :=
    chainStepN_index_eq F jump ck counter (index_toNat_add_sub_eq ck counter hle)
  rw [hidxF] at hregsF
  dsimp only [StepIterStateGen]
  sep_rw [chainSplitAtCi_to_slice block rcBuf rs.receiverChains ci ch0 mkCapF
    ((skippedKeys F jump ck ++ ch0.messageKeys).take maxMessageKeys) hci_lt helem104]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rs.receiverChains.length)).symm]
  set rsMid : RatchetState :=
    { rs with receiverChains := (rs.receiverChains.set ci
        { ch0 with messageKeys := (skippedKeys F jump ck ++ ch0.messageKeys).take maxMessageKeys }) }
  have hpack_rs := pack_ratchetState_full block rsPtr rsMid padRs rcCap rcBuf
    hrs176 hpadRs hrs24 (by dsimp only [rsMid]; rw [List.length_set]; exact hrcLe)
    hrc63 hrc104_63 hrcNz hrcAl hrcBnd
  dsimp only [rsMid] at hpack_rs; rw [List.length_set] at hpack_rs
  simp only [hrcCap_ne0, ↓reduceIte] at hpack_rs; sep_rw [hpack_rs]
  exact Reaches.mono_pre (by sep_frame) (hcont ch0 r50c pa1 sa1 hch0 hregsF hout)

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2h
