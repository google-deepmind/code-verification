/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `Natural/Bug22` `RatchetState::consume_message_key` Proof (`Bug22ConsumeMk`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`RatchetState::consume_message_key` (`bug22ConsumeMkAtom`) under `Natural/Bug22`
when `counter = ck.index` and `theirEk` is present in `rs.receiverChains`.

The bug fails to advance the receiver `ChainKey` after deriving message keys,
writing the unchanged `ck` back into `receiverChains[idx].chainKey`. Zero
`Protocol*Ctx` or `ProtocolPlacementCore` dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp emp ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsToUninit_add ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right sepExists
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (messageKeySeed)
open CryptoGames.LibsignalSession (
  ChainKey MessageKeyGenerator MessageType PublicKey RatchetState ReceiverChain
  ShaCompress SignalProtocolError
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt OptProtoChainKeyOwn OptSenderChainAt ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn PublicKeyAt RatchetStateOwn RustVecU8Own
  VecProtoChainOwn VecProtoMessageKeyOwn messageTypeByte vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ConsumeMessageKeyResultOwn FindIdxRetRegs findIdx_lt_length
  findReceiverChainIndexSpec protoChainSliceOwn_split
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  pack_ratchetState_full protoChainSliceOwn_set ratchetConsumeMkPhysNeed
  ratchetConsumeMkSlotsNeed ratchetConsumeMkStackNeed
  vecProtoChain_payload_split
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (slt_one_eq_true_iff)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp (
  bug22ConsumeMkAtom bug22ConsumeMkHints bug22ConsumeMkIR
  bug22ConsumeMkMachCFG bug22ConsumeMk_all64 bug22ConsumeMk_decompiled
  bug22ConsumeMk_ir_0 bug22ConsumeMk_ir_11 bug22ConsumeMk_ir_16
  bug22ConsumeMk_ir_19 bug22ConsumeMk_ir_42 bug22ConsumeMk_ir_44
  bug22ConsumeMk_ir_45 bug22ConsumeMk_ir_46 bug22ConsumeMk_ir_47
  bug22ConsumeMk_ir_48 bug22ConsumeMk_ir_49 bug22ConsumeMk_ir_50
  bug22ConsumeMk_ir_62
)
open VDec.IR (CalleeEnv IRFnOkAllocaBounds IRReaches Val allocasUninit)
open VDec.Lift (
  OnlyArgsRetsSret abiCallSpec abiCallSpecSret abiEntryLocsSret abiRetRegs
  allBlockIn64_withMaxCalleeStack calleeAbiEnv_ofList calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEntryOk_data calleeEnvOfList
  checkFnDecompiled_withMaxCalleeStack
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- Parameterized `RatchetState::consume_message_key` `AbiSpec` over any
evaluator `eval`. -/
def ratchetConsumeMessageKeySpecOf
    (eval : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState →
      Except SignalProtocolError MessageKeyGenerator × RatchetState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
    (dqEk dqCk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let (res, rs') := eval theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn block sretPtr .full
        (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn block rsPtr .full rs' ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗
      ptsTo addrStrPtr dqAddr addrStr ∗
      heap pa sa

#derive_abi_frames ratchetConsumeMessageKeySpecOf

/-- Pure `Natural/Bug22` `consume_message_key` evaluator: on `counter = ck.index`
and matching receiver chain, derives `ck.messageKeys F` but persists unchanged
`ck` instead of `ck.next`. -/
def bug22ConsumeMkEval (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (rs : RatchetState) :
    Except SignalProtocolError MessageKeyGenerator × RatchetState :=
  if counter = ck.index then
    match rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | some idx =>
      match rs.receiverChains[idx]? with
      | some rc =>
        (.ok (ck.messageKeys F),
         { rs with receiverChains :=
             rs.receiverChains.set idx { rc with chainKey := some ck } })
      | none => RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    | none => RatchetState.consumeMessageKey F theirEk ck counter msgType rs
  else RatchetState.consumeMessageKey F theirEk ck counter msgType rs

/-! ## 1. Pure Helpers & Callee Environment -/

private theorem b22_ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    rw [List.take_of_length_le (by simp [h32])]
  have h3 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16)
    (bs2 := bs.drop 16) (by simp [h32])
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at h3
  rw [h1, h2, ← h3]

private theorem b22_packArgsAux_len :
    ∀ (n : Nat) (r : MachineRegs) (i : Nat) (vs : List Val) (rb : MachineRegs),
      VDec.Lift.packArgsAux r i n vs = some rb → vs.length = n
  | 0, _, _, [], _, _ => rfl
  | 0, _, _, _ :: _, _, h => by simp [VDec.Lift.packArgsAux] at h
  | n + 1, _, _, [], _, h => by simp [VDec.Lift.packArgsAux] at h
  | n + 1, _, _, v :: vs, _, h => by
    cases v <;> simp only [VDec.Lift.packArgsAux] at h
    · cases h
    · exact congrArg Nat.succ (b22_packArgsAux_len n _ _ vs _ h)
    · cases h
    · cases h

private theorem b22_irFnOkAllocaBounds_abiSret7 {fn : VDec.IR.IRFn}
    {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6,
      VDec.IR.AllocaBaseBoundsOk fn.allocas ab →
      IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPostSret s
          [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5,
           .i64 a6] 0 rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry
        [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5,
         .i64 a6]
        (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4,
                 x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => VDec.Lift.abiCallPostSret s
              [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5,
               .i64 a6] 0 rv ∗ allocasUninit ab [] 0
          | _ => VDec.Lift.abiCallPostSret s
              [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5,
               .i64 a6] 0)) :
    IRFnOkAllocaBounds fn callees (abiCallSpecSret 7 0 s) := by
  intro ab args hab
  cases hpack : VDec.Lift.packArgsSret 7 args with
  | none =>
    dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret]; rw [hpack]
    exact IRReaches.pure_left False.elim
  | some rb =>
    rcases args with _ | ⟨v8, rest⟩
    · simp [VDec.Lift.packArgsSret] at hpack
    · cases v8 <;> try (simp [VDec.Lift.packArgsSret] at hpack)
      have hlen : rest.length = 7 := b22_packArgsAux_len 7 _ 0 rest rb hpack
      rcases rest with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5,
        _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals try simp at hlen
      cases v0 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v1 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v2 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v3 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v4 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v5 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v6 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      exact h ab _ _ _ _ _ _ _ _ hab

private def b22Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl bug22ConsumeMkMachCFG.symSigs [
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr size pa sa,
      s = abiCallSpec 3 0
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun _ => False,
    fun s => ∃ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      s = abiCallSpec 3 2
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk),
    fun _ => False,
    fun s => ∃ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      s = abiCallSpec 5 1
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData
          key data)
  ]

private theorem b22_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (panicStack : Nat)
    (hnoVen : ∀ off, pl.veneerAt bug22ConsumeMkAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk))
    (hhmac : ∀ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit
        (pl.atomAddr
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData
          key data)) :
    VDec.Lift.CalleeAbiEnv onExit bug22ConsumeMkAtom pl ctx
      (ratchetConsumeMkStackNeed m panicStack - 480)
      bug22ConsumeMkMachCFG.symSigs (b22Callees F m)
      bug22ConsumeMkMachCFG.sretSyms := by
  have halloc_stk : m.mallocStackNeed ≤
      ratchetConsumeMkStackNeed m panicStack - 480 := by
    unfold ratchetConsumeMkStackNeed; simp only [Nat.max_def]
    repeat (split <;> try omega)
  have hfree_stk : m.freeStackNeed ≤
      ratchetConsumeMkStackNeed m panicStack - 480 := by
    unfold ratchetConsumeMkStackNeed; simp only [Nat.max_def]
    repeat (split <;> try omega)
  have h5120_stk : 5120 ≤ ratchetConsumeMkStackNeed m panicStack - 480 := by
    unfold ratchetConsumeMkStackNeed; simp only [Nat.max_def]
    repeat (split <;> try omega)
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, halloc_stk, halloc pa sa⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, size, pa, sa, hs⟩ =>
        ⟨freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, hfree_stk, hdealloc ptr size pa sa⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [rustNoAllocShimSpec]; omega, hshim⟩
  | 3 => cases h; exact calleeEntryOk_data
  | 4 => cases h; exact calleeEntryOk_data
  | 5 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨bufPtr, theirEkPtr, dqRs, dqEk, rcs, theirEk, hs⟩ =>
        ⟨findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [findReceiverChainIndexSpec]; omega,
          hfind bufPtr theirEkPtr dqRs dqEk rcs theirEk⟩
  | 6 => cases h; exact calleeEntryOk_data
  | 7 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, sretPtr, keyPtr, dataPtr, dqKey, dqData, key, data, hs⟩ =>
        ⟨hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData
            key data,
          hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [hmacSha256Spec]; omega,
          hhmac pa sa sretPtr keyPtr dataPtr dqKey dqData key data⟩

/-! ## 2. Main `Natural/Bug22` `consume_message_key` Theorem (`0-sorry`) -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem bug22_consume_message_key_eq_idx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl) (panicStack : Nat)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
    (dqEk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (addrStr : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcounterEq : counter = ck.index)
    (hfound : ∃ idx,
      rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
        some idx)
    (hcode : ctx ⊢ CodeAtomLoaded bug22ConsumeMkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug22ConsumeMkAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk))
    (hhmac : ∀ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit
        (pl.atomAddr
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData
          key data)) :
    AbiCallOk onExit (pl.atomAddr bug22ConsumeMkAtom.id) ctx
      (ratchetConsumeMessageKeySpecOf (bug22ConsumeMkEval F) m.Heap m.Block
        sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr
        rs theirEk ck counter msgType addrStr physAvail slotsAvail
        (ratchetConsumeMkPhysNeed rs ck counter)
        (ratchetConsumeMkSlotsNeed rs ck counter)
        (ratchetConsumeMkStackNeed m panicStack)) := by
  subst hcounterEq
  obtain ⟨idx, hidx⟩ := hfound
  have hidxLt : idx < rs.receiverChains.length := findIdx_lt_length hidx
  have hrcGet : ∃ rc, rs.receiverChains[idx]? = some rc :=
    ⟨rs.receiverChains[idx]'hidxLt, List.getElem?_eq_getElem hidxLt⟩
  obtain ⟨rc, hrc⟩ := hrcGet
  set mcs := ratchetConsumeMkStackNeed m panicStack - 480
  have hmcs_eq : ratchetConsumeMkStackNeed m panicStack = 480 + mcs := by
    dsimp only [mcs]; unfold ratchetConsumeMkStackNeed; omega
  have hspec_only : OnlyArgsRetsSret 7 0
      (ratchetConsumeMessageKeySpecOf (bug22ConsumeMkEval F) m.Heap m.Block
        sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr
        rs theirEk ck ck.index msgType addrStr physAvail slotsAvail
        (ratchetConsumeMkPhysNeed rs ck ck.index)
        (ratchetConsumeMkSlotsNeed rs ck ck.index)
        (ratchetConsumeMkStackNeed m panicStack)) :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    bug22ConsumeMkAtom bug22ConsumeMkMachCFG bug22ConsumeMkHints
    bug22ConsumeMkIR (b22Callees F m) _ 7 0 mcs
    hcode bug22ConsumeMk_decompiled bug22ConsumeMk_all64 rfl rfl rfl
    (hstack := hmcs_eq) hspec_only
    (b22_callees_ok F m panicStack hnoVen halloc hdealloc hshim hfind hhmac)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero
      _ _ (by decide))
  refine b22_irFnOkAllocaBounds_abiSret7 ?_
  intro ab sret a0 a1 a2 a3 a4 a5 a6 hab
  have hab0_bd : (ab 0).toNat + 380 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 380 (by simp [bug22ConsumeMkIR])).2 (by decide)
  rw [show allocasUninit ab bug22ConsumeMkIR.allocas 0 =
    ptsToUninit (ab 0) 380 ∗ emp from rfl]
  dsimp only [ratchetConsumeMessageKeySpecOf]
  ir_pure_left ⟨hsret, ha0, ha1, ha2, ha3, ha4, ha5, ha6, hsretAl, hsret88,
    haddr63, haddrBd, hphys, hslots⟩
  subst sret a0 a1 a2 a5 a6
  have hphys2 : 2 * mallocPhysCost 32 ≤ physAvail := by
    unfold ratchetConsumeMkPhysNeed at hphys
    simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
      BitVec.toNat_zero, Nat.not_lt_zero] at hphys
    omega
  have hslots2 : 2 * mallocSlotsCost 32 ≤ slotsAvail := by
    unfold ratchetConsumeMkSlotsNeed at hslots
    simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
      BitVec.toNat_zero, Nat.not_lt_zero] at hslots
    omega
  have hphys_post : physAvail - ratchetConsumeMkPhysNeed rs ck ck.index ≤
      physAvail - mallocPhysCost 32 - mallocPhysCost 32 := by
    unfold ratchetConsumeMkPhysNeed
    simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
      BitVec.toNat_zero, Nat.not_lt_zero]
    omega
  have hslots_post : slotsAvail - ratchetConsumeMkSlotsNeed rs ck ck.index ≤
      slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 32 := by
    unfold ratchetConsumeMkSlotsNeed
    simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
      BitVec.toNat_zero, Nat.not_lt_zero]
    omega
  -- Unpack ChainKeyAt ckPtr .full ck
  ir_sep_rw [show ChainKeyAt ckPtr .full ck =
    (⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
      ptsTo ckPtr .full (keyToBytes32 ck.key) ∗
      ptsToU32 (ckPtr + 32#64) .full ck.index) from rfl]
  ir_pure_left hckBd
  -- Unpack RatchetStateOwn rsPtr .full rs
  ir_sep_rw [show RatchetStateOwn m.Block rsPtr .full rs =
    (∃ₛ rsPad : List (BitVec 8),
      ⌜rsPtr.toNat + 176 ≤ 2 ^ 64 ∧ rsPad.length = 4⌝ ∗
      VecProtoChainOwn m.Block rsPtr .full
        (rs.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
      ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
      ptsTo (rsPtr + 0xac#64) .full rsPad) from rfl]
  ir_exists rsPad; ir_pure_left ⟨hrsBd, hrsPad⟩
  -- B0: ck.index - ck.index = 0, CS true → B11
  ir_alloca_split (ab 0), [120, 4, 16, 4, 4, 8, 1, 95, 32, 96]
  ir_blk bug22ConsumeMk_ir_0
  rw [ha3]
  have hcs0 : (AtomSep.subPState ck.index ck.index).c = true := by
    rw [VDec.IR.subPState_c_eq_decide]; simp
  ir_branch hb0
  swap; · exfalso; rw [hcs0] at hb0; cases hb0
  · -- B11: maxForwardJumps ≥ 0 (CS true) → B16
    ir_blk bug22ConsumeMk_ir_11
    have hsub0 : (ck.index - ck.index).zeroExtend 64 = 0#64 := by
      rw [BitVec.sub_self]; rfl
    rw [hsub0]
    have hcs11 : (AtomSep.subPState (BitVec.ofNat 64 rs.maxForwardJumps) 0#64).c
        = true := by
      rw [VDec.IR.subPState_c_eq_decide,
        show (0#64 : BitVec 64).toNat = 0 from rfl]
      simp
    ir_branch hb11
    swap; · exfalso; rw [hcs11] at hb11; cases hb11
    · -- B16: 0 ≤ 25000 (LS true) → B19
      ir_blk bug22ConsumeMk_ir_16
      ir_branch hb16
      swap; · exfalso; revert hb16; decide
      · -- B19: ck.index ≥ ck.index (CS true) → B42 (skip while loop!)
        ir_blk bug22ConsumeMk_ir_19
        have htr32 : BitVec.truncate 32 (ck.index.zeroExtend 64) = ck.index := by
          bv_omega
        rw [htr32]
        ir_branch hb19
        swap; · exfalso; rw [hcs0] at hb19; cases hb19
        · -- B42: load receiverChains (ptr, len), jump to B44
          dsimp only [VecProtoChainOwn]
          ir_exists rcCap; ir_exists rcBufPtr
          ir_pure_left ⟨hrcVecBd, hrcLenLe, hrcCap63, hrc104_63, hrcBufNe,
            hrcBufAl, hrcBufBd⟩
          have hrcLenMap : (rs.receiverChains.map
              ProtoChainData.ofReceiverChain).length =
              rs.receiverChains.length := List.length_map _
          rw [hrcLenMap] at hrcLenLe
          have hrcNz : rs.receiverChains.length ≠ 0 := by omega
          have hrcCapNe0 : rcCap ≠ 0 := by omega
          simp only [hrcCapNe0, ↓reduceIte, hrcLenMap]
          ir_blk bug22ConsumeMk_ir_42
          -- B44: call find_receiver_chain_index → (1, idx)
          ir_blk bug22ConsumeMk_ir_44
          ir_call (findReceiverChainIndexSpec m.Block rcBufPtr theirEkPtr .full
            dqEk rs.receiverChains theirEk) with foundTag foundIdx
          swap
          · exact ⟨rfl, rfl, rfl, by omega, Or.inr (by omega)⟩
          ir_pure_left hfindRet
          rw [hidx] at hfindRet
          dsimp only [FindIdxRetRegs] at hfindRet
          obtain ⟨hft, hfi⟩ := hfindRet
          subst hft hfi
          ir_steps
          ir_branch hnotFound
          · exfalso; revert hnotFound; decide
          · -- B45: alloc 32B newCkBufPtr
            ir_blk bug22ConsumeMk_ir_45
            ir_call rustNoAllocShimSpec
            ir_steps
            ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail
              m.mallocStackNeed) with newCkBufPtr
            swap
            · exact ⟨by decide, by decide, by decide, by decide,
                by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega,
                by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega⟩
            ir_pure_left ⟨hnewCkNe, _, _, hnewCkBd⟩
            rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hnewCkBd ⊢
            ir_steps
            ir_branch hnewCkNull
            · exfalso; exact hnewCkNe (by simpa using hnewCkNull)
            · -- B46: copy 32B ck.key into newCkBufPtr; bounds check idx < len
              have hck32 : (keyToBytes32 ck.key).length = 32 := by
                simp [keyToBytes32]
              ir_alloca_split newCkBufPtr, [16, 16]
              ir_sep_rw [b22_ptsTo_split32_2Q ckPtr .full (keyToBytes32 ck.key)
                hck32]
              ir_blk bug22ConsumeMk_ir_46
              have hidxLtBv :
                  (AtomSep.subPState (BitVec.ofNat 64 idx)
                    (BitVec.ofNat 64 rs.receiverChains.length)).c = false := by
                rw [VDec.IR.subPState_c_eq_decide, BitVec.toNat_ofNat,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
                simp [show ¬(rs.receiverChains.length ≤ idx) by omega]
              ir_branch hoob46
              · exfalso; rw [hidxLtBv] at hoob46; cases hoob46
              · ir_sep_rw [← b22_ptsTo_split32_2Q ckPtr .full
                  (keyToBytes32 ck.key) hck32]
                have hnewCkFull :
                    (ptsToU128 newCkBufPtr .full
                        (word128OfBytesLE (keyToBytes32 ck.key) 0) ∗
                      ptsToU128 (newCkBufPtr + 16#64) .full
                        (word128OfBytesLE (keyToBytes32 ck.key) 16)) =
                    ptsTo newCkBufPtr .full (keyToBytes32 ck.key) := by
                  rw [b22_ptsTo_split32_2Q newCkBufPtr .full
                    (keyToBytes32 ck.key) hck32]
                ir_sep_rw [hnewCkFull]
                -- Split ProtoChainSliceOwn at idx
                have hmapIdx :
                    (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]?
                    = some (ProtoChainData.ofReceiverChain rc) := by
                  rw [List.getElem?_map, hrc]; rfl
                ir_sep_rw [protoChainSliceOwn_split m.Block .full
                  (rs.receiverChains.map .ofReceiverChain) rcBufPtr idx
                  (ProtoChainData.ofReceiverChain rc) hmapIdx]
                set chPtr := rcBufPtr + BitVec.ofNat 64 (104 * idx)
                have hchAddr :
                    rcBufPtr + BitVec.ofNat 64 idx *
                      BitVec.zeroExtend 64 104#32 = chPtr := by
                  rw [show (BitVec.zeroExtend 64 104#32 : BitVec 64) =
                      BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_mul,
                    Nat.mul_comm]
                ir_sep_rw [show ProtoChainOwn m.Block chPtr .full
                    (ProtoChainData.ofReceiverChain rc) =
                  (⌜chPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
                    RustVecU8Own m.Block chPtr .full
                      (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
                    RustVecU8Own m.Block (chPtr + 24#64) .full
                      (ProtoChainData.ofReceiverChain rc).senderRatchetKeyPrivate
                      ∗
                    VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
                      (ProtoChainData.ofReceiverChain rc).messageKeys ∗
                    OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
                      (ProtoChainData.ofReceiverChain rc).chainKey) from rfl]
                ir_pure_left hchBd
                -- B49..B50..B62 continuation (shared across old chainKey cases)
                have hb49_cont : ∀ (ckPad : List (BitVec 8)),
                    ckPad.length = 4 →
                    IRReaches bug22ConsumeMkIR (b22Callees F m) ab
                      (fun rv =>
                        VDec.Lift.abiCallPostSret
                          (ratchetConsumeMessageKeySpecOf
                            (bug22ConsumeMkEval F) m.Heap m.Block sretPtr rsPtr
                            theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr rs
                            theirEk ck ck.index msgType addrStr physAvail
                            slotsAvail (ratchetConsumeMkPhysNeed rs ck ck.index)
                            (ratchetConsumeMkSlotsNeed rs ck ck.index)
                            (ratchetConsumeMkStackNeed m panicStack))
                          [.i64 sretPtr, .i64 rsPtr, .i64 theirEkPtr,
                           .i64 ckPtr, .i64 a3, .i64 a4, .i64 addrStrPtr,
                           .i64 (BitVec.ofNat 64 addrStr.length)] 0 rv ∗
                        allocasUninit ab bug22ConsumeMkIR.allocas 0)
                      49
                      [.i64 chPtr, .i64 (ck.index.zeroExtend 64),
                       .i64 newCkBufPtr, .i64 ckPtr, .i64 sretPtr]
                      (ptsToUninit (ab 0) 120 ∗
                        ptsToU32 (ab 0 + 120#64) .full ck.index ∗
                        ptsToU64 (ab 0 + 124#64) .full addrStrPtr ∗
                        ptsToU64 (ab 0 + 132#64) .full
                          (BitVec.ofNat 64 addrStr.length) ∗
                        ptsToUninit (ab 0 + 140#64) 4 ∗
                        ptsToU32 (ab 0 + 144#64) .full ck.index ∗
                        ptsToU64 (ab 0 + 148#64) .full 0#64 ∗
                        ptsToUninit (ab 0 + 156#64) 1 ∗
                        ptsToUninit (ab 0 + 157#64) 95 ∗
                        ptsToUninit (ab 0 + 252#64) 32 ∗
                        ptsToUninit (ab 0 + 284#64) 96 ∗
                        ptsToUninit sretPtr 0x58 ∗
                        ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
                        ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
                        ptsToU64 (rsPtr + 16#64) .full
                          (BitVec.ofNat 64 rs.receiverChains.length) ∗
                        ptsToUninit
                          (rcBufPtr +
                            BitVec.ofNat 64 (104 * rs.receiverChains.length))
                          (104 * (rcCap - rs.receiverChains.length)) ∗
                        m.Block rcBufPtr (104 * rcCap) ∗
                        ProtoChainSliceOwn m.Block rcBufPtr .full
                          ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
                        RustVecU8Own m.Block chPtr .full
                          (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
                        RustVecU8Own m.Block (chPtr + 24#64) .full
                          (ProtoChainData.ofReceiverChain
                            rc).senderRatchetKeyPrivate ∗
                        VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
                          (ProtoChainData.ofReceiverChain rc).messageKeys ∗
                        ptsToUninit (chPtr + 72#64) 16 ∗
                        ptsToUninit (chPtr + 88#64) 8 ∗
                        ptsToUninit (chPtr + 96#64) 4 ∗
                        ptsTo (chPtr + 100#64) .full ckPad ∗
                        ProtoChainSliceOwn m.Block
                          (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
                          ((rs.receiverChains.map .ofReceiverChain).drop
                            (idx + 1)) ∗
                        OptSenderChainAt (rsPtr + 0x18#64) .full
                          rs.senderChain ∗
                        ptsTo (rsPtr + 0x80#64) .full
                          (keyToBytes32 rs.rootKey) ∗
                        ptsToU64 (rsPtr + 0xa0#64) .full
                          (BitVec.ofNat 64 rs.maxForwardJumps) ∗
                        ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
                        ptsTo (rsPtr + 0xac#64) .full rsPad ∗
                        PublicKeyAt theirEkPtr dqEk theirEk ∗
                        ptsTo ckPtr .full (keyToBytes32 ck.key) ∗
                        ptsToU32 (ckPtr + 32#64) .full ck.index ∗
                        ptsTo newCkBufPtr .full (keyToBytes32 ck.key) ∗
                        m.Block newCkBufPtr 32 ∗
                        ptsTo addrStrPtr dqAddr addrStr ∗
                        m.Heap (physAvail - mallocPhysCost 32)
                          (slotsAvail - mallocSlotsCost 32))
                      (tailPost := VDec.Lift.abiCallPostSret
                        (ratchetConsumeMessageKeySpecOf
                          (bug22ConsumeMkEval F) m.Heap m.Block sretPtr rsPtr
                          theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr rs
                          theirEk ck ck.index msgType addrStr physAvail
                          slotsAvail (ratchetConsumeMkPhysNeed rs ck ck.index)
                          (ratchetConsumeMkSlotsNeed rs ck ck.index)
                          (ratchetConsumeMkStackNeed m panicStack))
                        [.i64 sretPtr, .i64 rsPtr, .i64 theirEkPtr, .i64 ckPtr,
                         .i64 a3, .i64 a4, .i64 addrStrPtr,
                         .i64 (BitVec.ofNat 64 addrStr.length)] 0) := by
                  intro ckPad hckPad
                  -- B49: write unchanged ck into chPtr + 0x48..0x64, call hmac_sha256, alloc seedBufPtr
                  ir_blk bug22ConsumeMk_ir_49
                  have hseedByte :
                      ptsToU8 (ab 0 + 156#64) .full 1#8 =
                      ptsTo (ab 0 + 156#64) .full [messageKeySeed] := rfl
                  ir_sep_rw [hseedByte]
                  ir_call (hmacSha256Spec F
                    (m.Heap (physAvail - mallocPhysCost 32)
                      (slotsAvail - mallocSlotsCost 32))
                    (ab 0 + 252#64) ckPtr (ab 0 + 156#64) .full .full
                    (keyToBytes32 ck.key) [messageKeySeed]) with _hm
                  swap
                  · exact ⟨rfl, rfl, by rw [hck32]; rfl, rfl, rfl,
                      by bv_omega, by rw [hck32]; omega,
                      by rw [hck32]; decide,
                      by rw [show [messageKeySeed].length = 1 from rfl]; bv_omega,
                      by decide⟩
                  ir_steps
                  ir_call rustNoAllocShimSpec
                  ir_steps
                  ir_call (rdlAllocSpec m.Heap m.Block
                    (physAvail - mallocPhysCost 32)
                    (slotsAvail - mallocSlotsCost 32) m.mallocStackNeed)
                    with seedBufPtr
                  swap
                  · exact ⟨by decide, by decide, by decide, by decide,
                      by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega,
                      by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega⟩
                  ir_pure_left ⟨hseedNe, _, _, hseedBd⟩
                  rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hseedBd ⊢
                  ir_steps
                  ir_branch hseedNull
                  · exfalso; exact hseedNe (by simpa using hseedNull)
                  · -- B50: copy 32B hmac output into seedBufPtr, write sretPtr, jump B62
                    have hhm32 : (hmacWith F (keyToBytes32 ck.key)
                        [messageKeySeed]).length = 32 :=
                      hmacWith_length F (keyToBytes32 ck.key) [messageKeySeed]
                    ir_alloca_split sretPtr, [4, 4, 16, 8, 4, 52]
                    ir_alloca_split seedBufPtr, [16, 16]
                    ir_materialize_uninit (sretPtr + 4#64), sPad4, hsPad4
                    ir_materialize_uninit (sretPtr + 36#64), sTail52, hsTail52
                    ir_sep_rw [b22_ptsTo_split32_2Q (ab 0 + 252#64) .full
                      (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32]
                    ir_blk bug22ConsumeMk_ir_50
                    ir_sep_rw [← b22_ptsTo_split32_2Q (ab 0 + 252#64) .full
                      (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32]
                    have hseedFull :
                        (ptsToU128 seedBufPtr .full
                            (word128OfBytesLE (hmacWith F (keyToBytes32 ck.key)
                              [messageKeySeed]) 0) ∗
                          ptsToU128 (seedBufPtr + 16#64) .full
                            (word128OfBytesLE (hmacWith F (keyToBytes32 ck.key)
                              [messageKeySeed]) 16)) =
                        ptsTo seedBufPtr .full
                          (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) := by
                      rw [b22_ptsTo_split32_2Q seedBufPtr .full _ hhm32]
                    ir_sep_rw [hseedFull]
                    -- Demote ckPtr (32 + 4 → 36 uninit)
                    ir_sep_apply (show (ptsTo ckPtr .full
                        (keyToBytes32 ck.key) ∗
                        ptsToU32 (ckPtr + 32#64) .full ck.index) ⊢
                        |==> ptsToUninit ckPtr 36 by
                      have h1 : ptsTo ckPtr .full (keyToBytes32 ck.key) ⊢
                          |==> ptsToUninit ckPtr 32 := by
                        rw [show (32 : Nat) = (keyToBytes32 ck.key).length from
                          hck32.symm]
                        exact ptsTo_uninit_of_full _ _
                      have h2 : ptsToU32 (ckPtr + 32#64) .full ck.index ⊢
                          |==> ptsToUninit (ckPtr + 32#64) 4 :=
                        ptsTo_uninit_of_full _ _
                      refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
                      refine Entails.trans (AtomSep.bupd_sepConj _ _)
                        (AtomSep.bupd_mono ?_)
                      rw [← ptsToUninit_add (by decide)]
                      exact Entails.rfl)
                    -- Pack updated RatchetStateOwn
                    have htrIdx : BitVec.truncate 32 (ck.index.zeroExtend 64) =
                        ck.index := by bv_omega
                    rw [htrIdx]
                    let rc' : ReceiverChain := { rc with chainKey := some ck }
                    set rs' : RatchetState :=
                      { rs with receiverChains :=
                          rs.receiverChains.set idx rc' }
                    have hnewOptCk :
                        (ptsToU64 (chPtr + 72#64) .full 32#64 ∗
                          ptsToU64 (chPtr + 80#64) .full newCkBufPtr ∗
                          ptsToU64 (chPtr + 88#64) .full 32#64 ∗
                          ptsTo newCkBufPtr .full (keyToBytes32 ck.key) ∗
                          m.Block newCkBufPtr 32 ∗
                          ptsToU32 (chPtr + 96#64) .full ck.index ∗
                          ptsTo (chPtr + 100#64) .full ckPad) ⊢
                        OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
                          (ProtoChainData.ofReceiverChain
                            { rc with chainKey := some ck }).chainKey := by
                      unfold OptProtoChainKeyOwn ProtoChainData.ofReceiverChain
                      dsimp only
                      refine Entails.trans ?_ (sepExists_intro _ ckPad)
                      refine pure_sepConj_intro_left ⟨by bv_omega, hckPad⟩ ?_
                      have hv :
                          (ptsToU64 (chPtr + 72#64) .full 32#64 ∗
                            ptsToU64 (chPtr + 80#64) .full newCkBufPtr ∗
                            ptsToU64 (chPtr + 88#64) .full 32#64 ∗
                            ptsTo newCkBufPtr .full (keyToBytes32 ck.key) ∗
                            m.Block newCkBufPtr 32) ⊢
                          RustVecU8Own m.Block (chPtr + 72#64) .full
                            (keyToBytes32 ck.key) := by
                        unfold RustVecU8Own
                        refine Entails.trans ?_ (sepExists_intro _ 32)
                        refine Entails.trans ?_ (sepExists_intro _ newCkBufPtr)
                        rw [hck32]
                        refine pure_sepConj_intro_left
                          ⟨by bv_omega, Nat.le_refl _, by decide,
                            hnewCkNe, hnewCkBd⟩ ?_
                        simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte,
                          Nat.sub_self, AtomSep.ptsToUninit_zero,
                          AtomSep.emp_sepConj]
                        rw [show (chPtr + 72#64) + 8#64 = chPtr + 80#64 by
                            bv_omega,
                          show (chPtr + 72#64) + 16#64 = chPtr + 88#64 by
                            bv_omega]
                        sep_perm
                      sep_rw [hv]
                      rw [show (chPtr + 72#64) + 24#64 = chPtr + 96#64 by
                          bv_omega,
                        show (chPtr + 72#64) + 28#64 = chPtr + 100#64 by
                          bv_omega]
                      sep_perm
                    ir_sep_apply hnewOptCk
                    have hchOwn' :
                        (RustVecU8Own m.Block chPtr .full
                            (ProtoChainData.ofReceiverChain rc).senderRatchetKey
                          ∗ RustVecU8Own m.Block (chPtr + 24#64) .full
                            (ProtoChainData.ofReceiverChain
                              rc).senderRatchetKeyPrivate ∗
                          VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
                            (ProtoChainData.ofReceiverChain rc).messageKeys ∗
                          OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
                            (ProtoChainData.ofReceiverChain
                              { rc with chainKey := some ck }).chainKey) ⊢
                        ProtoChainOwn m.Block chPtr .full
                          (ProtoChainData.ofReceiverChain
                            { rc with chainKey := some ck }) := by
                      unfold ProtoChainOwn
                      exact pure_sepConj_intro_left hchBd Entails.rfl
                    ir_sep_apply hchOwn'
                    have hslice' :
                        (ProtoChainSliceOwn m.Block rcBufPtr .full
                            ((rs.receiverChains.map .ofReceiverChain).take idx)
                          ∗ ProtoChainOwn m.Block chPtr .full
                            (ProtoChainData.ofReceiverChain
                              { rc with chainKey := some ck }) ∗
                          ProtoChainSliceOwn m.Block
                            (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
                            ((rs.receiverChains.map .ofReceiverChain).drop
                              (idx + 1))) =
                        ProtoChainSliceOwn m.Block rcBufPtr .full
                          (rs'.receiverChains.map .ofReceiverChain) := by
                      have hset :
                          rs'.receiverChains.map ProtoChainData.ofReceiverChain =
                          (rs.receiverChains.map
                            ProtoChainData.ofReceiverChain).set idx
                            (ProtoChainData.ofReceiverChain
                              { rc with chainKey := some ck }) := by
                        dsimp only [rs']; rw [List.map_set]
                      rw [hset]
                      dsimp only [chPtr]
                      have h := protoChainSliceOwn_set m.Block .full
                        (rs.receiverChains.map .ofReceiverChain) rcBufPtr idx
                        (ProtoChainData.ofReceiverChain
                          { rc with chainKey := some ck })
                        (by simp [hidxLt])
                      simpa only [AtomSep.sepConj_assoc] using h
                    ir_sep_rw [hslice']
                    have hrsLen' : rs'.receiverChains.length =
                        rs.receiverChains.length := by
                      dsimp only [rs']; simp
                    have hrsOwn' :
                        (ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
                          ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
                          ptsToU64 (rsPtr + 16#64) .full
                            (BitVec.ofNat 64 rs.receiverChains.length) ∗
                          ProtoChainSliceOwn m.Block rcBufPtr .full
                            (rs'.receiverChains.map .ofReceiverChain) ∗
                          ptsToUninit
                            (rcBufPtr +
                              BitVec.ofNat 64 (104 * rs.receiverChains.length))
                            (104 * (rcCap - rs.receiverChains.length)) ∗
                          m.Block rcBufPtr (104 * rcCap) ∗
                          OptSenderChainAt (rsPtr + 0x18#64) .full
                            rs.senderChain ∗
                          ptsTo (rsPtr + 0x80#64) .full
                            (keyToBytes32 rs.rootKey) ∗
                          ptsToU64 (rsPtr + 0xa0#64) .full
                            (BitVec.ofNat 64 rs.maxForwardJumps) ∗
                          ptsToU32 (rsPtr + 0xa8#64) .full
                            rs.previousCounter ∗
                          ptsTo (rsPtr + 0xac#64) .full rsPad) ⊢
                        RatchetStateOwn m.Block rsPtr .full rs' := by
                      have hpk := pack_ratchetState_full m.Block rsPtr rs'
                        rsPad rcCap rcBufPtr hrsBd hrsPad hrcVecBd
                        (by rw [hrsLen']; exact hrcLenLe) hrcCap63 hrc104_63
                        hrcBufNe hrcBufAl hrcBufBd
                      simp only [hrcCapNe0, ↓reduceIte, hrsLen'] at hpk
                      refine Entails.trans (by sep_perm) hpk
                    ir_sep_apply hrsOwn'
                    -- Pack ConsumeMessageKeyResultOwn at sretPtr
                    have hresOwn :
                        (ptsToU32 sretPtr .full 1#32 ∗
                          ptsTo (sretPtr + 4#64) .full sPad4 ∗
                          ptsToU64 (sretPtr + 8#64) .full 32#64 ∗
                          ptsToU64 (sretPtr + 16#64) .full seedBufPtr ∗
                          ptsToU64 (sretPtr + 24#64) .full 32#64 ∗
                          ptsTo seedBufPtr .full
                            (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) ∗
                          m.Block seedBufPtr 32 ∗
                          ptsToU32 (sretPtr + 32#64) .full ck.index ∗
                          ptsTo (sretPtr + 36#64) .full sTail52) ⊢
                        ConsumeMessageKeyResultOwn m.Block sretPtr .full
                          (.ok (MessageKeyGenVal.seed (ck.messageKeys F))) := by
                      dsimp only [ConsumeMessageKeyResultOwn,
                        MessageKeyGenValOwn]
                      refine Entails.trans ?_ (sepExists_intro _ sPad4)
                      refine Entails.trans ?_ (sepExists_intro _ sTail52)
                      refine pure_sepConj_intro_left
                        ⟨hsretAl, hsret88, hsPad4, hsTail52⟩ ?_
                      have hv :
                          (ptsToU64 (sretPtr + 8#64) .full 32#64 ∗
                            ptsToU64 (sretPtr + 16#64) .full seedBufPtr ∗
                            ptsToU64 (sretPtr + 24#64) .full 32#64 ∗
                            ptsTo seedBufPtr .full
                              (hmacWith F (keyToBytes32 ck.key)
                                [messageKeySeed]) ∗
                            m.Block seedBufPtr 32) ⊢
                          RustVecU8Own m.Block (sretPtr + 8#64) .full
                            (ck.messageKeys F).seed := by
                        unfold RustVecU8Own ChainKey.messageKeys
                          CryptoGames.Ratchet.chainHmac
                        dsimp only
                        refine Entails.trans ?_ (sepExists_intro _ 32)
                        refine Entails.trans ?_ (sepExists_intro _ seedBufPtr)
                        rw [hhm32]
                        refine pure_sepConj_intro_left
                          ⟨by bv_omega, Nat.le_refl _, by decide,
                            hseedNe, hseedBd⟩ ?_
                        simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte,
                          Nat.sub_self, AtomSep.ptsToUninit_zero,
                          AtomSep.emp_sepConj]
                        rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by
                            bv_omega,
                          show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by
                            bv_omega]
                        sep_perm
                      sep_rw [hv]
                      rw [show (0x20#64 : BitVec 64) = 32#64 from rfl,
                        show (0x24#64 : BitVec 64) = 36#64 from rfl]
                      sep_perm
                    ir_sep_apply hresOwn
                    -- Merge alloca 0 back to 380B uninit & return via B62
                    ir_sep_apply (show ptsToU32 (ab 0 + 120#64) .full ck.index ⊢
                        |==> ptsToUninit (ab 0 + 120#64) 4 from
                      ptsTo_uninit_of_full _ _)
                    ir_sep_apply (show ptsToU64 (ab 0 + 124#64) .full addrStrPtr ⊢
                        |==> ptsToUninit (ab 0 + 124#64) 8 from
                      ptsTo_uninit_of_full _ _)
                    ir_sep_apply (show ptsToU64 (ab 0 + 132#64) .full
                        (BitVec.ofNat 64 addrStr.length) ⊢
                        |==> ptsToUninit (ab 0 + 132#64) 8 from
                      ptsTo_uninit_of_full _ _)
                    ir_sep_apply (show ptsToU32 (ab 0 + 144#64) .full ck.index ⊢
                        |==> ptsToUninit (ab 0 + 144#64) 4 from
                      ptsTo_uninit_of_full _ _)
                    ir_sep_apply (show ptsToU64 (ab 0 + 148#64) .full 0#64 ⊢
                        |==> ptsToUninit (ab 0 + 148#64) 8 from
                      ptsTo_uninit_of_full _ _)
                    ir_sep_apply (show ptsTo (ab 0 + 156#64) .full [messageKeySeed] ⊢
                        |==> ptsToUninit (ab 0 + 156#64) 1 from
                      ptsTo_uninit_of_full _ _)
                    ir_sep_apply (show ptsTo (ab 0 + 252#64) .full
                        (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) ⊢
                        |==> ptsToUninit (ab 0 + 252#64) 32 by
                      rw [show (32 : Nat) = (hmacWith F (keyToBytes32 ck.key)
                        [messageKeySeed]).length from hhm32.symm]
                      exact ptsTo_uninit_of_full _ _)
                    ir_alloca_reclaim (ab 0), 380, [120, 4, 8, 8, 4, 4, 8, 1, 95, 32, 96]
                    ir_blk bug22ConsumeMk_ir_62
                    have heval : bug22ConsumeMkEval F theirEk ck ck.index
                        msgType rs = (.ok (ck.messageKeys F), rs') := by
                      unfold bug22ConsumeMkEval
                      simp only [↓reduceIte, hidx, hrc]; rfl
                    dsimp only [VDec.Lift.abiCallPostSret,
                      VDec.Lift.regsOfArgsSret, allocasUninit, bug22ConsumeMkIR,
                      ratchetConsumeMessageKeySpecOf]
                    change _ ⊢ (_ ∗ (ptsToUninit (ab 0) 380 ∗ emp))
                    rw [heval]
                    refine Entails.trans ?_
                      (sepConj_mono_left _
                        (sepExists_intro _
                          (physAvail - mallocPhysCost 32 - mallocPhysCost 32)))
                    refine Entails.trans ?_
                      (sepConj_mono_left _
                        (sepExists_intro _
                          (slotsAvail - mallocSlotsCost 32 -
                            mallocSlotsCost 32)))
                    refine Entails.trans ?_
                      (sepConj_mono_left _
                        (pure_sepConj_intro_left ⟨hphys_post, hslots_post⟩
                          Entails.rfl))
                    sep_cancel
                -- Dispatch B47 on old rc.chainKey (none vs some)
                cases hckOld : (ProtoChainData.ofReceiverChain rc).chainKey with
                | none =>
                  ir_sep_rw [show OptProtoChainKeyOwn m.Block (chPtr + 72#64)
                      .full none =
                    (∃ₛ tail : List (BitVec 8),
                      ⌜(chPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝
                        ∗
                      ptsToU64 (chPtr + 72#64) .full vecNoneNicheWord ∗
                      ptsTo (chPtr + 72#64 + 8#64) .full tail) from rfl]
                  ir_exists oldTail; ir_pure_left ⟨_hOldBd, hOldLen⟩
                  ir_enter; ir_steps
                  rw [hchAddr]
                  ir_steps
                  ir_branch hlt47
                  swap; · exfalso; revert hlt47; decide
                  · -- Split oldTail (24B) into [20, 4] and demote first 28B to uninit
                    have htailSplit :
                        ptsTo (chPtr + 72#64 + 8#64) .full oldTail =
                        (ptsTo (chPtr + 80#64) .full (oldTail.take 20) ∗
                          ptsTo (chPtr + 100#64) .full (oldTail.drop 20)) := by
                      rw [show chPtr + 72#64 + 8#64 = chPtr + 80#64 by bv_omega,
                        show chPtr + 100#64 = (chPtr + 80#64) +
                          BitVec.ofNat 64 (oldTail.take 20).length by
                            rw [List.length_take_of_le (by omega)]; bv_omega,
                        ← ptsTo_append (by simp [hOldLen]),
                        List.take_append_drop]
                    ir_sep_rw [htailSplit]
                    ir_sep_apply (show (ptsToU64 (chPtr + 72#64) .full
                        vecNoneNicheWord ∗
                        ptsTo (chPtr + 80#64) .full (oldTail.take 20)) ⊢
                        |==> (ptsToUninit (chPtr + 72#64) 16 ∗
                          ptsToUninit (chPtr + 88#64) 8 ∗
                          ptsToUninit (chPtr + 96#64) 4) by
                      have h1 : ptsToU64 (chPtr + 72#64) .full vecNoneNicheWord
                          ⊢ |==> ptsToUninit (chPtr + 72#64) 8 :=
                        ptsTo_uninit_of_full _ _
                      have h2 : ptsTo (chPtr + 80#64) .full (oldTail.take 20) ⊢
                          |==> ptsToUninit (chPtr + 80#64) 20 := by
                        have h2' := ptsTo_uninit_of_full (chPtr + 80#64)
                          (oldTail.take 20)
                        rwa [List.length_take_of_le (by omega)] at h2'
                      refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
                      refine Entails.trans (AtomSep.bupd_sepConj _ _)
                        (AtomSep.bupd_mono ?_)
                      rw [show (chPtr + 80#64) = (chPtr + 72#64) + 8#64 by
                          bv_omega,
                        ← ptsToUninit_add (by decide)]
                      rw [show (8 + 20 : Nat) = 16 + 12 from rfl,
                        ptsToUninit_add (by decide),
                        show (12 : Nat) = 8 + 4 from rfl,
                        ptsToUninit_add (by decide),
                        show (chPtr + 72#64) + 16#64 = chPtr + 88#64 by
                          bv_omega,
                        show (chPtr + 88#64) + 8#64 = chPtr + 96#64 by
                          bv_omega]
                      exact Entails.rfl)
                    exact IRReaches.conseq (by sep_cancel)
                      (hb49_cont (oldTail.drop 20) (by simp [hOldLen]))
                | some oldCk =>
                  ir_sep_rw [show OptProtoChainKeyOwn m.Block (chPtr + 72#64)
                      .full (some oldCk) =
                    (∃ₛ oldPad : List (BitVec 8),
                      ⌜(chPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ oldPad.length = 4⌝
                        ∗
                      RustVecU8Own m.Block (chPtr + 72#64) .full oldCk.key ∗
                      ptsToU32 (chPtr + 72#64 + 24#64) .full oldCk.index ∗
                      ptsTo (chPtr + 72#64 + 28#64) .full oldPad) from rfl]
                  ir_exists oldPad; ir_pure_left ⟨_hOldBd, hOldPad⟩
                  ir_sep_rw [show RustVecU8Own m.Block (chPtr + 72#64) .full
                      oldCk.key =
                    (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
                      ⌜(chPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧
                        oldCk.key.length ≤ cap ∧ cap < 2 ^ 63 ∧
                        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
                      ptsToU64 (chPtr + 72#64) .full (BitVec.ofNat 64 cap) ∗
                      ptsToU64 (chPtr + 72#64 + 8#64) .full bufPtr ∗
                      ptsToU64 (chPtr + 72#64 + 16#64) .full
                        (BitVec.ofNat 64 oldCk.key.length) ∗
                      if cap = 0 then emp else
                        ptsTo bufPtr .full oldCk.key ∗
                        ptsToUninit
                          (bufPtr + BitVec.ofNat 64 oldCk.key.length)
                          (cap - oldCk.key.length) ∗
                        m.Block bufPtr cap) by
                    unfold RustVecU8Own; simp only [↓reduceIte]]
                  ir_exists oldCap; ir_exists oldBufPtr
                  ir_pure_left ⟨_hOldV, hOldLe, hOldCap63, hOldNe, _hOldBufBd⟩
                  ir_enter; ir_steps
                  rw [hchAddr]
                  ir_steps
                  have hdemoteOldHdr :
                      (ptsToU64 (chPtr + 72#64) .full (BitVec.ofNat 64 oldCap)
                        ∗ ptsToU64 (chPtr + 72#64 + 8#64) .full oldBufPtr ∗
                        ptsToU64 (chPtr + 72#64 + 16#64) .full
                          (BitVec.ofNat 64 oldCk.key.length) ∗
                        ptsToU32 (chPtr + 72#64 + 24#64) .full oldCk.index) ⊢
                      |==> (ptsToUninit (chPtr + 72#64) 16 ∗
                        ptsToUninit (chPtr + 88#64) 8 ∗
                        ptsToUninit (chPtr + 96#64) 4) := by
                    have h1 : ptsToU64 (chPtr + 72#64) .full
                        (BitVec.ofNat 64 oldCap) ⊢
                        |==> ptsToUninit (chPtr + 72#64) 8 :=
                      ptsTo_uninit_of_full _ _
                    have h2 : ptsToU64 (chPtr + 72#64 + 8#64) .full oldBufPtr ⊢
                        |==> ptsToUninit (chPtr + 72#64 + 8#64) 8 :=
                      ptsTo_uninit_of_full _ _
                    have h3 : ptsToU64 (chPtr + 72#64 + 16#64) .full
                        (BitVec.ofNat 64 oldCk.key.length) ⊢
                        |==> ptsToUninit (chPtr + 88#64) 8 := by
                      rw [show chPtr + 72#64 + 16#64 = chPtr + 88#64 by
                        bv_omega]
                      exact ptsTo_uninit_of_full _ _
                    have h4 : ptsToU32 (chPtr + 72#64 + 24#64) .full
                        oldCk.index ⊢ |==> ptsToUninit (chPtr + 96#64) 4 := by
                      rw [show chPtr + 72#64 + 24#64 = chPtr + 96#64 by
                        bv_omega]
                      exact ptsTo_uninit_of_full _ _
                    have h12 : (ptsToU64 (chPtr + 72#64) .full
                          (BitVec.ofNat 64 oldCap) ∗
                        ptsToU64 (chPtr + 72#64 + 8#64) .full oldBufPtr) ⊢
                        |==> ptsToUninit (chPtr + 72#64) 16 := by
                      refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
                      refine Entails.trans (AtomSep.bupd_sepConj _ _)
                        (AtomSep.bupd_mono ?_)
                      rw [← ptsToUninit_add (by decide)]; exact Entails.rfl
                    have h34 : (ptsToU64 (chPtr + 72#64 + 16#64) .full
                          (BitVec.ofNat 64 oldCk.key.length) ∗
                        ptsToU32 (chPtr + 72#64 + 24#64) .full oldCk.index) ⊢
                        |==> (ptsToUninit (chPtr + 88#64) 8 ∗
                          ptsToUninit (chPtr + 96#64) 4) :=
                      Entails.trans (AtomSep.sepConj_mono h3 h4)
                        (AtomSep.bupd_sepConj _ _)
                    refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ _))
                      (Entails.trans (AtomSep.sepConj_mono h12 h34)
                        (AtomSep.bupd_sepConj _ _))
                  by_cases hcap0 : oldCap = 0
                  · subst hcap0; simp only [↓reduceIte]
                    ir_branch hlt47
                    swap; · exfalso; revert hlt47; decide
                    · ir_sep_apply hdemoteOldHdr
                      exact IRReaches.conseq
                        (by simp only [BitVec.add_assoc]; sep_cancel)
                        (hb49_cont oldPad hOldPad)
                  · simp only [hcap0, ↓reduceIte]
                    have hsltF : ((AtomSep.subPState (BitVec.ofNat 64 oldCap)
                        1#64).n != (AtomSep.subPState (BitVec.ofNat 64 oldCap)
                          1#64).v) = false := by
                      change Arm64.ConditionHolds .LT
                        (AtomSep.subPState (BitVec.ofNat 64 oldCap) 1#64) = false
                      rw [AtomSep.conditionHolds_LT_subPState]
                      cases h : BitVec.slt (BitVec.ofNat 64 oldCap) 1#64 with
                      | false => rfl
                      | true =>
                        exfalso; exact hcap0 ((slt_one_eq_true_iff hOldCap63).mp h)
                    ir_branch hlt47
                    · exfalso; rw [hsltF] at hlt47; cases hlt47
                    · -- B48: free oldBufPtr (oldCap bytes)
                      ir_blk bug22ConsumeMk_ir_48
                      ir_sep_apply (show (ptsTo oldBufPtr .full oldCk.key ∗
                          ptsToUninit
                            (oldBufPtr + BitVec.ofNat 64 oldCk.key.length)
                            (oldCap - oldCk.key.length)) ⊢
                          |==> ptsToUninit oldBufPtr oldCap by
                        refine Entails.trans
                          (AtomSep.sepConj_mono_left _
                            (ptsTo_uninit_of_full oldBufPtr oldCk.key)) ?_
                        refine Entails.trans (AtomSep.bupd_frame_r _ _)
                          (AtomSep.bupd_mono ?_)
                        rw [← ptsToUninit_add (by omega),
                          Nat.add_sub_cancel' hOldLe]
                        exact Entails.rfl)
                      ir_call (freeBlockNoRefundSpec m.Heap m.Block oldBufPtr
                        oldCap (physAvail - mallocPhysCost 32)
                        (slotsAvail - mallocSlotsCost 32) m.freeStackNeed)
                      ir_steps
                      ir_sep_apply hdemoteOldHdr
                      exact IRReaches.conseq
                        (by simp only [BitVec.add_assoc]; sep_cancel)
                        (hb49_cont oldPad hOldPad)

end BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
