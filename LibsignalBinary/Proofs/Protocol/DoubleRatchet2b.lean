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
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.DrConsumeMsgKeyDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame

/-!
# VDec Contracts for `RatchetState::consume_message_key` (`Protocol.DoubleRatchet2b`)

Proves the `tooFarInFuture` (`InvalidMessage`) and full `counter < ck.index` (both found
`Ok(.seed k)` and not-found `DuplicatedMessage`) branches of `P109`
(`RatchetState::consume_message_key`) via `ProofLib.VDec`
(`GeneratedLean.VDec.DrConsumeMsgKeyDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails Reaches emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  ptsTo_uninit_of_full sepExists sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right sepImp_mp_symm
  pure_sepConj_intro_left bupd_mono bupd_frame_r bupd_sepConj bupd_trans bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey MessageKeyGenerator ReceiverChain RatchetState
  MessageType SignalProtocolError Mut
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.SessionModel.AdvanceAndFrame (exec_bind mem_of_getElem?_some)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx
  ProtocolMergedRoCtx maxLogLevelFilterSym subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolConsumeMkCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord messageTypeByte SpeRuntimeVal SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptSenderChainAt RatchetStateOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx ofNat64_sub_one leBytes128_pair64
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenVal MessageKeyGenValOwn)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetConsumeMessageKeyAtom ConsumeMessageKeyResultOwn
  FindIdxRetRegs findReceiverChainIndexSpec protoChainSliceOwn_split findIdx_lt_length
  findIdxFrom findIdxFrom_zero find_receiver_chain_index_atom_ok
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMessageKeySpec ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed
  ratchetConsumeMkStackNeed OptVecBlock reloc_protoMessageKeySlice
  protoMessageKeySliceOwn_split protoMessageKeySliceOwn_append protoChainSliceOwn_set
  vecProtoChain_payload_split pack_ratchetState_full writeSlice_erase_104
)
open LibsignalBinary.Generated.Protocol (
  cst16_off190Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom
)
open VDec.IR (
  AllocaId CalleeEnv IRFn IRFnOk IRReaches Val allocasUninit wpOps
  wpOps_step wpOps_call0 wpOps_call1 wpOps_call2 wpOps_loadQ_at wpOps_storeQ_uninit_at
  wpOps_storePairQ_uninit_at wpOps_store32_uninit_at wpOps_store64_uninit
)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiEntryLocsSret abiRetRegs
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  OnlyArgsRetsSret liftFnAtom_abi_sret_sound checkFnDecompiled_withMaxCalleeStack
  allBlockIn64_withMaxCalleeStack sepPure_frame_intro
)
open GeneratedLean.VDec.DrConsumeMsgKeyDecomp (
  drConsumeMsgKeyMachCFG drConsumeMsgKeyHints drConsumeMsgKeyIR
  drConsumeMsgKey_decompiled drConsumeMsgKey_all64
  drConsumeMsgKey_ir_0 drConsumeMsgKey_ir_1 drConsumeMsgKey_ir_2 drConsumeMsgKey_ir_3
  drConsumeMsgKey_ir_4 drConsumeMsgKey_ir_5 drConsumeMsgKey_ir_6 drConsumeMsgKey_ir_7
  drConsumeMsgKey_ir_8 drConsumeMsgKey_ir_10 drConsumeMsgKey_ir_11 drConsumeMsgKey_ir_12
  drConsumeMsgKey_ir_14 drConsumeMsgKey_ir_15
  drConsumeMsgKey_ir_50 drConsumeMsgKey_ir_51 drConsumeMsgKey_ir_52 drConsumeMsgKey_ir_53
  drConsumeMsgKey_ir_54 drConsumeMsgKey_ir_55 drConsumeMsgKey_ir_56 drConsumeMsgKey_ir_57
  drConsumeMsgKey_ir_58 drConsumeMsgKey_ir_59 drConsumeMsgKey_ir_60 drConsumeMsgKey_ir_61
  drConsumeMsgKey_ir_62
)

/-! ## 1. Pure `findIdx?`, `eraseIdx`, & `consumeMessageKey` Helpers -/

private theorem findIdxFrom_none_forall {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (base : Nat), findIdxFrom p base xs = none →
      ∀ j, j < xs.length → ∀ y, xs[j]? = some y → p y = false
  | [], _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | y :: ys, base, hnone, j, hj, z, hz => by
    unfold findIdxFrom at hnone
    cases hpy : p y with
    | true => simp [hpy] at hnone
    | false =>
      simp only [hpy, Bool.false_eq_true, ↓reduceIte] at hnone
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hz; subst hz; exact hpy
      | succ k => exact findIdxFrom_none_forall p ys (base + 1) hnone k (Nat.lt_of_succ_lt_succ hj) z (by simpa using hz)

private theorem findIdxFrom_some_spec {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (base pos : Nat), findIdxFrom p base xs = some pos →
      base ≤ pos ∧ (∃ x, xs[pos - base]? = some x ∧ p x = true) ∧
      (∀ j, j < pos - base → ∀ y, xs[j]? = some y → p y = false)
  | [], _, _, h => by simp [findIdxFrom] at h
  | y :: ys, base, pos, h => by
    unfold findIdxFrom at h
    cases hpy : p y with
    | true =>
      simp only [hpy, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨Nat.le_refl _, ⟨y, by simp, hpy⟩, fun _ hj => absurd hj (by omega)⟩
    | false =>
      simp only [hpy, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, ⟨x, hget, hpx⟩, hprev⟩ := findIdxFrom_some_spec p ys (base + 1) pos h
      have hpos : pos - base = (pos - (base + 1)) + 1 := by omega
      refine ⟨by omega, ⟨x, by rw [hpos]; simpa using hget, hpx⟩, fun j hj z hz => ?_⟩
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hz; subst hz; exact hpy
      | succ k => exact hprev k (by omega) z (by simpa using hz)

theorem findIdx?_some_spec {α : Type} (p : α → Bool) (xs : List α) (pos : Nat)
    (h : xs.findIdx? p = some pos) :
    (∃ x, xs[pos]? = some x ∧ p x = true) ∧
    (∀ j, j < pos → ∀ y, xs[j]? = some y → p y = false) := by
  rw [← findIdxFrom_zero] at h
  obtain ⟨_, h1, h2⟩ := findIdxFrom_some_spec p xs 0 pos h
  simpa using ⟨h1, h2⟩

theorem take_append_drop_succ_eq_eraseIdx {α : Type} :
    ∀ (xs : List α) (pos : Nat), xs.take pos ++ xs.drop (pos + 1) = xs.eraseIdx pos
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | x :: xs, pos + 1 => congrArg (x :: ·) (take_append_drop_succ_eq_eraseIdx xs pos)

@[local simp] private theorem exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
@[local simp] private theorem exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
@[local simp] private theorem exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) : Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
@[local simp] private theorem exec_map {σ α β : Type} (g : α → β) (m : Mut σ α) (s : σ) :
    Mut.exec (g <$> m) s =
      match Mut.exec m s with | (.ok a, s') => (.ok (g a), s') | (.error e, s') => (.error e, s') := by
  rw [← bind_pure_comp, exec_bind]; cases Mut.exec m s with | mk r s' => cases r <;> rfl

theorem consumeMessageKey_too_far_eq (F : ShaCompress) (rs : RatchetState)
    (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (hle : ck.index ≤ counter) (hj : rs.maxForwardJumps < (counter - ck.index).toNat) :
    RatchetState.consumeMessageKey F theirEk ck counter msgType rs =
      (.error (.invalidMessage msgType .tooFarInFuture), rs) := by
  have hnlt : ¬ (counter < ck.index) := BitVec.not_lt.mpr hle
  change (RatchetState.consumeMessageKey F theirEk ck counter msgType).exec rs = _
  unfold RatchetState.consumeMessageKey; simp only [hnlt, ↓reduceIte, exec_bind, exec_get, hj]; rfl

theorem consumeMessageKey_lt_chain_none (F : ShaCompress) (rs : RatchetState) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (hlt : counter < ck.index) (hnone : rs.findReceiverChainIndex their = none) :
    RatchetState.consumeMessageKey F their ck counter msgType rs =
      (.error (.duplicatedMessage ck.index counter), rs) := by
  change (RatchetState.consumeMessageKey F their ck counter msgType).exec rs = _
  simp [RatchetState.consumeMessageKey, RatchetState.takeSkippedKey, exec_bind, hlt, hnone]

theorem consumeMessageKey_lt_key_none (F : ShaCompress) (rs : RatchetState) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (ci : Nat) (ch : ReceiverChain)
    (hlt : counter < ck.index) (hci : rs.findReceiverChainIndex their = some ci)
    (hch : rs.receiverChains[ci]? = some ch)
    (hk : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = none) :
    RatchetState.consumeMessageKey F their ck counter msgType rs =
      (.error (.duplicatedMessage ck.index counter), rs) := by
  change (RatchetState.consumeMessageKey F their ck counter msgType).exec rs = _
  simp [RatchetState.consumeMessageKey, RatchetState.takeSkippedKey, exec_bind, hlt, hci, hch, hk]

theorem consumeMessageKey_lt_key_some (F : ShaCompress) (rs : RatchetState) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (ci pos : Nat) (ch : ReceiverChain) (k : MessageKeyGenerator)
    (hlt : counter < ck.index) (hci : rs.findReceiverChainIndex their = some ci)
    (hch : rs.receiverChains[ci]? = some ch)
    (hpos : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = some pos)
    (hk : ch.messageKeys[pos]? = some k) :
    RatchetState.consumeMessageKey F their ck counter msgType rs =
      (.ok k, { rs with receiverChains := rs.receiverChains.set ci { ch with messageKeys := ch.messageKeys.eraseIdx pos } }) := by
  change (RatchetState.consumeMessageKey F their ck counter msgType).exec rs = _
  simp [RatchetState.consumeMessageKey, RatchetState.takeSkippedKey, exec_bind, hlt, hci, hch, hpos, hk]

private theorem cst16_off190_eq :
    leBytes128 (word128OfBytesLE cst16_off190Atom.bytes 0) =
      leBytes64 (speTagBaseWord + BitVec.ofNat 64 24) ++ leBytes64 36#64 := by decide

private theorem leBytes64_or_u32_shl32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) = leBytes32 lo ++ leBytes32 hi := by
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    ext i hi'
    have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  }

private theorem reassemble_seed_len_bytes (wLen : BitVec 64) :
    let x11 := (wLen <<< 40) >>> 40
    let x23 := wLen >>> 24
    leBytes16 (BitVec.truncate 16 x11) ++
      [BitVec.truncate 8 (BitVec.truncate 32 x11 >>> 16)] ++
      leBytes32 (BitVec.truncate 32 x23) ++ [BitVec.truncate 8 (x23 >>> 32)] = leBytes64 wLen := by
  dsimp only; unfold leBytes64 leBytes32 leBytes16
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    ext i hi
    have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  }

private theorem split_q16_3shift (wCap wPtr : BitVec 64) :
    let b01 := leBytes16 (wCap.truncate 16)
    let b2 := wCap.extractLsb' 16 8
    let x22 := (wCap >>> 24) ||| (wPtr <<< 40)
    let w23 := (wPtr >>> 24).truncate 32
    let b15 := wPtr.extractLsb' 56 8
    leBytes64 wCap ++ leBytes64 wPtr = b01 ++ [b2] ++ leBytes64 x22 ++ leBytes32 w23 ++ [b15] ∧
    b01 ++ [b2] ++ leBytes64 x22 = leBytes64 wCap ++ (leBytes64 wPtr).take 3 ∧
    (x22 >>> 40) ||| ((w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)) <<< 24) = wPtr := by
  have hb : ∀ (a b : BitVec 8), (∀ i (hi : i < 8), a[i] = b[i]) → a = b := fun _ _ h => BitVec.eq_of_getElem_eq h
  refine ⟨?_, ?_, ?_⟩
  · unfold leBytes64 leBytes32 leBytes16
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and]
    repeat' apply And.intro
    all_goals {
      apply hb; intro i hi
      have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    }
  · unfold leBytes64 leBytes16
    simp only [List.take, List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and]
    repeat' apply And.intro
    all_goals {
      apply hb; intro i hi
      have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    }
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hge : wCap.getLsbD (24 + (40 + i)) = false := BitVec.getLsbD_of_ge wCap _ (by omega)
    by_cases h1 : i < 24
    · simp [hge, h1, show 40 + i < 64 by omega, hi]
    · by_cases h2 : i < 56
      · simp [hge, h1, show ¬ (40 + i < 64) by omega, show i - 24 < 32 by omega,
          show i - 24 < 64 by omega, show 24 + (i - 24) = i by omega, hi]
      · simp [hge, h1, show ¬ (40 + i < 64) by omega, show ¬ (i - 24 < 32) by omega,
          show 32 ≤ i - 24 by omega, show i - 24 - 32 < 8 by omega,
          show 56 + (i - 24 - 32) = i by omega, hi]

private theorem pack_mk_hdr104 (curPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w11 : BitVec 64) (q16 : List (BitVec 8))
    (kCtr : BitVec 32) (padMk : List (BitVec 8)) (hq16 : q16.length = 16) (hpad : padMk.length = 4) :
    ∃ hdr104 : List (BitVec 8), hdr104.length = 104 ∧
      (ptsToU64 curPtr .full w0 ∗ ptsToU64 (curPtr + 8#64) .full w1 ∗
        ptsToU64 (curPtr + 16#64) .full w2 ∗ ptsToU64 (curPtr + 24#64) .full w3 ∗
        ptsToU64 (curPtr + 32#64) .full w4 ∗ ptsToU64 (curPtr + 40#64) .full w5 ∗
        ptsToU64 (curPtr + 48#64) .full w6 ∗ ptsToU64 (curPtr + 56#64) .full w7 ∗
        ptsToU64 (curPtr + 64#64) .full w8 ∗ ptsTo (curPtr + 72#64) .full q16 ∗
        ptsToU64 (curPtr + 88#64) .full w11 ∗ ptsToU32 (curPtr + 96#64) .full kCtr ∗
        ptsTo (curPtr + 100#64) .full padMk) =
      ptsTo curPtr .full hdr104 := by
  have m : ∀ (p q : BitVec 64) (a b : List (BitVec 8)),
      q = p + BitVec.ofNat 64 a.length → a.length + b.length ≤ 2 ^ 64 →
      (ptsTo p .full a ∗ ptsTo q .full b) = ptsTo p .full (a ++ b) := by
    intro p q a b hq hle; subst hq; exact (ptsTo_append hle).symm
  dsimp only [ptsToU64, ptsToU32]
  refine ⟨leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
    (leBytes64 w4 ++ (leBytes64 w5 ++ (leBytes64 w6 ++ (leBytes64 w7 ++
      (leBytes64 w8 ++ (q16 ++ (leBytes64 w11 ++ (leBytes32 kCtr ++ padMk))))))))))),
    by simp [hq16, hpad], ?_⟩
  rw [m (curPtr + 96#64) (curPtr + 100#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 88#64) (curPtr + 96#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 72#64) (curPtr + 88#64) _ _ (by simp [hq16, BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 64#64) (curPtr + 72#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 56#64) (curPtr + 64#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 48#64) (curPtr + 56#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 40#64) (curPtr + 48#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 32#64) (curPtr + 40#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 24#64) (curPtr + 32#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 16#64) (curPtr + 24#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 8#64) (curPtr + 16#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m curPtr (curPtr + 8#64) _ _ (by simp) (by simp [hq16, hpad])]

private theorem bupd_vec_empty_to_optBlock (block : BitVec 64 → Nat → SepProp) (cap : Nat) (bufPtr : BitVec 64)
    (_h63 : cap < 2 ^ 63) :
    (if cap = 0 then emp
     else ptsTo bufPtr .full [] ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (cap - 0) ∗ block bufPtr cap) ⊢
    |==> OptVecBlock block cap bufPtr := by
  by_cases hc0 : cap = 0
  · subst hc0; simp only [OptVecBlock, ↓reduceIte]; exact bupd_intro _
  · simp only [OptVecBlock, hc0, ↓reduceIte, List.length_nil, AtomSep.ptsTo_nil, emp_sepConj, Nat.sub_zero]
    rw [show bufPtr + BitVec.ofNat 64 0 = bufPtr by bv_omega]; exact bupd_intro _

/-- Predicate characterizing the branches proved via `VDec`: `tooFarInFuture` and the entire
`counter < ck.index` branch (both found `Ok(.seed k)` and not-found `DuplicatedMessage`). -/
@[expose] def IsVDecErrBranch (rs : RatchetState) (_theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) : Prop :=
  (ck.index ≤ counter ∧ rs.maxForwardJumps < (counter - ck.index).toNat) ∨
  counter < ck.index

/-! ## 2. VDec Sret Bridge, Callee Environment, & Frame Helpers -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_; dsimp only [VDec.IR.wpBlock, $b:term]; ir_steps))

private theorem wpOps_store64_uninit_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List VDec.IR.Op} {env : List Val} {P R : SepProp}
    {addr newV : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr) (hval : (VDec.IR.envGet env valIdx).as64 = newV)
    (hent : P ⊢ ptsToUninit addr 8 ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsToU64 addr .full newV ∗ R) k) :
    wpOps callees allocaBase (.store .X64 addrIdx valIdx :: rest) env P k := by
  refine wpOps_store64_uninit (R := R) (by rw [haddr]; exact hent) ?_; rw [haddr, hval]; exact hnext

private theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : VDec.Lift.FnMachCFG) (hints : VDec.Lift.FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (argCount retCount mcs : Nat)
    {entryBin : VDec.Lift.FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : VDec.Lift.checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : VDec.Lift.CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms
      (symSimdSigs := m.symSimdSigs))
    (hok : IRFnOk fn callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : VDec.Lift.CalleeAddrOk onExit ctx mcs callees.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec :=
  liftFnAtom_abi_sret_sound atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hcallAddr

private theorem packArgsAux_len : ∀ (n : Nat) (r : MachineRegs) (i : Nat) (vs : List Val) (rb : MachineRegs),
    VDec.Lift.packArgsAux r i n vs = some rb → vs.length = n
  | 0, _, _, [], _, _ => rfl
  | 0, _, _, _ :: _, _, h => by simp [VDec.Lift.packArgsAux] at h
  | n + 1, _, _, [], _, h => by simp [VDec.Lift.packArgsAux] at h
  | n + 1, _, _, v :: vs, _, h => by
    cases v <;> simp only [VDec.Lift.packArgsAux] at h
    · cases h
    · exact congrArg Nat.succ (packArgsAux_len n _ _ vs _ h)
    · cases h
    · cases h

private theorem irFnOk_abiSret7 {fn : IRFn} {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6,
      IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] 0 rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
        (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗
          allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] 0 rv ∗ allocasUninit ab [] 0
          | _ => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] 0)) :
    IRFnOk fn callees (abiCallSpecSret 7 0 s) := by
  intro ab args
  cases hpack : VDec.Lift.packArgsSret 7 args with
  | none =>
    dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret]; rw [hpack]
    exact IRReaches.pure_left False.elim
  | some rb =>
    rcases args with _ | ⟨v8, rest⟩
    · simp [VDec.Lift.packArgsSret] at hpack
    · cases v8 <;> try (simp [VDec.Lift.packArgsSret] at hpack)
      have hlen : rest.length = 7 := packArgsAux_len 7 _ 0 rest rb hpack
      rcases rest with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals try simp at hlen
      cases v0 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v1 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v2 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v3 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v4 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v5 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      cases v6 <;> try (simp [VDec.Lift.packArgsAux] at hpack)
      exact h ab _ _ _ _ _ _ _ _

private def drErrCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey) :
    CalleeEnv :=
  calleeEnvOfList pl drConsumeMsgKeyMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False, fun _ => False,
    fun s => ∃ base bufBs dstOff srcOff, s = abiCallSpec 3 1 (memmoveInBufSpec base bufBs dstOff srcOff),
    fun s => ∃ bufPtr rcs, s = abiCallSpec 3 2 (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk)
  ]

private theorem dr_err_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (stackRem : Nat) (hst_alloc : m.mallocStackNeed ≤ stackRem) (hst_free : m.freeStackNeed ≤ stackRem)
    (hst_find : 384 ≤ stackRem)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    VDec.Lift.CalleeAbiEnv onExit ratchetConsumeMessageKeyAtom pl ctx stackRem
      drConsumeMsgKeyMachCFG.symSigs (drErrCallees m theirEkPtr dqEk theirEk)
      drConsumeMsgKeyMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers ratchetConsumeMessageKeyAtom.id r.offset)
      fun _ ⟨pa, sa, hs⟩ => ⟨rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed, hs, {}, hst_alloc,
        rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers ratchetConsumeMessageKeyAtom.id r.offset)
      fun _ ⟨ptr, req, pa, sa, hs⟩ => ⟨freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed,
        hs, {}, hst_free, dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers ratchetConsumeMessageKeyAtom.id r.offset)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, {}, Nat.zero_le _, rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 | 4 => cases h; exact calleeEntryOk_data
  | 5 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers ratchetConsumeMessageKeyAtom.id r.offset)
      fun _ ⟨base, bufBs, dstOff, srcOff, hs⟩ => ⟨memmoveInBufSpec base bufBs dstOff srcOff, hs, {},
        Nat.zero_le _, hmemmove base bufBs dstOff srcOff⟩
  | 6 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers ratchetConsumeMessageKeyAtom.id r.offset)
      fun _ ⟨bufPtr, rcs, hs⟩ => ⟨findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk, hs, {},
        by simpa [findReceiverChainIndexSpec] using hst_find,
        find_receiver_chain_index_atom_ok m.Block bufPtr theirEkPtr .full dqEk rcs theirEk
          hpl hcore hfind hro hlog hbb hlog_align hlog_bnd⟩
  | _ + 7 => cases h

private theorem symAddr_log (pl : LinkPlacement) :
    VDec.Lift.symAddrOfSigs pl drConsumeMsgKeyMachCFG.symSigs 8 = pl.symAddr maxLogLevelFilterSym := rfl

private theorem symAddr_292 (pl : LinkPlacement) :
    VDec.Lift.symAddrOfSigs pl drConsumeMsgKeyMachCFG.symSigs 21 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id :=
  BitVec.add_zero _

private theorem symAddr_190 (pl : LinkPlacement) :
    VDec.Lift.symAddrOfSigs pl drConsumeMsgKeyMachCFG.symSigs 22 =
      pl.atomAddr cst16_off190Atom.id :=
  BitVec.add_zero _

private theorem bupd_pair {P1 P2 Q1 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    P1 ∗ P2 ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

private theorem alloca_split_entry (p : BitVec 64) :
    ptsToUninit p 380 =
      (ptsToUninit p 120 ∗ ptsToUninit (p + 120#64) 4 ∗ ptsToUninit (p + 124#64) 16 ∗
       ptsToUninit (p + 140#64) 4 ∗ ptsToUninit (p + 144#64) 4 ∗ ptsToUninit (p + 148#64) 8 ∗
       ptsToUninit (p + 156#64) 224) := by
  have s1 := ptsToUninit_add (addr := p) (m := 120) (n := 260) (by decide)
  have s2 := ptsToUninit_add (addr := p + 120#64) (m := 4) (n := 256) (by decide)
  have s3 := ptsToUninit_add (addr := p + 124#64) (m := 16) (n := 240) (by decide)
  have s4 := ptsToUninit_add (addr := p + 140#64) (m := 4) (n := 236) (by decide)
  have s5 := ptsToUninit_add (addr := p + 144#64) (m := 4) (n := 232) (by decide)
  have s6 := ptsToUninit_add (addr := p + 148#64) (m := 8) (n := 224) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6
  rw [s1, s2, s3, s4, s5, s6]

private theorem sret_split_err (p : BitVec 64) :
    ptsToUninit p 0x58 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 16 ∗
       ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 32) := by
  have s1 := ptsToUninit_add (addr := p) (m := 4) (n := 84) (by decide)
  have s2 := ptsToUninit_add (addr := p + 4#64) (m := 4) (n := 80) (by decide)
  have s3 := ptsToUninit_add (addr := p + 8#64) (m := 16) (n := 64) (by decide)
  have s4 := ptsToUninit_add (addr := p + 24#64) (m := 32) (n := 32) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at s1 s2 s3 s4
  rw [s1, s2, s3, s4]

private theorem bupd_forget_entry_alloca (p : BitVec 64) (c1 c2 : BitVec 32) (a1 a2 : BitVec 64) :
    (ptsToUninit p 120 ∗ ptsToU32 (p + 120#64) .full c1 ∗
      ptsToU64 (p + 124#64) .full a1 ∗ ptsToU64 ((p + 124#64) + 8#64) .full a2 ∗
      ptsToUninit (p + 140#64) 4 ∗ ptsToU32 (p + 144#64) .full c2 ∗
      ptsToUninit (p + 148#64) 8 ∗ ptsToUninit (p + 156#64) 224) ⊢ |==> ptsToUninit p 380 := by
  have f1 : ptsToU32 (p + 120#64) .full c1 ⊢ |==> ptsToUninit (p + 120#64) 4 :=
    ptsTo_uninit_of_full (p + 120#64) (leBytes32 c1)
  have f2 : ptsToU64 (p + 124#64) .full a1 ∗ ptsToU64 ((p + 124#64) + 8#64) .full a2 ⊢
      |==> ptsToUninit (p + 124#64) 16 := by
    rw [ptsToU64_pair_eq]; exact ptsTo_uninit_of_full (p + 124#64) (leBytes64 a1 ++ leBytes64 a2)
  have f3 : ptsToU32 (p + 144#64) .full c2 ⊢ |==> ptsToUninit (p + 144#64) 4 :=
    ptsTo_uninit_of_full (p + 144#64) (leBytes32 c2)
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_pair (bupd_pair f1 f2) f3))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  rw [alloca_split_entry p]; sep_perm

private theorem bupd_forget_entry_alloca_11 (p : BitVec 64) (c1 c2 : BitVec 32) (a1 a2 w : BitVec 64) :
    (ptsToUninit p 120 ∗ ptsToU32 (p + 120#64) .full c1 ∗
      ptsToU64 (p + 124#64) .full a1 ∗ ptsToU64 ((p + 124#64) + 8#64) .full a2 ∗
      ptsToUninit (p + 140#64) 4 ∗ ptsToU32 (p + 144#64) .full c2 ∗
      ptsToU64 (p + 148#64) .full w ∗ ptsToUninit (p + 156#64) 224) ⊢ |==> ptsToUninit p 380 := by
  have f4 : ptsToU64 (p + 148#64) .full w ⊢ |==> ptsToUninit (p + 148#64) 8 :=
    ptsTo_uninit_of_full (p + 148#64) (leBytes64 w)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ f4)
    (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _)))))
  exact Entails.trans (by sep_perm) (bupd_forget_entry_alloca p c1 c2 a1 a2)

/-! ## 3. VDec Branch Proofs: `DuplicatedMessage`, `tooFarInFuture`, & `counter < ck.index` Search -/

private theorem dr_dup_msg_b7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (sretPtr : BitVec 64) (ckIdx counter : BitVec 32)
    (v1 v2 : Val) (v3 : BitVec 64) (v4 v5 : Val) (R : SepProp)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.duplicatedMessage ckIdx counter)) ∗
        ptsToUninit (ab 0) 380 ∗ R ⊢ post []) :
    IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 7
      [.i64 sretPtr, v1, v2, .i64 v3, v4, v5, .i64 (ckIdx.zeroExtend 64), .i64 (counter.zeroExtend 64)]
      (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 0x58 ∗ ptsToUninit (ab 0) 380 ∗ R) tailPost := by
  refine IRReaches.conseq (by rw [sret_split_err sretPtr]; exact Entails.rfl) ?_
  ir_materialize_uninit (sretPtr + 4#64) pad4 hpad4
  ir_materialize_uninit (sretPtr + 24#64) speTail32 hspeTail32
  ir_materialize_uninit (sretPtr + 56#64) outTail32 houtTail32
  ir_blk drConsumeMsgKey_ir_7
  ir_undef u0; ir_undef u1; ir_undef u2; ir_undef u3; ir_undef u4; ir_undef u5; ir_undef u6
  ir_branch_bv hne
  · exfalso; revert hne; decide
  ir_blk drConsumeMsgKey_ir_8
  dsimp only [drErrCallees, calleeEnvOfList]; rw [symAddr_log]
  refine wpOps.conseq (by unfold MaxLogOffCtx; sep_perm) ?_
  ir_steps
  ir_branch_bv hcc
  swap; · exfalso; revert hcc; decide
  refine IRReaches.conseq (by
    rw [ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
  ir_blk drConsumeMsgKey_ir_10
  ir_blk drConsumeMsgKey_ir_62
  refine Entails.trans ?_ hret
  have htag23 : ((0x14#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64) ||| 3#64 =
      speTagBaseWord + BitVec.ofNat 64 23 := by decide
  rw [htag23, show (ckIdx.zeroExtend 64).truncate 32 = ckIdx by bv_omega,
      show (counter.zeroExtend 64).truncate 32 = counter by bv_omega]
  have hp40 :
      (ptsToU64 (sretPtr + 16#64) .full (ckIdx.zeroExtend 64 ||| (counter.zeroExtend 64 <<< 32)) ∗
        ptsTo (sretPtr + 24#64) .full speTail32) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32) := by
    dsimp only [ptsToU64]; rw [leBytes64_or_u32_shl32]
    have ha := ptsTo_append (addr := sretPtr + 16#64) (dq := .full)
      (bs1 := leBytes32 ckIdx ++ leBytes32 counter) (bs2 := speTail32) (by simp [hspeTail32])
    rw [show (leBytes32 ckIdx ++ leBytes32 counter).length = 8 by simp,
        show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega] at ha
    rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega]; exact ha.symm
  sep_rw [Entails.of_eq hp40]
  have hpack :
      (ptsToU32 sretPtr .full 2#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 23) ∗
        ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32) ∗
        ptsTo (sretPtr + 56#64) .full outTail32) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.duplicatedMessage ckIdx counter)) := by
    dsimp only [ConsumeMessageKeyResultOwn, SignalProtocolErrorOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ outTail32)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, hpad4, houtTail32⟩, emp_sepConj]
    have hspe :
        (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 23) ∗
          ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32)) ⊢
        ∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv (.duplicatedMessage ckIdx counter)⌝ ∗
          SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv := by
      refine Entails.trans ?_ (sepExists_intro _ (.copy 23 (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32)))
      dsimp only [SignalProtocolErrorValOwn]
      rw [pure_eq_emp ⟨speTail32, hspeTail32, rfl⟩, emp_sepConj,
          pure_eq_emp ⟨by bv_omega, rfl, by simp [hspeTail32]⟩, emp_sepConj]; exact Entails.rfl
    sep_rw [hspe]; sep_frame
  sep_rw [hpack]; sep_cancel

private theorem dr_too_far_b11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rsPtr theirEkPtr ckPtr sretPtr : BitVec 64)
    (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (mtReg addrPtr addrLen : BitVec 64) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (R : SepProp)
    (hmax_lt : rs.maxForwardJumps < (counter - ck.index).toNat)
    (hmaxJumps : rs.maxForwardJumps < 2 ^ 64) (hmt : mtReg.truncate 8 = messageTypeByte msgType)
    (hpa36 : mallocPhysCost 36 ≤ physAvail) (hsa36 : mallocSlotsCost 36 ≤ slotsAvail)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.invalidMessage msgType .tooFarInFuture)) ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗
        m.Heap (physAvail - mallocPhysCost 36) (slotsAvail - mallocSlotsCost 36) ∗
        ptsToUninit (ab 0) 380 ∗ R ⊢ post []) :
    IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 11
      [.i64 rsPtr, .i64 ((counter - ck.index).zeroExtend 64), .i64 ckPtr, .i64 mtReg,
       .i64 (ck.index.zeroExtend 64), .i64 (counter.zeroExtend 64), .i64 sretPtr, .i64 theirEkPtr]
      (MaxLogOffCtx pl ∗ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ∗
        RODataAtomLoaded cst16_off190Atom pl ∗ ptsToUninit sretPtr 0x58 ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗ m.Heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 120 ∗ ptsToU32 (ab 0 + 120#64) .full counter ∗
        ptsToU64 (ab 0 + 124#64) .full addrPtr ∗ ptsToU64 ((ab 0 + 124#64) + 8#64) .full addrLen ∗
        ptsToUninit (ab 0 + 140#64) 4 ∗ ptsToU32 (ab 0 + 144#64) .full ck.index ∗
        ptsToUninit (ab 0 + 148#64) 8 ∗ ptsToUninit (ab 0 + 156#64) 224 ∗ R) tailPost := by
  have hsp32 : ptsToUninit (sretPtr + 24#64) 32 =
      (ptsToUninit (sretPtr + 24#64) 16 ∗ ptsToUninit (sretPtr + 40#64) 1 ∗ ptsToUninit (sretPtr + 41#64) 15) := by
    have s1 := ptsToUninit_add (addr := sretPtr + 24#64) (m := 16) (n := 16) (by decide)
    have s2 := ptsToUninit_add (addr := sretPtr + 40#64) (m := 1) (n := 15) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at s1 s2; rw [s1, s2]
  refine IRReaches.conseq (by rw [sret_split_err sretPtr, hsp32]; exact Entails.rfl) ?_
  ir_materialize_uninit (sretPtr + 4#64) pad4 hpad4
  ir_materialize_uninit (sretPtr + 41#64) tail15 htail15
  ir_materialize_uninit (sretPtr + 56#64) outTail32 houtTail32
  refine IRReaches.conseq (P' := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
  unfold RatchetStateOwn; rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun padRs => ?_
  rw [sepConj_assoc]; refine IRReaches.pure_left fun ⟨hrs176, hpadRs⟩ => ?_
  ir_blk drConsumeMsgKey_ir_11
  ir_branch_bv hcs
  · exfalso
    have hle : ((counter - ck.index).zeroExtend 64).toNat ≤ (BitVec.ofNat 64 rs.maxForwardJumps).toNat := by
      simp only [decide_eq_true_eq] at hcs; exact BitVec.le_def.mp hcs
    rw [ofNat64_toNat hmaxJumps] at hle
    have hz : ((counter - ck.index).zeroExtend 64).toNat = (counter - ck.index).toNat := by bv_omega
    omega
  have hrepack_rs :
      (VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
        ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
        ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (rsPtr + 0xac#64) .full padRs) ⊢
      RatchetStateOwn m.Block rsPtr .full rs := by
    unfold RatchetStateOwn; refine Entails.trans ?_ (sepExists_intro _ padRs)
    rw [pure_eq_emp ⟨hrs176, hpadRs⟩, emp_sepConj]; exact Entails.rfl
  refine IRReaches.bupd (by
    sep_rw [hrepack_rs]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
      (bupd_forget_entry_alloca_11 (ab 0) counter ck.index addrPtr addrLen ((counter - ck.index).zeroExtend 64)))
      (bupd_frame_r _ _))) ?_
  ir_blk drConsumeMsgKey_ir_12
  dsimp only [drErrCallees, calleeEnvOfList]; rw [symAddr_log]
  refine wpOps.conseq (by unfold MaxLogOffCtx; sep_perm) ?_; ir_steps
  ir_branch_bv hz0; swap; · exfalso; revert hz0; decide
  ir_blk drConsumeMsgKey_ir_14
  apply wpOps_call0 (sym := 2) (spec := abiCallSpec 0 0 rustNoAllocShimSpec)
  · rfl
  · ir_abi_simp; dsimp only [rustNoAllocShimSpec]; exact Entails.trans (by sep_perm) (Entails.of_eq (emp_sepConj _).symm)
  ir_abi_simp; dsimp only [rustNoAllocShimSpec]; ir_steps
  apply wpOps_call1 (sym := 0) (spec := abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
  · exact ⟨physAvail, slotsAvail, rfl⟩
  · ir_abi_simp; dsimp only [rdlAllocSpec]
    exact sepPure_frame_intro ⟨by decide, by decide, by decide, by decide, hpa36, hsa36⟩ (by sep_perm)
  intro strBuf; ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, rdlAllocSpec]
  rw [sepConj_assoc]; refine wpOps.pure_left fun ⟨hstrNe, _, _, hstrBnd⟩ => ?_
  ir_steps; ir_branch_bv hoom
  · exfalso; simp only [beq_iff_eq] at hoom; exact hstrNe hoom
  have hro292_open : RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ⊢
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id) .discarded
        (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id + 16#64) .discarded
        ((lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 16).take 16) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id + 32#64) .discarded
        (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 32) := by
    have hsp : lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes =
        lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16 ++
        (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 16).take 16 ++
        lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 32 := by decide
    refine Entails.trans (roDataAtomLoaded_noRelocs rfl (by decide)) ?_
    conv => lhs; rw [hsp]
    rw [ptsTo_append (by decide), ptsTo_append (by decide)]
    simp only [show (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16).length = 16 by decide,
      show (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16 ++
        (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 16).take 16).length = 32 by decide]
    sep_perm
  have hro190_open : RODataAtomLoaded cst16_off190Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes :=
    roDataAtomLoaded_noRelocs rfl (by decide)
  rw [show (BitVec.zeroExtend 64 36#32).toNat = 36 from rfl] at *
  rw [ptsToUninit_add (addr := strBuf) (m := 32) (n := 4) (by decide)]
  refine IRReaches.conseq (by sep_rw [hro292_open, hro190_open]; exact Entails.rfl) ?_
  ir_blk drConsumeMsgKey_ir_15
  rw [symAddr_292]
  refine wpOps_step ⟨.discarded, lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16,
    (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 16).take 16, _, by decide, by decide,
    by sep_perm, ?_⟩
  refine wpOps_storePairQ_uninit_at (addr := strBuf) rfl rfl rfl (by sep_perm) ?_; ir_steps
  rw [symAddr_190]
  refine wpOps_loadQ_at (addr := pl.atomAddr cst16_off190Atom.id) (dq := .discarded) (bs := cst16_off190Atom.bytes)
    rfl (by decide) (by sep_perm) ?_; ir_steps
  ir_blk drConsumeMsgKey_ir_62
  refine Entails.trans ?_ hret
  have hmt8 : ((mtReg.truncate 32).zeroExtend 64).truncate 8 = messageTypeByte msgType := by
    rw [← hmt]; bv_omega
  rw [hmt8, cst16_off190_eq, ← ptsToU64_pair_eq (sretPtr + 8#64),
      show BitVec.zeroExtend 64 36#32 = 36#64 from rfl]
  let bs1 := leBytes128 (word128OfBytesLE (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16) 0)
  let bs2 := leBytes128 (word128OfBytesLE ((lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 16).take 16) 0)
  let strBs := (bs1 ++ bs2) ++ leBytes32 ((0x7574#32 &&& 0xffff#32) ||| 0x65720000#32)
  have hstr_merge :
      (ptsTo strBuf .full bs1 ∗ ptsTo (strBuf + 16#64) .full bs2 ∗
        ptsToU32 (strBuf + 32#64) .full ((0x7574#32 &&& 0xffff#32) ||| 0x65720000#32)) =
      ptsTo strBuf .full strBs := by
    have h1 := ptsTo_append (addr := strBuf) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by simp [bs1, bs2])
    have h2 := ptsTo_append (addr := strBuf) (dq := .full) (bs1 := bs1 ++ bs2)
      (bs2 := leBytes32 ((0x7574#32 &&& 0xffff#32) ||| 0x65720000#32)) (by simp [bs1, bs2])
    simp only [show bs1.length = 16 by simp [bs1], show (bs1 ++ bs2).length = 32 by simp [bs1, bs2]] at h1 h2
    dsimp only [ptsToU32, strBs]; rw [← sepConj_assoc, ← h1, ← h2]
  have hvec :
      (ptsToU64 ((sretPtr + 8#64) + 8#64) .full 36#64 ∗ ptsToU64 (sretPtr + 24#64) .full strBuf ∗
        ptsToU64 ((sretPtr + 24#64) + 8#64) .full 36#64 ∗ ptsTo strBuf .full strBs ∗ m.Block strBuf 36) ⊢
      RustVecU8Own m.Block ((sretPtr + 8#64) + 8#64) .full strBs := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 36)
    refine Entails.trans ?_ (sepExists_intro _ strBuf)
    have h36_ne0 : ¬ (36 : Nat) = 0 := by decide
    have hstr_len : strBs.length = 36 := by simp [strBs, bs1, bs2]
    simp only [h36_ne0, hstr_len, Nat.sub_self, BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte, ptsToUninit_zero]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl _, by decide, hstrNe, hstrBnd⟩, emp_sepConj]; sep_perm
  have ht16 :
      (ptsToU8 (sretPtr + 40#64) .full (messageTypeByte msgType) ∗ ptsTo (sretPtr + 41#64) .full tail15) =
      ptsTo ((sretPtr + 8#64) + 32#64) .full (messageTypeByte msgType :: tail15) := by
    dsimp only [ptsToU8]
    have ha := ptsTo_append (addr := sretPtr + 40#64) (dq := .full)
      (bs1 := [messageTypeByte msgType]) (bs2 := tail15) (by simp [htail15])
    rw [List.length_singleton, show (sretPtr + 40#64) + 1#64 = sretPtr + 41#64 by bv_omega] at ha
    rw [show (sretPtr + 8#64) + 32#64 = sretPtr + 40#64 by bv_omega]; exact ha.symm
  have hpack :
      (ptsToU32 sretPtr .full 2#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 24) ∗
        RustVecU8Own m.Block ((sretPtr + 8#64) + 8#64) .full strBs ∗
        ptsTo ((sretPtr + 8#64) + 32#64) .full (messageTypeByte msgType :: tail15) ∗
        ptsTo (sretPtr + 56#64) .full outTail32) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.invalidMessage msgType .tooFarInFuture)) := by
    dsimp only [ConsumeMessageKeyResultOwn, SignalProtocolErrorOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ outTail32)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, hpad4, houtTail32⟩, emp_sepConj]
    have hspe :
        (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 24) ∗
          RustVecU8Own m.Block ((sretPtr + 8#64) + 8#64) .full strBs ∗
          ptsTo ((sretPtr + 8#64) + 32#64) .full (messageTypeByte msgType :: tail15)) ⊢
        ∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv (.invalidMessage msgType .tooFarInFuture)⌝ ∗
          SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv := by
      refine Entails.trans ?_ (sepExists_intro _ (.withString 24 strBs (messageTypeByte msgType :: tail15)))
      dsimp only [SignalProtocolErrorValOwn]
      rw [pure_eq_emp ⟨strBs, tail15, htail15, rfl⟩, emp_sepConj,
          pure_eq_emp ⟨by bv_omega, rfl, by simp [htail15]⟩, emp_sepConj]; exact Entails.rfl
    sep_rw [hspe]; sep_frame
  sep_rw [Entails.of_eq hstr_merge, hvec, Entails.of_eq ht16, hpack]; sep_cancel

private theorem alloca_split_found (p : BitVec 64) :
    ptsToUninit p 380 =
      (ptsToUninit p 36 ∗ ptsToUninit (p + 36#64) 8 ∗ ptsToUninit (p + 44#64) 16 ∗
       ptsToUninit (p + 60#64) 8 ∗ ptsToUninit (p + 68#64) 4 ∗ ptsToUninit (p + 72#64) 4 ∗
       ptsToUninit (p + 76#64) 8 ∗ ptsToUninit (p + 84#64) 16 ∗ ptsToUninit (p + 100#64) 56 ∗
       ptsToUninit (p + 156#64) 16 ∗ ptsToUninit (p + 172#64) 48 ∗ ptsToUninit (p + 220#64) 32 ∗
       ptsToUninit (p + 252#64) 16 ∗ ptsToUninit (p + 268#64) 112) := by
  have h := fun (q : BitVec 64) (a b : Nat) (hab : a + b ≤ 2 ^ 64) =>
    ptsToUninit_add (addr := q) (m := a) (n := b) hab
  rw [h p 36 344 (by decide), h (p + 36#64) 8 336 (by decide),
      h ((p + 36#64) + 8#64) 16 320 (by decide), h (((p + 36#64) + 8#64) + 16#64) 8 312 (by decide),
      h ((((p + 36#64) + 8#64) + 16#64) + 8#64) 4 308 (by decide),
      h (((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) 4 304 (by decide),
      h ((((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) 8 296 (by decide),
      h (((((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) 16 280 (by decide),
      h ((((((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) 56 224 (by decide),
      h (((((((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) 16 208 (by decide),
      h ((((((((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) + 16#64) 48 160 (by decide),
      h (((((((((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) + 16#64) + 48#64) 32 128 (by decide),
      h ((((((((((((p + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) + 16#64) + 48#64) + 32#64) 16 112 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem sret_split_found (p : BitVec 64) :
    ptsToUninit p 0x58 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 0x8#64) 16 ∗ ptsToUninit (p + 0x18#64) 2 ∗
       ptsToUninit (p + 0x1a#64) 1 ∗ ptsToUninit (p + 0x1b#64) 4 ∗ ptsToUninit (p + 0x1f#64) 1 ∗
       ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 2 ∗ ptsToUninit (p + 0x2a#64) 1 ∗
       ptsToUninit (p + 0x2b#64) 8 ∗ ptsToUninit (p + 0x33#64) 8 ∗ ptsToUninit (p + 0x3b#64) 8 ∗
       ptsToUninit (p + 0x43#64) 1 ∗ ptsToUninit (p + 0x44#64) 4 ∗ ptsToUninit (p + 0x48#64) 3 ∗
       ptsToUninit (p + 0x4b#64) 8 ∗ ptsToUninit (p + 0x53#64) 1 ∗ ptsToUninit (p + 0x54#64) 4) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun q a b h => ptsToUninit_add h
  rw [show (0x58 : Nat) = 8 + (16 + (2 + (1 + (4 + (1 + (8 + (2 + (1 + (8 + (8 + (8 + (1 + (4 + (3 + (8 + (1 + 4)))))))))))))))) from rfl]
  repeat (rw [sp _ _ _ (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 400000 in
private theorem dr_lt_found_sret_b59 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr sretPtr sBuf : BitVec 64) (dqEk : Dfrac)
    (theirEk : PublicKey) (k : MessageKeyGenerator) (sCap : Nat)
    (v7 v8 v9 iLen : BitVec 64) (tail3 : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (R : SepProp)
    (htail3 : tail3.length = 3)
    (hsCap_ne0 : ¬ sCap = 0) (hsLe : k.seed.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗
        ptsToUninit (ab 0) 380 ∗ R ⊢ post []) :
    let wCap := BitVec.ofNat 64 sCap
    let wLen := BitVec.ofNat 64 k.seed.length
    let x22 := (wCap >>> 24) ||| (sBuf <<< 40)
    let w23 := (sBuf >>> 24).truncate 32
    let b15 := sBuf.extractLsb' 56 8
    IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 59
      [.i64 (wLen <<< 40), .i64 (x22 >>> 40),
       .i64 (w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)),
       .i64 1#64, .i64 sretPtr, .i64 (wLen >>> 24),
       .i64 (k.counter.zeroExtend 64), .i64 v7, .i64 v8, .i64 v9]
      (ptsToUninit sretPtr 0x58 ∗
        ptsToUninit (ab 0) 36 ∗ ptsToU64 (ab 0 + 36#64) .full iLen ∗
        ptsToUninit (ab 0 + 44#64) 176 ∗ ptsToUninit (ab 0 + 220#64) 32 ∗
        ptsToU64 (ab 0 + 252#64) .full wCap ∗ ptsTo (ab 0 + 260#64) .full tail3 ∗
        ptsToUninit (ab 0 + 263#64) 117 ∗
        ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗
        m.Block sBuf sCap ∗ R) tailPost := by
  intro wCap wLen x22 w23 b15
  have hsp36 : ptsToUninit (ab 0) 36 =
      (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
       ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
       ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4) := by
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun q a b h => ptsToUninit_add h
    rw [show (36 : Nat) = 4 + (8 + (4 + (4 + (8 + (4 + 4))))) from rfl]
    repeat (rw [sp _ _ _ (by decide)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp220 : ptsToUninit (ab 0 + 220#64) 32 =
      (ptsToUninit (ab 0 + 220#64) 7 ∗ ptsToUninit (ab 0 + 227#64) 1 ∗
       ptsToUninit (ab 0 + 228#64) 8 ∗ ptsToUninit (ab 0 + 236#64) 1 ∗
       ptsToUninit (ab 0 + 237#64) 7 ∗ ptsToUninit (ab 0 + 244#64) 2 ∗
       ptsToUninit (ab 0 + 246#64) 1 ∗ ptsToUninit (ab 0 + 247#64) 5) := by
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun q a b h => ptsToUninit_add h
    rw [show (32 : Nat) = 7 + (1 + (8 + (1 + (7 + (2 + (1 + 5)))))) from rfl]
    repeat (rw [sp _ _ _ (by decide)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine IRReaches.conseq (by rw [hsp36, hsp220, sret_split_found sretPtr]; exact Entails.rfl) ?_
  ir_materialize_uninit (ab 0) g0 hg0
  ir_materialize_uninit (ab 0 + 4#64) g4 hg4
  ir_materialize_uninit (ab 0 + 16#64) g16 hg16
  ir_materialize_uninit (ab 0 + 20#64) g20 hg20
  ir_materialize_uninit (ab 0 + 32#64) g32 hg32
  ir_materialize_uninit (ab 0 + 220#64) g220 hg220
  ir_materialize_uninit (ab 0 + 228#64) g228 hg228
  ir_materialize_uninit (ab 0 + 236#64) g236 hg236
  ir_materialize_uninit (ab 0 + 244#64) g244 hg244
  ir_materialize_uninit (ab 0 + 246#64) g246 hg246
  ir_blk drConsumeMsgKey_ir_59
  ir_branch_bv heq2
  · exfalso; revert heq2; decide
  have hg220_sp1 : ptsTo (ab 0 + 220#64) .full g220 =
      (ptsTo (ab 0 + 220#64) .full (g220.take 4) ∗ ptsTo (ab 0 + 224#64) .full (g220.drop 4)) := by
    have ha := ptsTo_append (addr := ab 0 + 220#64) (dq := .full) (bs1 := g220.take 4) (bs2 := g220.drop 4) (by simp [hg220])
    simp only [List.take_append_drop, List.length_take, hg220, show min 4 7 = 4 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
  have hg220_sp2 : ptsTo (ab 0 + 220#64) .full g220 =
      (ptsTo (ab 0 + 220#64) .full (g220.take 3) ∗ ptsTo (ab 0 + 223#64) .full (g220.drop 3)) := by
    have ha := ptsTo_append (addr := ab 0 + 220#64) (dq := .full) (bs1 := g220.take 3) (bs2 := g220.drop 3) (by simp [hg220])
    simp only [List.take_append_drop, List.length_take, hg220, show min 3 7 = 3 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
  have hsbuf_eq : (x22 >>> 40) ||| ((w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)) <<< 24) = sBuf :=
    (split_q16_3shift wCap sBuf).2.2
  ir_sep_rw [hg220_sp1]
  refine IRReaches.step rfl ?_; dsimp only [VDec.IR.wpBlock, drConsumeMsgKey_ir_60]
  ir_steps
  -- Re-split ab 0 + 220..227 as 3 + 4 for the overlapping W32 load at ab 0 + 223
  have hg220_resplit : (ptsTo (ab 0 + 220#64) .full (g220.take 4) ∗ ptsTo (ab 0 + 224#64) .full (g220.drop 4)) ⊢
      (ptsTo (ab 0 + 220#64) .full (g220.take 3) ∗ ptsTo (ab 0 + 223#64) .full (g220.drop 3)) :=
    Entails.of_eq (hg220_sp1.symm.trans hg220_sp2)
  ir_sep_apply hg220_resplit
  ir_steps
  ir_blk drConsumeMsgKey_ir_61
  -- Forget all materialized/written alloca slots back to ptsToUninit (ab 0) 380
  have hfg_ab :
      (ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 4#64) .full g4 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
        ptsTo (ab 0 + 16#64) .full g16 ∗ ptsTo (ab 0 + 20#64) .full g20 ∗
        ptsToUninit (ab 0 + 28#64) 4 ∗ ptsTo (ab 0 + 32#64) .full g32 ∗
        ptsToU64 (ab 0 + 36#64) .full iLen ∗ ptsToUninit (ab 0 + 44#64) 176 ∗
        ptsTo (ab 0 + 220#64) .full (g220.take 3) ∗ ptsTo (ab 0 + 223#64) .full (g220.drop 3) ∗
        ptsToUninit (ab 0 + 227#64) 1 ∗ ptsTo (ab 0 + 228#64) .full g228 ∗
        ptsTo (ab 0 + 236#64) .full g236 ∗ ptsToUninit (ab 0 + 237#64) 7 ∗
        ptsTo (ab 0 + 244#64) .full g244 ∗ ptsTo (ab 0 + 246#64) .full g246 ∗
        ptsToUninit (ab 0 + 247#64) 5 ∗ ptsToU64 (ab 0 + 252#64) .full wCap ∗
        ptsTo (ab 0 + 260#64) .full tail3 ∗ ptsToUninit (ab 0 + 263#64) 117) ⊢
      |==> ptsToUninit (ab 0) 380 := by
    have fg := fun (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hl : bs.length = n) =>
      (hl ▸ ptsTo_uninit_of_full p bs : ptsTo p .full bs ⊢ |==> ptsToUninit p n)
    have h220f : ptsTo (ab 0 + 220#64) .full (g220.take 3) ∗ ptsTo (ab 0 + 223#64) .full (g220.drop 3) ⊢
        |==> ptsToUninit (ab 0 + 220#64) 7 := by
      rw [← hg220_sp2]; exact fg _ g220 7 hg220
    have hall := bupd_pair (fg (ab 0) g0 4 hg0) (bupd_pair (fg (ab 0 + 4#64) g4 8 hg4)
      (bupd_pair (fg (ab 0 + 16#64) g16 4 hg16) (bupd_pair (fg (ab 0 + 20#64) g20 8 hg20)
      (bupd_pair (fg (ab 0 + 32#64) g32 4 hg32) (bupd_pair (fg (ab 0 + 36#64) (leBytes64 iLen) 8 (by simp))
      (bupd_pair h220f (bupd_pair (fg (ab 0 + 228#64) g228 8 hg228) (bupd_pair (fg (ab 0 + 236#64) g236 1 hg236)
      (bupd_pair (fg (ab 0 + 244#64) g244 2 hg244) (bupd_pair (fg (ab 0 + 246#64) g246 1 hg246)
      (bupd_pair (fg (ab 0 + 252#64) (leBytes64 wCap) 8 (by simp)) (fg (ab 0 + 260#64) tail3 3 htail3))))))))))))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun q a b h => ptsToUninit_add h
    conv => rhs; rw [show (380 : Nat) = 36 + (8 + (176 + (32 + (8 + (3 + 117))))) from rfl]
    repeat (conv => rhs; rw [sp _ _ _ (by decide)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hsp36, hsp220]; sep_perm
  ir_sep_apply hfg_ab
  ir_blk drConsumeMsgKey_ir_62
  refine Entails.trans ?_ hret
  -- Reassemble sretPtr into ConsumeMessageKeyResultOwn (.ok (.seed k))
  have hlen8 :
      (ptsToU16 (sretPtr + 0x18#64) .full (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ∗
        ptsToU8 (sretPtr + 0x1a#64) .full (BitVec.truncate 8 (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)) ∗
        ptsToU32 (sretPtr + 0x1b#64) .full (BitVec.truncate 32 (wLen >>> 24)) ∗
        ptsToU8 (sretPtr + 0x1f#64) .full (BitVec.truncate 8 ((wLen >>> 24) >>> 32))) =
      ptsToU64 (sretPtr + 0x18#64) .full wLen := by
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    rw [← reassemble_seed_len_bytes wLen]
    have h1 := ptsTo_append (addr := sretPtr + 0x18#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)))
      (bs2 := [BitVec.truncate 8 (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)]) (by simp)
    have h2 := ptsTo_append (addr := sretPtr + 0x18#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)])
      (bs2 := leBytes32 (BitVec.truncate 32 (wLen >>> 24))) (by simp)
    have h3 := ptsTo_append (addr := sretPtr + 0x18#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)] ++
        leBytes32 (BitVec.truncate 32 (wLen >>> 24)))
      (bs2 := [BitVec.truncate 8 ((wLen >>> 24) >>> 32)]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, List.length_singleton,
      AtomSep.Pure.leBytes32_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    rw [h3, h2, h1]; sep_perm
  have h0_sp : ∀ (a b : BitVec 32) (p : BitVec 64),
      ptsToU64 p .full (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
        (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
    intro a b p; dsimp only [ptsToU64, ptsToU32]; rw [leBytes64_or_u32_shl32]
    have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 a) (bs2 := leBytes32 b) (by simp)
    simpa only [AtomSep.Pure.leBytes32_length] using ha
  have hctr32 : (k.counter.zeroExtend 64).truncate 32 = k.counter := by bv_omega
  have hsvec :
      (ptsToU64 (sretPtr + 0x8#64) .full wCap ∗ ptsToU64 ((sretPtr + 0x8#64) + 8#64) .full sBuf ∗
        ptsToU64 (sretPtr + 0x18#64) .full wLen ∗ ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗ m.Block sBuf sCap) ⊢
      RustVecU8Own m.Block (sretPtr + 8#64) .full k.seed := by
    dsimp only [RustVecU8Own, wCap, wLen]
    refine Entails.trans ?_ (sepExists_intro _ sCap)
    refine Entails.trans ?_ (sepExists_intro _ sBuf)
    simp only [hsCap_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hsLe, hs63, hsNe, hsBnd⟩, emp_sepConj]; sep_perm
  have htail52 : ∀ (b24 : BitVec 32) (b28 : BitVec 16) (b2a : BitVec 8) (b2b b33 b3b : BitVec 64)
      (b43 : BitVec 8) (b44 : List (BitVec 8)) (b47 : BitVec 32) (b4b : BitVec 64)
      (b53 : BitVec 8) (b54 : BitVec 32), b44.length = 3 →
      ∃ tail52 : List (BitVec 8), tail52.length = 52 ∧
      (ptsToU32 (sretPtr + 0x24#64) .full b24 ∗ ptsToU16 (sretPtr + 0x28#64) .full b28 ∗
        ptsToU8 (sretPtr + 0x2a#64) .full b2a ∗ ptsToU64 (sretPtr + 0x2b#64) .full b2b ∗
        ptsToU64 (sretPtr + 0x33#64) .full b33 ∗ ptsToU64 (sretPtr + 0x3b#64) .full b3b ∗
        ptsToU8 (sretPtr + 0x43#64) .full b43 ∗ ptsTo (sretPtr + 0x44#64) .full b44 ∗
        ptsToU32 (sretPtr + 0x47#64) .full b47 ∗ ptsToU64 (sretPtr + 0x4b#64) .full b4b ∗
        ptsToU8 (sretPtr + 0x53#64) .full b53 ∗ ptsToU32 (sretPtr + 0x54#64) .full b54) =
      ptsTo (sretPtr + 0x24#64) .full tail52 := by
    intro b24 b28 b2a b2b b33 b3b b43 b44 b47 b4b b53 b54 hb44
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    refine ⟨leBytes32 b24 ++ (leBytes16 b28 ++ ([b2a] ++ (leBytes64 b2b ++ (leBytes64 b33 ++
      (leBytes64 b3b ++ ([b43] ++ (b44 ++ (leBytes32 b47 ++ (leBytes64 b4b ++ ([b53] ++ leBytes32 b54)))))))))),
      by simp [hb44], ?_⟩
    have m_ap : ∀ (p q : BitVec 64) (a b : List (BitVec 8)),
        q = p + BitVec.ofNat 64 a.length → a.length + b.length ≤ 2 ^ 64 →
        (ptsTo p .full a ∗ ptsTo q .full b) = ptsTo p .full (a ++ b) := by
      intro p q a b hq hle; subst hq; exact (ptsTo_append hle).symm
    rw [m_ap (sretPtr + 0x53#64) (sretPtr + 0x54#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        m_ap (sretPtr + 0x4b#64) (sretPtr + 0x53#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        m_ap (sretPtr + 0x47#64) (sretPtr + 0x4b#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        m_ap (sretPtr + 0x44#64) (sretPtr + 0x47#64) _ _ (by simp [hb44, BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x43#64) (sretPtr + 0x44#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x3b#64) (sretPtr + 0x43#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x33#64) (sretPtr + 0x3b#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x2b#64) (sretPtr + 0x33#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x2a#64) (sretPtr + 0x2b#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x28#64) (sretPtr + 0x2a#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x24#64) (sretPtr + 0x28#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hb44])]
  simp only [show (40 % 64 : Nat) = 40 from rfl, show BitVec.truncate 32 (OfNat.ofNat 1 : BitVec 64) = 1#32 from rfl,
    hsbuf_eq, hctr32]
  rw [h0_sp 1#32, h0_sp k.counter]
  rw [show (sretPtr + OfNat.ofNat 32) + 4#64 = sretPtr + 0x24#64 by bv_omega]
  obtain ⟨tail52, ht52, htail_eq⟩ := htail52
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE g16 0)))
    (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE g244 0)))
    (BitVec.truncate 8 (BitVec.zeroExtend 32 (g246.headD 0#8)))
    (word64OfBytesLE g20 0) iLen (word64OfBytesLE g228 0)
    (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (g236.headD 0#8))))
    ((leBytes32 (word32OfBytesLE (g220.take 4) 0)).take 3)
    (word32OfBytesLE (g220.drop 3) 0)
    (word64OfBytesLE g4 0)
    (BitVec.truncate 8 (BitVec.zeroExtend 64 (word32OfBytesLE g0 0)))
    (BitVec.truncate 32 v9) (by simp)
  have hpack_ok : ∀ (p4 : BitVec 32),
      (ptsToU32 sretPtr .full 1#32 ∗ ptsToU32 (sretPtr + 4#64) .full p4 ∗
        RustVecU8Own m.Block (sretPtr + 8#64) .full k.seed ∗
        ptsToU32 (sretPtr + 0x20#64) .full k.counter ∗
        ptsTo (sretPtr + 0x24#64) .full tail52) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) := by
    intro p4
    dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 p4))
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, by simp, ht52⟩, emp_sepConj]; sep_perm
  have hlen8_e : _ ⊢ ptsToU64 (sretPtr + 0x18#64) .full wLen := Entails.of_eq hlen8
  have htail_e : _ ⊢ ptsTo (sretPtr + 0x24#64) .full tail52 := Entails.of_eq htail_eq
  sep_rw [hlen8_e, hsvec, htail_e,
    hpack_ok (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE g32 0)))]; sep_cancel

set_option maxHeartbeats 400000 in
private theorem dr_lt_found_b50 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (_rsPtr theirEkPtr sretPtr elemPtr mkBuf : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (ch : ReceiverChain) (k : MessageKeyGenerator)
    (pos mkCap pa sa : Nat) (ckIdx counter : BitVec 32)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (R R' : SepProp)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64) (helem24 : (elemPtr + 48#64).toNat + 24 ≤ 2 ^ 64)
    (hmkCap_ne0 : ¬ mkCap = 0) (hmkLe : ch.messageKeys.length ≤ mkCap)
    (hmk63 : mkCap < 2 ^ 63) (hmk104_63 : 104 * mkCap < 2 ^ 63)
    (hmkNz : mkBuf ≠ 0#64) (hmkAl : mkBuf.toNat % 8 = 0) (hmkBnd : mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64)
    (hpos_lt : pos < ch.messageKeys.length) (hseed_ne : k.seed ≠ [])
    (hrepack_rs :
      ProtoChainOwn m.Block elemPtr .full
        (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx pos }) ∗ R ⊢ R')
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗
        m.Heap pa sa ∗ R' ∗ ptsToUninit (ab 0) 380 ⊢ post []) :
    let mkPtr := mkBuf + BitVec.ofNat 64 (104 * pos)
    let remB := BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1 - pos))
    IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 50
      [.i64 (mkPtr + 0x38#64), .i64 sretPtr, .i64 remB,
       .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 elemPtr,
       .i64 (ckIdx.zeroExtend 64), .i64 (counter.zeroExtend 64)]
      (ptsToUninit sretPtr 0x58 ∗ ptsToUninit (ab 0) 380 ∗ m.Heap pa sa ∗
        ProtoMessageKeyOwn m.Block mkPtr .full (.ofGenerator k) ∗
        ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.map .ofGenerator).take pos) ∗
        ProtoMessageKeySliceOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * (pos + 1))) .full
          ((ch.messageKeys.map .ofGenerator).drop (pos + 1)) ∗
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap) ∗
        RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
        RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
        ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey) ∗
        R) tailPost := by
  intro mkPtr remB
  -- Unfold matched ProtoMessageKeyOwn and its 4 RustVecU8Own fields
  refine IRReaches.conseq (P' := ProtoMessageKeyOwn m.Block mkPtr .full (.ofGenerator k) ∗ _) (by sep_perm) ?_
  unfold ProtoMessageKeyOwn ProtoMessageKeyData.ofGenerator
  rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun padMk => ?_
  rw [sepConj_assoc]; refine IRReaches.pure_left fun ⟨hmk104, hpadMk⟩ => ?_
  have hunf_c : RustVecU8Own m.Block mkPtr .full [] =
      (∃ₛ cCap cBuf, ⌜mkPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ cCap ∧ cCap < 2 ^ 63 ∧ cBuf ≠ 0#64 ∧ cBuf.toNat + cCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 mkPtr .full (BitVec.ofNat 64 cCap) ∗ ptsToU64 (mkPtr + 8#64) .full cBuf ∗
        ptsToU64 (mkPtr + 16#64) .full 0#64 ∗
        (if cCap = 0 then emp else ptsTo cBuf .full [] ∗ (if Dfrac.full = .full then ptsToUninit (cBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (cCap - 0) ∗ m.Block cBuf cCap else emp))) := rfl
  have hunf_m : RustVecU8Own m.Block (mkPtr + 24#64) .full [] =
      (∃ₛ mCap mBuf, ⌜(mkPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ mCap ∧ mCap < 2 ^ 63 ∧ mBuf ≠ 0#64 ∧ mBuf.toNat + mCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (mkPtr + 24#64) .full (BitVec.ofNat 64 mCap) ∗ ptsToU64 (mkPtr + 32#64) .full mBuf ∗
        ptsToU64 (mkPtr + 40#64) .full 0#64 ∗
        (if mCap = 0 then emp else ptsTo mBuf .full [] ∗ (if Dfrac.full = .full then ptsToUninit (mBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (mCap - 0) ∗ m.Block mBuf mCap else emp))) := by
    dsimp only [RustVecU8Own]; simp only [List.length_nil, Nat.sub_zero, BitVec.add_assoc, BitVec.reduceAdd]
  have hunf_i : RustVecU8Own m.Block (mkPtr + 48#64) .full [] =
      (∃ₛ iCap iBuf, ⌜(mkPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ iCap ∧ iCap < 2 ^ 63 ∧ iBuf ≠ 0#64 ∧ iBuf.toNat + iCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (mkPtr + 48#64) .full (BitVec.ofNat 64 iCap) ∗ ptsToU64 (mkPtr + 56#64) .full iBuf ∗
        ptsToU64 (mkPtr + 64#64) .full 0#64 ∗
        (if iCap = 0 then emp else ptsTo iBuf .full [] ∗ (if Dfrac.full = .full then ptsToUninit (iBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (iCap - 0) ∗ m.Block iBuf iCap else emp))) := by
    dsimp only [RustVecU8Own]; simp only [List.length_nil, Nat.sub_zero, BitVec.add_assoc, BitVec.reduceAdd]
  have hunf_s : RustVecU8Own m.Block (mkPtr + 72#64) .full k.seed =
      (∃ₛ sCap sBuf, ⌜(mkPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ k.seed.length ≤ sCap ∧ sCap < 2 ^ 63 ∧ sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (mkPtr + 72#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (mkPtr + 80#64) .full sBuf ∗
        ptsToU64 (mkPtr + 88#64) .full (BitVec.ofNat 64 k.seed.length) ∗
        (if sCap = 0 then emp else ptsTo sBuf .full k.seed ∗ (if Dfrac.full = .full then ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗ m.Block sBuf sCap else emp))) := by
    dsimp only [RustVecU8Own]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hunf_c]; ir_exists cCap; ir_exists cBuf; ir_pure_left ⟨_, _, hc63, hcNe, _⟩
  ir_sep_rw [hunf_m]; ir_exists mCap; ir_exists mBuf; ir_pure_left ⟨_, _, hm63, hmNe, _⟩
  ir_sep_rw [hunf_i]; ir_exists iCap; ir_exists iBuf; ir_pure_left ⟨_, _, hi63, hiNe, _⟩
  ir_sep_rw [hunf_s]; ir_exists sCap; ir_exists sBuf; ir_pure_left ⟨_, hsLe, hs63, hsNe, hsBnd⟩
  have hseed_pos : 0 < k.seed.length := List.length_pos_of_ne_nil hseed_ne
  have hsCap_ne0 : ¬ sCap = 0 := by omega
  simp only [hsCap_ne0, ↓reduceIte]
  ir_sep_apply (bupd_vec_empty_to_optBlock m.Block cCap cBuf hc63)
  ir_sep_apply (bupd_vec_empty_to_optBlock m.Block mCap mBuf hm63)
  ir_sep_apply (bupd_vec_empty_to_optBlock m.Block iCap iBuf hi63)
  -- Prepare q16 at mkPtr + 72 and split ab 0
  let wCap := BitVec.ofNat 64 sCap
  let wLen := BitVec.ofNat 64 k.seed.length
  let q16 := leBytes64 wCap ++ leBytes64 sBuf
  have hq16_pair : (ptsToU64 (mkPtr + 72#64) .full wCap ∗ ptsToU64 (mkPtr + 80#64) .full sBuf) =
      ptsTo (mkPtr + 72#64) .full q16 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (mkPtr + 72#64) wCap sBuf
  refine IRReaches.conseq (by
    rw [alloca_split_found (ab 0)]; sep_rw [Entails.of_eq hq16_pair]; exact Entails.rfl) ?_
  -- Step B50 up to memmove call
  ir_blk drConsumeMsgKey_ir_50
  -- Pack mkPtr header + relocate trailing slice for memmove(mkPtr, mkPtr + 104, remB)
  obtain ⟨hdr104, hhdr104, hpack_hdr⟩ := pack_mk_hdr104 mkPtr (BitVec.ofNat 64 cCap) cBuf 0#64
    (BitVec.ofNat 64 mCap) mBuf 0#64 (BitVec.ofNat 64 iCap) iBuf 0#64 wLen q16 k.counter padMk
    (by simp [q16]) hpadMk
  have hmk104_eq : mkBuf + BitVec.ofNat 64 (104 * (pos + 1)) = mkPtr + 104#64 := by
    dsimp only [mkPtr]; bv_omega
  rw [hmk104_eq]
  have hreloc := reloc_protoMessageKeySlice m.Block .full
    ((ch.messageKeys.map ProtoMessageKeyData.ofGenerator).drop (pos + 1)) (mkPtr + 104#64) mkPtr (by
      have htn : mkPtr.toNat = mkBuf.toNat + 104 * pos := by dsimp only [mkPtr]; bv_omega
      have hdl : ((ch.messageKeys.map ProtoMessageKeyData.ofGenerator).drop (pos + 1)).length = ch.messageKeys.length - 1 - pos := by
        simp; omega
      rw [hdl]; omega)
  have hdl_len : 104 * ((ch.messageKeys.map ProtoMessageKeyData.ofGenerator).drop (pos + 1)).length =
      104 * (ch.messageKeys.length - 1 - pos) := by simp; omega
  rw [hdl_len] at hreloc
  ir_sep_apply hreloc
  ir_exists tailRaw; ir_pure_left htailRaw_len
  have hbuf_join : (ptsTo mkPtr .full hdr104 ∗ ptsTo (mkPtr + 104#64) .full tailRaw) =
      ptsTo mkPtr .full (hdr104 ++ tailRaw) := by
    have ha := ptsTo_append (addr := mkPtr) (dq := .full) (bs1 := hdr104) (bs2 := tailRaw)
      (by simp [hhdr104, htailRaw_len]; omega)
    simpa only [hhdr104] using ha.symm
  have hpack_hdr_e : _ ⊢ ptsTo mkPtr .full hdr104 := Entails.of_eq hpack_hdr
  have hbuf_join_e : _ ⊢ ptsTo mkPtr .full (hdr104 ++ tailRaw) := Entails.of_eq hbuf_join
  ir_sep_apply hpack_hdr_e
  ir_sep_apply hbuf_join_e
  have hremB_tn : remB.toNat = 104 * (ch.messageKeys.length - 1 - pos) := by
    dsimp only [remB]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_call (memmoveInBufSpec mkPtr (hdr104 ++ tailRaw) 0 104) with mmRet
  swap
  · exact ⟨by bv_omega, by bv_omega, by simp [hhdr104, htailRaw_len, hremB_tn],
      by simp [hhdr104, htailRaw_len, hremB_tn], by rw [hremB_tn]; omega,
      by simp [hhdr104, htailRaw_len]; have htn : mkPtr.toNat = mkBuf.toNat + 104 * pos := (by dsimp only [mkPtr]; bv_omega); omega⟩
  ir_pure_left _
  rw [hremB_tn, ← htailRaw_len]
  obtain ⟨rem104, hrem104, hws⟩ := writeSlice_erase_104 (tailRaw := tailRaw) hhdr104
  rw [hws]
  have hsplit_post : ptsTo mkPtr .full (tailRaw ++ rem104) =
      (ptsTo mkPtr .full tailRaw ∗ ptsTo (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) .full rem104) := by
    have ha := ptsTo_append (addr := mkPtr) (dq := .full) (bs1 := tailRaw) (bs2 := rem104)
      (by simp [htailRaw_len, hrem104]; omega)
    rw [htailRaw_len, show mkPtr + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1 - pos)) =
      mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1)) by dsimp only [mkPtr]; bv_omega] at ha
    exact ha
  ir_sep_rw [hsplit_post]
  -- Restore relocated tail slice & forget rem104 into trailing uninit
  have hrestore : (ptsTo mkPtr .full tailRaw ∗ (ptsTo mkPtr .full tailRaw -∗
      ProtoMessageKeySliceOwn m.Block mkPtr .full ((ch.messageKeys.map .ofGenerator).drop (pos + 1)))) ⊢
      ProtoMessageKeySliceOwn m.Block mkPtr .full ((ch.messageKeys.map .ofGenerator).drop (pos + 1)) :=
    sepImp_mp_symm _ _
  ir_sep_apply hrestore
  have hfg_rem : ptsTo (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) .full rem104 ⊢
      |==> ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) 104 :=
    hrem104 ▸ ptsTo_uninit_of_full _ rem104
  ir_sep_apply hfg_rem
  ir_steps
  ir_branch_bv hcmn
  · exfalso; rw [ofNat64_add_one_ne_zero hc63] at hcmn; cases hcmn
  -- Repack updated ProtoChainOwn -> R' immediately after storing len - 1 at elemPtr + 64
  have hsub1 : BitVec.ofNat 64 ch.messageKeys.length - 1#64 =
      BitVec.ofNat 64 (ch.messageKeys.eraseIdx pos).length := by
    rw [← take_append_drop_succ_eq_eraseIdx]; simp only [List.length_append, List.length_take, List.length_drop]
    rw [show min pos ch.messageKeys.length + (ch.messageKeys.length - (pos + 1)) = ch.messageKeys.length - 1 by omega]
    exact ofNat64_sub_one (by omega) (by omega)
  have hch_repack :
      (ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.map .ofGenerator).take pos) ∗
        ProtoMessageKeySliceOwn m.Block mkPtr .full ((ch.messageKeys.map .ofGenerator).drop (pos + 1)) ∗
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) 104 ∗
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap) ∗
        RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
        RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
        ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length - 1#64) ∗
        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey) ∗ R) ⊢ R' := by
    refine Entails.trans ?_ hrepack_rs
    sep_cancel
    dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain, VecProtoMessageKeyOwn]
    refine pure_sepConj_intro_left helem104 ?_; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ mkCap)
    refine Entails.trans ?_ (sepExists_intro _ mkBuf)
    have herase_len : (ch.messageKeys.eraseIdx pos).length = ch.messageKeys.length - 1 := by
      rw [← take_append_drop_succ_eq_eraseIdx]; simp; omega
    have hmap_erase : (ch.messageKeys.eraseIdx pos).map ProtoMessageKeyData.ofGenerator =
        (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).take pos ++
        (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).drop (pos + 1) := by
      rw [← take_append_drop_succ_eq_eraseIdx, List.map_append, List.map_take, List.map_drop]
    have htl_len : ((ch.messageKeys.map ProtoMessageKeyData.ofGenerator).take pos).length = pos := by simp; omega
    simp only [hmkCap_ne0, ↓reduceIte, List.length_map, hsub1, herase_len]
    refine pure_sepConj_intro_left ⟨helem24, by omega, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩ ?_
    rw [hmap_erase, protoMessageKeySliceOwn_append, htl_len]
    have hj_uninit : (ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) 104 ∗
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap - ch.messageKeys.length))) =
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1)))
          (104 * (mkCap - (ch.messageKeys.length - 1))) := by
      have hu := ptsToUninit_add (addr := mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1)))
        (m := 104) (n := 104 * (mkCap - ch.messageKeys.length)) (by omega)
      rw [show 104 + 104 * (mkCap - ch.messageKeys.length) = 104 * (mkCap - (ch.messageKeys.length - 1)) by omega,
          show (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) + 104#64 =
            mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length) by bv_omega] at hu
      exact hu.symm
    rw [← hj_uninit]; dsimp only [mkPtr]; sep_perm
  ir_sep_apply hch_repack
  -- B51: copy q16 from ab 0 + 252 to ab 0 + 156, check sLen != 0
  have hq16_id : leBytes128 (word128OfBytesLE q16 0) = q16 := leBytes128_pair64 wCap sBuf
  rw [hq16_id]
  ir_blk drConsumeMsgKey_ir_51
  ir_branch_bv hsz
  · exfalso; exact absurd ((ofNat64_eq_zero_iff (by omega : k.seed.length < 2 ^ 64)).mp hsz) (by omega)
  -- B52: 3-byte shift of q16 (ab 0 + 156..172) -> ab 0 + 252..263
  obtain ⟨hq16_5, hsp11_eq, _⟩ := split_q16_3shift wCap sBuf
  have h156_sp : ptsTo (ab 0 + 156#64) .full q16 =
      (ptsToU16 (ab 0 + 156#64) .full (wCap.truncate 16) ∗
       ptsToU8 (ab 0 + 158#64) .full (wCap.extractLsb' 16 8) ∗
       ptsToU64 (ab 0 + 159#64) .full ((wCap >>> 24) ||| (sBuf <<< 40)) ∗
       ptsToU32 (ab 0 + 167#64) .full ((sBuf >>> 24).truncate 32) ∗
       ptsToU8 (ab 0 + 171#64) .full (sBuf.extractLsb' 56 8)) := by
    dsimp only [q16, ptsToU64, ptsToU32, ptsToU16, ptsToU8]; rw [hq16_5]
    have h1 := ptsTo_append (addr := ab 0 + 156#64) (dq := .full) (bs1 := leBytes16 (wCap.truncate 16))
      (bs2 := [wCap.extractLsb' 16 8]) (by simp)
    have h2 := ptsTo_append (addr := ab 0 + 156#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8])
      (bs2 := leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) (by simp)
    have h3 := ptsTo_append (addr := ab 0 + 156#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8] ++ leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40)))
      (bs2 := leBytes32 ((sBuf >>> 24).truncate 32)) (by simp)
    have h4 := ptsTo_append (addr := ab 0 + 156#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8] ++ leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40)) ++
        leBytes32 ((sBuf >>> 24).truncate 32))
      (bs2 := [sBuf.extractLsb' 56 8]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, List.length_singleton,
      AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h4, h3, h2, h1]; sep_perm
  have h252_fg : ptsTo (ab 0 + 252#64) .full q16 ⊢
      |==> (ptsToUninit (ab 0 + 252#64) 2 ∗ ptsToUninit (ab 0 + 254#64) 1 ∗
            ptsToUninit (ab 0 + 255#64) 8 ∗ ptsToUninit (ab 0 + 263#64) 5) := by
    refine Entails.trans ((show q16.length = 16 by simp [q16]) ▸ ptsTo_uninit_of_full (ab 0 + 252#64) q16)
      (bupd_mono (Entails.of_eq ?_))
    rw [ptsToUninit_add (addr := ab 0 + 252#64) (m := 2) (n := 14) (by decide),
        ptsToUninit_add (addr := (ab 0 + 252#64) + 2#64) (m := 1) (n := 13) (by decide),
        ptsToUninit_add (addr := ((ab 0 + 252#64) + 2#64) + 1#64) (m := 8) (n := 5) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hq16_id]
  ir_sep_rw [h156_sp]
  ir_sep_apply h252_fg
  ir_blk drConsumeMsgKey_ir_52
  -- Re-merge ab 0 + 252..263 into ptsToU64 (ab 0 + 252) wCap ∗ ptsTo (ab 0 + 260) tail3
  have h252_re :
      (ptsToU16 (ab 0 + 252#64) .full (wCap.truncate 16) ∗
        ptsToU8 (ab 0 + 254#64) .full (wCap.extractLsb' 16 8) ∗
        ptsToU64 (ab 0 + 255#64) .full ((wCap >>> 24) ||| (sBuf <<< 40))) ⊢
      (ptsToU64 (ab 0 + 252#64) .full wCap ∗ ptsTo (ab 0 + 260#64) .full ((leBytes64 sBuf).take 3)) := by
    dsimp only [ptsToU64, ptsToU16, ptsToU8]
    have h1 := ptsTo_append (addr := ab 0 + 252#64) (dq := .full) (bs1 := leBytes16 (wCap.truncate 16))
      (bs2 := [wCap.extractLsb' 16 8]) (by simp)
    have h2 := ptsTo_append (addr := ab 0 + 252#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8])
      (bs2 := leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) (by simp)
    have h3 := ptsTo_append (addr := ab 0 + 252#64) (dq := .full) (bs1 := leBytes64 wCap)
      (bs2 := (leBytes64 sBuf).take 3) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, List.length_singleton,
      AtomSep.Pure.leBytes64_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    rw [← h3, ← hsp11_eq, h2, h1]; sep_perm
  -- Helper to enter B54 (handles cCap == 0 vs != 0), then B56 (mCap), then B59 (iCap)
  have h_b54 : ∀ (v6_54 : BitVec 64),
      IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 54
        [.i64 (((sBuf >>> 24).truncate 32).zeroExtend 64), .i64 ((sBuf.extractLsb' 56 8).zeroExtend 64),
         .i64 wLen, .i64 ((wCap >>> 24) ||| (sBuf <<< 40)),
         .i64 (ckIdx.zeroExtend 64), .i64 (counter.zeroExtend 64), .i64 v6_54]
        (ptsToUninit sretPtr 0x58 ∗ m.Heap pa sa ∗ R' ∗
          ptsTo sBuf .full k.seed ∗
          ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗ m.Block sBuf sCap ∗
          OptVecBlock m.Block mCap mBuf ∗ OptVecBlock m.Block iCap iBuf ∗
          ptsToUninit (ab 0) 36 ∗ ptsToU64 (ab 0 + 36#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 44#64) .full cBuf ∗ ptsToU64 (ab 0 + 52#64) .full mBuf ∗
          ptsToU64 (ab 0 + 60#64) .full iBuf ∗ ptsToUninit (ab 0 + 68#64) 4 ∗
          ptsToU32 (ab 0 + 72#64) .full k.counter ∗ ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 iCap) ∗
          ptsToU64 (ab 0 + 84#64) .full sretPtr ∗ ptsToU64 (ab 0 + 92#64) .full (BitVec.ofNat 64 mCap) ∗
          ptsToUninit (ab 0 + 100#64) 56 ∗
          ptsToU16 (ab 0 + 156#64) .full (wCap.truncate 16) ∗
          ptsToU8 (ab 0 + 158#64) .full (wCap.extractLsb' 16 8) ∗
          ptsToU64 (ab 0 + 159#64) .full ((wCap >>> 24) ||| (sBuf <<< 40)) ∗
          ptsToU32 (ab 0 + 167#64) .full ((sBuf >>> 24).truncate 32) ∗
          ptsToU8 (ab 0 + 171#64) .full (sBuf.extractLsb' 56 8) ∗
          ptsToUninit (ab 0 + 172#64) 48 ∗ ptsToUninit (ab 0 + 220#64) 32 ∗
          ptsToU64 (ab 0 + 252#64) .full wCap ∗ ptsTo (ab 0 + 260#64) .full ((leBytes64 sBuf).take 3) ∗
          ptsToUninit (ab 0 + 263#64) 5 ∗ ptsToUninit (ab 0 + 268#64) 112) tailPost := by
    intro v6_54
    ir_blk drConsumeMsgKey_ir_54
    have h_b56 : ∀ (v6_56 : BitVec 64),
        IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 56
          [.i64 wLen, .i64 (wLen <<< 40), .i64 (((wCap >>> 24) ||| (sBuf <<< 40)) >>> 40),
           .i64 (((sBuf >>> 24).truncate 32).zeroExtend 64 ||| ((sBuf.extractLsb' 56 8).zeroExtend 64 <<< 32)),
           .i64 (ckIdx.zeroExtend 64), .i64 (counter.zeroExtend 64), .i64 v6_56]
          (ptsToUninit sretPtr 0x58 ∗ m.Heap pa sa ∗ R' ∗
            ptsTo sBuf .full k.seed ∗
            ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗ m.Block sBuf sCap ∗
            OptVecBlock m.Block iCap iBuf ∗
            ptsToUninit (ab 0) 36 ∗ ptsToU64 (ab 0 + 36#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 44#64) .full cBuf ∗ ptsToU64 (ab 0 + 52#64) .full mBuf ∗
            ptsToU64 (ab 0 + 60#64) .full iBuf ∗ ptsToUninit (ab 0 + 68#64) 4 ∗
            ptsToU32 (ab 0 + 72#64) .full k.counter ∗ ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 iCap) ∗
            ptsToU64 (ab 0 + 84#64) .full sretPtr ∗ ptsToU64 (ab 0 + 92#64) .full (BitVec.ofNat 64 mCap) ∗
            ptsToUninit (ab 0 + 100#64) 56 ∗
            ptsToU16 (ab 0 + 156#64) .full (wCap.truncate 16) ∗
            ptsToU8 (ab 0 + 158#64) .full (wCap.extractLsb' 16 8) ∗
            ptsToU64 (ab 0 + 159#64) .full ((wCap >>> 24) ||| (sBuf <<< 40)) ∗
            ptsToU32 (ab 0 + 167#64) .full ((sBuf >>> 24).truncate 32) ∗
            ptsToU8 (ab 0 + 171#64) .full (sBuf.extractLsb' 56 8) ∗
            ptsToUninit (ab 0 + 172#64) 48 ∗ ptsToUninit (ab 0 + 220#64) 32 ∗
            ptsToU64 (ab 0 + 252#64) .full wCap ∗ ptsTo (ab 0 + 260#64) .full ((leBytes64 sBuf).take 3) ∗
            ptsToUninit (ab 0 + 263#64) 5 ∗ ptsToUninit (ab 0 + 268#64) 112) tailPost := by
      intro v6_56
      ir_blk drConsumeMsgKey_ir_56
      have h_b59 : ∀ (v7_59 v8_59 v9_59 : BitVec 64),
          IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 59
            [.i64 (wLen <<< 40), .i64 (((wCap >>> 24) ||| (sBuf <<< 40)) >>> 40),
             .i64 (((sBuf >>> 24).truncate 32).zeroExtend 64 ||| ((sBuf.extractLsb' 56 8).zeroExtend 64 <<< 32)),
             .i64 1#64, .i64 sretPtr, .i64 (wLen >>> 24),
             .i64 (k.counter.zeroExtend 64), .i64 v7_59, .i64 v8_59, .i64 v9_59]
            (ptsToUninit sretPtr 0x58 ∗ m.Heap pa sa ∗ R' ∗
              ptsTo sBuf .full k.seed ∗
              ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗ m.Block sBuf sCap ∗
              ptsToUninit (ab 0) 36 ∗ ptsToU64 (ab 0 + 36#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 44#64) .full cBuf ∗ ptsToU64 (ab 0 + 52#64) .full mBuf ∗
              ptsToU64 (ab 0 + 60#64) .full iBuf ∗ ptsToUninit (ab 0 + 68#64) 4 ∗
              ptsToU32 (ab 0 + 72#64) .full k.counter ∗ ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 iCap) ∗
              ptsToU64 (ab 0 + 84#64) .full sretPtr ∗ ptsToU64 (ab 0 + 92#64) .full (BitVec.ofNat 64 mCap) ∗
              ptsToUninit (ab 0 + 100#64) 56 ∗
              ptsToU16 (ab 0 + 156#64) .full (wCap.truncate 16) ∗
              ptsToU8 (ab 0 + 158#64) .full (wCap.extractLsb' 16 8) ∗
              ptsToU64 (ab 0 + 159#64) .full ((wCap >>> 24) ||| (sBuf <<< 40)) ∗
              ptsToU32 (ab 0 + 167#64) .full ((sBuf >>> 24).truncate 32) ∗
              ptsToU8 (ab 0 + 171#64) .full (sBuf.extractLsb' 56 8) ∗
              ptsToUninit (ab 0 + 172#64) 48 ∗ ptsToUninit (ab 0 + 220#64) 32 ∗
              ptsToU64 (ab 0 + 252#64) .full wCap ∗ ptsTo (ab 0 + 260#64) .full ((leBytes64 sBuf).take 3) ∗
              ptsToUninit (ab 0 + 263#64) 5 ∗ ptsToUninit (ab 0 + 268#64) 112) tailPost := by
        intro v7_59 v8_59 v9_59
        have hfg_mid :
            (ptsToU64 (ab 0 + 44#64) .full cBuf ∗ ptsToU64 (ab 0 + 52#64) .full mBuf ∗
              ptsToU64 (ab 0 + 60#64) .full iBuf ∗ ptsToUninit (ab 0 + 68#64) 4 ∗
              ptsToU32 (ab 0 + 72#64) .full k.counter ∗ ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 iCap) ∗
              ptsToU64 (ab 0 + 84#64) .full sretPtr ∗ ptsToU64 (ab 0 + 92#64) .full (BitVec.ofNat 64 mCap) ∗
              ptsToUninit (ab 0 + 100#64) 56 ∗
              ptsToU16 (ab 0 + 156#64) .full (wCap.truncate 16) ∗
              ptsToU8 (ab 0 + 158#64) .full (wCap.extractLsb' 16 8) ∗
              ptsToU64 (ab 0 + 159#64) .full ((wCap >>> 24) ||| (sBuf <<< 40)) ∗
              ptsToU32 (ab 0 + 167#64) .full ((sBuf >>> 24).truncate 32) ∗
              ptsToU8 (ab 0 + 171#64) .full (sBuf.extractLsb' 56 8) ∗
              ptsToUninit (ab 0 + 172#64) 48) ⊢ |==> ptsToUninit (ab 0 + 44#64) 176 := by
          have fg := fun (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hl : bs.length = n) =>
            (hl ▸ ptsTo_uninit_of_full p bs : ptsTo p .full bs ⊢ |==> ptsToUninit p n)
          have h156f : (ptsToU16 (ab 0 + 156#64) .full (wCap.truncate 16) ∗
              ptsToU8 (ab 0 + 158#64) .full (wCap.extractLsb' 16 8) ∗
              ptsToU64 (ab 0 + 159#64) .full ((wCap >>> 24) ||| (sBuf <<< 40)) ∗
              ptsToU32 (ab 0 + 167#64) .full ((sBuf >>> 24).truncate 32) ∗
              ptsToU8 (ab 0 + 171#64) .full (sBuf.extractLsb' 56 8)) ⊢ |==> ptsToUninit (ab 0 + 156#64) 16 := by
            rw [← h156_sp]; exact fg (ab 0 + 156#64) q16 16 (by simp [q16])
          have hall := bupd_pair (fg (ab 0 + 44#64) (leBytes64 cBuf) 8 (by simp))
            (bupd_pair (fg (ab 0 + 52#64) (leBytes64 mBuf) 8 (by simp))
            (bupd_pair (fg (ab 0 + 60#64) (leBytes64 iBuf) 8 (by simp))
            (bupd_pair (fg (ab 0 + 72#64) (leBytes32 k.counter) 4 (by simp))
            (bupd_pair (fg (ab 0 + 76#64) (leBytes64 (BitVec.ofNat 64 iCap)) 8 (by simp))
            (bupd_pair (fg (ab 0 + 84#64) (leBytes64 sretPtr) 8 (by simp))
            (bupd_pair (fg (ab 0 + 92#64) (leBytes64 (BitVec.ofNat 64 mCap)) 8 (by simp)) h156f))))))
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
              ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
            fun q a b h => ptsToUninit_add h
          conv => rhs; rw [show (176 : Nat) = 8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 + (56 + (16 + 48))))))))) from rfl]
          repeat (conv => rhs; rw [sp _ _ _ (by decide)])
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        have hj117 : (ptsToUninit (ab 0 + 263#64) 5 ∗ ptsToUninit (ab 0 + 268#64) 112) =
            ptsToUninit (ab 0 + 263#64) 117 := by
          simpa only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] using
            (ptsToUninit_add (addr := ab 0 + 263#64) (m := 5) (n := 112) (by decide)).symm
        ir_sep_apply hfg_mid
        refine IRReaches.conseq ?_
          (dr_lt_found_sret_b59 m theirEkPtr sretPtr sBuf dqEk theirEk k sCap v7_59 v8_59 v9_59 0#64
            ((leBytes64 sBuf).take 3) ab post tailPost (m.Heap pa sa ∗ R') (by simp)
            hsCap_ne0 hsLe hs63 hsNe hsBnd hsret_al hsret_bnd (Entails.trans (by sep_perm) hret))
        rw [← hj117]; sep_perm
      ir_branch_bv hi0
      · have hi_eq0 : iCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hi0
        rw [hi_eq0]; simp only [OptVecBlock, ↓reduceIte]
        refine IRReaches.conseq (by rw [hi_eq0]; sep_perm) (h_b59 _ _ _)
      · have hi_ne0 : ¬ iCap = 0 := fun h0 => by rw [h0] at hi0; exact Bool.noConfusion hi0
        simp only [OptVecBlock, hi_ne0, ↓reduceIte]
        ir_blk drConsumeMsgKey_ir_57
        ir_call (freeBlockNoRefundSpec m.Heap m.Block iBuf iCap pa sa m.freeStackNeed)
        ir_steps
        ir_blk drConsumeMsgKey_ir_58
        rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 k.counter)))) = k.counter.zeroExtend 64 by bv_omega]
        refine IRReaches.conseq (by sep_perm) (h_b59 _ _ _)
    ir_branch_bv hm0
    · have hm_eq0 : mCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hm0
      rw [hm_eq0]; simp only [OptVecBlock, ↓reduceIte]
      refine IRReaches.conseq (by rw [hm_eq0]; dsimp only [OptVecBlock]; sep_perm) (h_b56 _)
    · have hm_ne0 : ¬ mCap = 0 := fun h0 => by rw [h0] at hm0; exact Bool.noConfusion hm0
      simp only [OptVecBlock, hm_ne0, ↓reduceIte]
      ir_blk drConsumeMsgKey_ir_55
      ir_call (freeBlockNoRefundSpec m.Heap m.Block mBuf mCap pa sa m.freeStackNeed)
      ir_undef u55
      refine IRReaches.conseq (by dsimp only [OptVecBlock]; sep_perm) (h_b56 _)
  have hnorm_52 :
      BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 wCap)) = BitVec.truncate 16 wCap ∧
      BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.extractLsb' 16 8 wCap)) = BitVec.extractLsb' 16 8 wCap ∧
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.extractLsb' 56 8 sBuf)) =
        BitVec.zeroExtend 64 (BitVec.extractLsb' 56 8 sBuf) ∧
      (ab 0 + OfNat.ofNat 84) + OfNat.ofNat 8 = ab 0 + 92#64 ∧
      (ab 0 + OfNat.ofNat 44) + OfNat.ofNat 8 = ab 0 + 52#64 :=
    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  ir_branch_bv hc0
  · rw [hnorm_52.1, hnorm_52.2.1, hnorm_52.2.2.1, hnorm_52.2.2.2.1, hnorm_52.2.2.2.2]
    ir_sep_apply h252_re
    have hc_eq0 : cCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hc0
    rw [hc_eq0]; simp only [OptVecBlock, ↓reduceIte]
    refine IRReaches.conseq (by dsimp only [OptVecBlock]; sep_perm) (h_b54 _)
  · rw [hnorm_52.1, hnorm_52.2.1, hnorm_52.2.2.1, hnorm_52.2.2.2.1, hnorm_52.2.2.2.2]
    ir_sep_apply h252_re
    have hc_ne0 : ¬ cCap = 0 := fun h0 => by rw [h0] at hc0; exact Bool.noConfusion hc0
    simp only [OptVecBlock, hc_ne0, ↓reduceIte]
    ir_blk drConsumeMsgKey_ir_53
    ir_call (freeBlockNoRefundSpec m.Heap m.Block cBuf cCap pa sa m.freeStackNeed)
    ir_undef u53
    refine IRReaches.conseq (by dsimp only [OptVecBlock]; sep_perm) (h_b54 _)

private theorem dr_lt_b1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rsPtr theirEkPtr sretPtr : BitVec 64) (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (R : SepProp)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hlt : counter < ck.index) (hchains : ChainsOk rs)
    (hret :
      let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
        RatchetStateOwn m.Block rsPtr .full rs' ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        m.Heap pa sa ∗ ptsToUninit (ab 0) 380 ∗ R ⊢ post []) :
    IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 1
      [.i64 rsPtr, .i64 theirEkPtr, .i64 sretPtr, .i64 (ck.index.zeroExtend 64), .i64 (counter.zeroExtend 64)]
      (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 0x58 ∗ RatchetStateOwn m.Block rsPtr .full rs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 380 ∗ R) tailPost := by
  refine IRReaches.conseq (P' := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
  unfold RatchetStateOwn; rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun padRs => ?_
  rw [sepConj_assoc]; refine IRReaches.pure_left fun ⟨hrs176, hpadRs⟩ => ?_
  refine IRReaches.conseq (P' := VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗ _) (by sep_perm) ?_
  unfold VecProtoChainOwn
  rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun rcCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun rcBuf => ?_
  rw [sepConj_assoc]
  refine IRReaches.pure_left fun ⟨hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩ => ?_
  have hml_rc : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length = rs.receiverChains.length := List.length_map _
  rw [hml_rc] at hrcLe ⊢
  refine IRReaches.conseq (by sep_rw [Entails.of_eq (vecProtoChain_payload_split m.Block rcBuf rcCap rs.receiverChains hrcLe)]; exact Entails.rfl) ?_
  let R_rs_tail :=
    ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (rsPtr + 8#64) .full rcBuf ∗
    ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
    (if rcCap = 0 then emp else ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rs.receiverChains.length))
      (104 * (rcCap - rs.receiverChains.length)) ∗ m.Block rcBuf (104 * rcCap)) ∗
    OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
    ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
    ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
    ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (rsPtr + 0xac#64) .full padRs
  have hpack_rs : ProtoChainSliceOwn m.Block rcBuf .full (rs.receiverChains.map .ofReceiverChain) ∗ R_rs_tail ⊢
      RatchetStateOwn m.Block rsPtr .full rs := by
    have h1 := pack_ratchetState_full m.Block rsPtr rs padRs rcCap rcBuf
      hrs176 hpadRs hrs24 hrcLe hrc63 hrc104_63 hrcNz hrcAl hrcBnd
    have h2 := vecProtoChain_payload_split m.Block rcBuf rcCap rs.receiverChains hrcLe
    simp only [↓reduceIte] at h2; dsimp only [R_rs_tail]
    refine Entails.trans (by sep_perm) (Entails.trans ?_ h1); rw [h2]; sep_perm
  ir_blk drConsumeMsgKey_ir_1
  have hf_pre2 : rs.receiverChains.length = 0 ∨ rcBuf.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 := by
    by_cases h0 : rcCap = 0
    · left; omega
    · right; omega
  apply wpOps_call2 (sym := 6)
    (spec := abiCallSpec 3 2 (findReceiverChainIndexSpec m.Block rcBuf theirEkPtr .full dqEk rs.receiverChains theirEk))
  · exact ⟨rcBuf, rs.receiverChains, rfl⟩
  · ir_abi_simp; dsimp only [findReceiverChainIndexSpec]
    exact sepPure_frame_intro ⟨rfl, rfl, rfl, by omega, hf_pre2⟩ (by sep_perm)
  intro rTag rIdx; ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, findReceiverChainIndexSpec]
  rw [sepConj_assoc]; refine wpOps.pure_left fun hret_find => ?_
  ir_steps; ir_undef u1; ir_undef u2
  have hfind_eq : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
      rs.findReceiverChainIndex theirEk := rfl
  rw [hfind_eq] at hret_find
  cases hci_opt : rs.findReceiverChainIndex theirEk with
  | none =>
    rw [hci_opt] at hret_find; dsimp only [FindIdxRetRegs] at hret_find
    have hcmk := consumeMessageKey_lt_chain_none F rs theirEk ck counter msgType hlt hci_opt
    ir_branch_bv hne
    · refine IRReaches.conseq (by dsimp only [R_rs_tail] at hpack_rs; sep_rw [hpack_rs]; sep_perm)
        (dr_dup_msg_b7 m theirEkPtr dqEk theirEk ab post tailPost sretPtr ck.index counter
          _ _ _ _ _ _ hsret_al hsret_bnd (by rw [hcmk] at hret; dsimp only [Except.map] at hret; exact Entails.trans (by sep_perm) hret))
    · exfalso; rw [hret_find] at hne; revert hne; decide
  | some ci =>
    rw [hci_opt] at hret_find; dsimp only [FindIdxRetRegs] at hret_find; obtain ⟨hrTag, hrIdx⟩ := hret_find
    have hci_lt : ci < rs.receiverChains.length := findIdx_lt_length hci_opt
    obtain ⟨ch, hch_get⟩ : ∃ ch, rs.receiverChains[ci]? = some ch := Option.isSome_iff_exists.mp (by simp [hci_lt])
    ir_branch_bv hne; · exfalso; rw [hrTag] at hne; revert hne; decide
    ir_blk drConsumeMsgKey_ir_2
    ir_branch_bv hcs
    · exfalso; rw [hrIdx] at hcs; have : rs.receiverChains.length < 2 ^ 63 := by omega
      simp only [decide_eq_true_eq] at hcs; bv_omega
    have hrc_split := protoChainSliceOwn_split m.Block .full (rs.receiverChains.map .ofReceiverChain) rcBuf ci
      (.ofReceiverChain ch) (by simp [hch_get])
    refine IRReaches.conseq (by sep_rw [Entails.of_eq hrc_split]; exact Entails.rfl) ?_
    generalize helem_eq : rcBuf + BitVec.ofNat 64 (104 * ci) = elemPtr
    refine IRReaches.conseq (P' := ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain ch) ∗ _) (by sep_perm) ?_
    unfold ProtoChainOwn ProtoChainData.ofReceiverChain; rw [sepConj_assoc]; refine IRReaches.pure_left fun helem104 => ?_
    refine IRReaches.conseq (P' := VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full (ch.messageKeys.map .ofGenerator) ∗ _) (by sep_perm) ?_
    unfold VecProtoMessageKeyOwn
    rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun mkCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun mkBuf => ?_
    rw [sepConj_assoc]
    refine IRReaches.pure_left fun ⟨helem24, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩ => ?_
    have hml_mk : (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).length = ch.messageKeys.length := List.length_map _
    rw [hml_mk] at hmkLe ⊢
    have hmadd_eq : rcBuf + rIdx * BitVec.zeroExtend 64 104#32 = elemPtr := by
      rw [hrIdx, ← helem_eq]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      change (ci % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ci) % 2 ^ 64; omega
    let R_ch_outer :=
      ProtoChainSliceOwn m.Block rcBuf .full ((rs.receiverChains.map .ofReceiverChain).take ci) ∗
      ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))) .full
        ((rs.receiverChains.map .ofReceiverChain).drop (ci + 1)) ∗ R_rs_tail
    let R_ch_tail :=
      RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
      RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
      ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
      ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey) ∗ R_ch_outer
    have hrepack_all :
        ((if mkCap = 0 then emp
          else ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) ∗
            ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
              (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap)) ∗ R_ch_tail) ⊢
        RatchetStateOwn m.Block rsPtr .full rs := by
      have hch_own :
          (RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
            RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
            ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
            ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
            ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
            (if mkCap = 0 then emp
             else ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) ∗
               ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                 (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap)) ∗
            OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey)) ⊢
          ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain ch) := by
        dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain, VecProtoMessageKeyOwn]
        refine pure_sepConj_intro_left helem104 ?_; sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ mkCap)
        refine Entails.trans ?_ (sepExists_intro _ mkBuf)
        simp only [hml_mk, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨helem24, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩ (by sep_perm)
      dsimp only [R_ch_tail, R_ch_outer]
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hch_own) ?_)
      rw [← helem_eq]; refine Entails.trans (by sep_perm) (Entails.trans ?_ hpack_rs)
      rw [hrc_split]; sep_perm
    ir_blk drConsumeMsgKey_ir_3
    rw [hmadd_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps; ir_undef u3
    ir_branch_bv hmkz
    · have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hmkz)
      have hcmk := consumeMessageKey_lt_key_none F rs theirEk ck counter msgType ci ch hlt hci_opt hch_get (by simp [hnil])
      refine IRReaches.conseq (by
          simp only [↓reduceIte]; dsimp only [R_ch_tail, R_ch_outer, R_rs_tail] at hrepack_all
          sep_rw [hrepack_all]; sep_perm)
        (dr_dup_msg_b7 m theirEkPtr dqEk theirEk ab post tailPost sretPtr ck.index counter
          _ _ _ _ _ _ hsret_al hsret_bnd (by rw [hcmk] at hret; dsimp only [Except.map] at hret; exact Entails.trans (by sep_perm) hret))
    have hmk_pos : 1 ≤ ch.messageKeys.length := by
      by_contra h0
      have hz : ch.messageKeys.length = 0 := by omega
      rw [hz] at hmkz; exact Bool.noConfusion hmkz
    have hmkCap_ne0 : ¬ mkCap = 0 := by omega
    simp only [hmkCap_ne0, ↓reduceIte]
    ir_blk drConsumeMsgKey_ir_4
    have hmul_mk : BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 104#32 =
        BitVec.ofNat 64 (104 * ch.messageKeys.length) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      change (ch.messageKeys.length % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ch.messageKeys.length) % 2 ^ 64; omega
    rw [hmul_mk]
    let R_loop :=
      ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (mkCap - ch.messageKeys.length)) ∗
      m.Block mkBuf (104 * mkCap) ∗ R_ch_tail ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗ m.Heap pa sa ∗ R
    have hloop : ∀ (rem pos : Nat) (curPtr remB idxV : BitVec 64),
        pos + (rem + 1) = ch.messageKeys.length →
        (∀ j, j < pos → ∀ y, ch.messageKeys[j]? = some y → (y.counter == counter) = false) →
        curPtr = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 0x38#64 →
        remB = BitVec.ofNat 64 (104 * rem) →
        IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 5
          [.i64 curPtr, .i64 (counter.zeroExtend 64), .i64 sretPtr, .i64 remB,
           .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 elemPtr, .i64 idxV,
           .i64 rsPtr, .i64 rTag, .i64 rIdx, .i64 (ck.index.zeroExtend 64)]
          (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 0x58 ∗
            ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) ∗
            ptsToUninit (ab 0) 380 ∗ R_loop) tailPost := by
      intro rem
      induction rem with
      | zero | succ rem' ih =>
        intro pos curPtr remB idxV hpr hprev hcur hrem
        have hpos_lt : pos < ch.messageKeys.length := by omega
        obtain ⟨k, hk_get⟩ : ∃ k, ch.messageKeys[pos]? = some k := Option.isSome_iff_exists.mp (by simp [hpos_lt])
        have hsplit := protoMessageKeySliceOwn_split m.Block .full (ch.messageKeys.map .ofGenerator)
          mkBuf pos (.ofGenerator k) (by simp [hk_get])
        refine IRReaches.conseq (P' := ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator k) ∗ _)
          (by sep_rw [Entails.of_eq hsplit]; sep_perm) ?_
        unfold ProtoMessageKeyOwn ProtoMessageKeyData.ofGenerator
        rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun padMk => ?_
        rw [sepConj_assoc]; refine IRReaches.pure_left fun ⟨hcur104, hpadMk⟩ => ?_
        have haddr : curPtr + 0x28#64 = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64 := by rw [hcur]; bv_omega
        ir_blk drConsumeMsgKey_ir_5
        have hrepack_mk :
            (RustVecU8Own m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full [] ∗
              RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 24#64) .full [] ∗
              RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 48#64) .full [] ∗
              RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 72#64) .full k.seed ∗
              ptsToU32 ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64) .full k.counter ∗
              ptsTo ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 100#64) .full padMk) ⊢
            ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator k) := by
          dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
          refine Entails.trans ?_ (sepExists_intro _ padMk)
          exact pure_sepConj_intro_left ⟨hcur104, hpadMk⟩ (by sep_perm)
        ir_branch_bv heq
        · -- FOUND at pos: prove findIdx? = some pos and jump to dr_lt_found_b50
          have hfind_pos : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = some pos := by
            cases hopt : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) with
            | none =>
              have hne := findIdxFrom_none_forall (fun mk => mk.counter == counter) ch.messageKeys 0
                (by rwa [findIdxFrom_zero]) pos hpos_lt k hk_get
              rw [heq] at hne; cases hne
            | some p =>
              obtain ⟨⟨kp, hkp, heqp⟩, hprevp⟩ := findIdx?_some_spec (fun mk => mk.counter == counter) ch.messageKeys p hopt
              have hp_eq : p = pos := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hltp | hgtp
                · exact Bool.noConfusion ((hprev p hltp kp hkp).symm.trans heqp)
                · exact Bool.noConfusion ((hprevp pos hgtp k hk_get).symm.trans heq)
              rw [hp_eq]
          have hcmk := consumeMessageKey_lt_key_some F rs theirEk ck counter msgType ci pos ch k hlt hci_opt hch_get hfind_pos hk_get
          have hseed_ne : k.seed ≠ [] := (hchains ch (mem_of_getElem?_some rs.receiverChains ci ch hch_get)).2 k (mem_of_getElem?_some ch.messageKeys pos k hk_get)
          let rs' := { rs with receiverChains := rs.receiverChains.set ci { ch with messageKeys := ch.messageKeys.eraseIdx pos } }
          have hrepack_erased :
              ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx pos }) ∗
                (R_ch_outer ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗ MaxLogOffCtx pl ∗ R) ⊢
              RatchetStateOwn m.Block rsPtr .full rs' ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗ R := by
            dsimp only [R_ch_outer, R_rs_tail]; rw [← helem_eq]
            have hset := protoChainSliceOwn_set m.Block .full (rs.receiverChains.map .ofReceiverChain) rcBuf ci
              (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx pos }) (by simp [hci_lt])
            rw [← List.map_set] at hset
            have hlen_set : rs'.receiverChains.length = rs.receiverChains.length := by simp [rs']
            have hpack_rs' := pack_ratchetState_full m.Block rsPtr rs' padRs rcCap rcBuf
              hrs176 hpadRs hrs24 (by omega) hrc63 hrc104_63 hrcNz hrcAl hrcBnd
            have hsp' := vecProtoChain_payload_split m.Block rcBuf rcCap rs'.receiverChains (by omega)
            simp only [↓reduceIte] at hsp'
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hset)) ?_)
            rw [← hlen_set]
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hsp'.symm)) ?_)
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hpack_rs') ?_)
            exact Entails.trans (by sep_perm) (sepConj_elim_right (MaxLogOffCtx pl) _)
          have hrem_eq : remB = BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1 - pos)) := by
            rw [hrem]; congr 1; omega
          rw [hcur, hrem_eq]
          refine IRReaches.conseq (by
            sep_rw [hrepack_mk]; dsimp only [R_loop, R_ch_tail, R_ch_outer, R_rs_tail]; sep_perm)
            (dr_lt_found_b50 m rsPtr theirEkPtr sretPtr elemPtr mkBuf dqEk theirEk ch k pos mkCap pa sa
              ck.index counter ab post tailPost _ _ hsret_al hsret_bnd helem104 helem24
              hmkCap_ne0 hmkLe hmk63 hmk104_63 hmkNz hmkAl hmkBnd hpos_lt hseed_ne hrepack_erased
              (by rw [hcmk] at hret; dsimp only [Except.map] at hret; exact Entails.trans (by sep_perm) hret))
        ir_blk drConsumeMsgKey_ir_6
        first
        | (rw [hrem]; ir_branch_bv hne0
           · exfalso; revert hne0; decide
           have hfind_none : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = none := by
             cases hopt : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) with
             | none => rfl
             | some p =>
               obtain ⟨⟨kp, hkp, heqp⟩, _⟩ := findIdx?_some_spec (fun mk => mk.counter == counter) ch.messageKeys p hopt
               have hp_lt : p < ch.messageKeys.length := findIdx_lt_length hopt
               by_cases hltp : p < pos
               · exact absurd ((hprev p hltp kp hkp).symm.trans heqp) (by decide)
               · have hpeq : p = pos := by omega
                 subst hpeq; cases Option.some.inj (hkp.symm.trans hk_get)
                 exact absurd (heq.symm.trans heqp) (by decide)
           have hcmk := consumeMessageKey_lt_key_none F rs theirEk ck counter msgType ci ch hlt hci_opt hch_get hfind_none
           refine IRReaches.conseq (by
             sep_rw [hrepack_mk, Entails.of_eq hsplit.symm]
             have htmp := hrepack_all; simp only [hmkCap_ne0, ↓reduceIte] at htmp
             dsimp only [R_ch_tail, R_ch_outer, R_rs_tail] at htmp
             dsimp only [R_loop, R_ch_tail, R_ch_outer, R_rs_tail]; sep_rw [htmp]; sep_perm)
             (dr_dup_msg_b7 m theirEkPtr dqEk theirEk ab post tailPost sretPtr ck.index counter
               _ _ _ _ _ _ hsret_al hsret_bnd (by rw [hcmk] at hret; dsimp only [Except.map] at hret; exact Entails.trans (by sep_perm) hret)))
        | (ir_branch_bv hne0; swap
           · exfalso; rw [hrem] at hne0
             have hlt64 : 104 * (rem' + 1) < 2 ^ 64 := by omega
             have hsub_ne : (BitVec.ofNat 64 (104 * (rem' + 1)) - 0x68#64) + 0x68#64 ≠ 0#64 := by
               intro h0; have ht := congrArg BitVec.toNat h0
               rw [BitVec.sub_add_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; simp at ht
             simp only [bne_eq_false_iff_eq] at hne0; exact hsub_ne hne0
           refine IRReaches.conseq (by sep_rw [hrepack_mk, Entails.of_eq hsplit.symm]; sep_perm)
             (ih (pos + 1) (curPtr + 0x68#64) (remB - 0x68#64) (idxV + 1#64) (by omega)
               (fun j hj y hy => by
                 by_cases hjp : j < pos
                 · exact hprev j hjp y hy
                 · have hjeq : j = pos := by omega
                   subst hjeq; cases Option.some.inj (hy.symm.trans hk_get); exact heq)
               (by rw [hcur]; bv_omega) (by rw [hrem]; bv_omega)))
    refine IRReaches.conseq (by dsimp only [R_loop, R_ch_tail, R_ch_outer, R_rs_tail]; sep_perm)
      (hloop (ch.messageKeys.length - 1) 0 (mkBuf + 0x38#64)
        (BitVec.ofNat 64 (104 * ch.messageKeys.length) - 0x68#64) 0#64 (by omega)
        (fun _ hj => absurd hj (Nat.not_lt_zero _)) (by bv_omega) (by bv_omega))

/-! ## 4. Top-Level VDec Contract (`IsVDecErrBranch`) -/

/-- VDec `0-sorry` atom-level contract for `RatchetState::consume_message_key` (`P109`) on the
`tooFarInFuture` and full `counter < ck.index` (both found and not-found) branches. -/
theorem ratchet_consume_message_key_vdec_err_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (herr : IsVDecErrBranch rs theirEk ck counter) (hchains : ChainsOk rs)
    (hmaxJumps : rs.maxForwardJumps < 2 ^ 64)
    (hphys : ratchetConsumeMkPhysNeed rs ck counter ≤ physNeed)
    (hslots : ratchetConsumeMkSlotsNeed rs ck counter ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed m panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id) ctx
      (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk .full dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  set stackRem := Nat.max 5120
    (Nat.max (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
      (Nat.max m.freeStackNeed (240 + panicStack)))
  have hst_alloc : m.mallocStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ 112))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hst_free : m.freeStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hst_find : 384 ≤ stackRem := Nat.le_trans (by decide) (Nat.le_max_left _ _)
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
  have hro292 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl :=
    Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
  have hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl :=
    Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
  have hcallees := dr_err_callees_ok m theirEkPtr dqEk theirEk stackRem
    hst_alloc hst_free hst_find hpl hcore hfind hro hrt hm hlog hbb hmemmove hlog_align hlog_bnd
  have hctx_dup : ctx ⊢ ctx ∗ MaxLogOffCtx pl ∗
      RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ∗
      RODataAtomLoaded cst16_off190Atom pl := by
    have d1 := Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hlog)
    have d2 := Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hro292)
    have d3 := Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hro190)
    exact Entails.trans d1 (Entails.trans (sepConj_mono_left _ d2)
      (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ d3)) (by sep_perm)))
  let postBody : SepProp :=
    let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn m.Block rsPtr .full rs' ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗ ptsTo addrStrPtr dqAddr addrStr ∗ m.Heap pa sa
  let specV : AbiSpec := {
    stackNeed := 480 + stackRem
    pre := fun rb' =>
      ⌜rb'.x8 = sretPtr ∧ rb'.x0 = rsPtr ∧ rb'.x1 = theirEkPtr ∧ rb'.x2 = ckPtr ∧
        rb'.x3.truncate 32 = counter ∧ rb'.x4.truncate 8 = messageTypeByte msgType ∧
        rb'.x5 = addrStrPtr ∧ rb'.x6 = BitVec.ofNat 64 addrStr.length ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      MaxLogOffCtx pl ∗ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ∗
      RODataAtomLoaded cst16_off190Atom pl ∗ ptsToUninit sretPtr 0x58 ∗
      RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ChainKeyAt ckPtr .full ck ∗ ptsTo addrStrPtr dqAddr addrStr ∗ m.Heap physAvail slotsAvail
    post := fun _ _ => postBody
  }
  have hck_forget :
      ptsTo ckPtr .full (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) .full ck.index ⊢
      |==> ptsToUninit ckPtr 36 := by
    have f1 : ptsTo ckPtr .full (keyToBytes32 ck.key) ⊢ |==> ptsToUninit ckPtr 32 := by
      simpa [keyToBytes32] using ptsTo_uninit_of_full ckPtr (keyToBytes32 ck.key)
    have f2 : ptsToU32 (ckPtr + 32#64) .full ck.index ⊢ |==> ptsToUninit (ckPtr + 32#64) 4 :=
      ptsTo_uninit_of_full (ckPtr + 32#64) (leBytes32 ck.index)
    refine Entails.trans (bupd_pair f1 f2) (bupd_mono ?_)
    rw [← ptsToUninit_add (by decide)]; exact Entails.rfl
  have hok := liftFnAtom_abi_sret_sound_withMaxCalleeStack ratchetConsumeMessageKeyAtom
    drConsumeMsgKeyMachCFG drConsumeMsgKeyHints drConsumeMsgKeyIR
    (drErrCallees m theirEkPtr dqEk theirEk) specV 7 0 stackRem
    hcode drConsumeMsgKey_decompiled drConsumeMsgKey_all64 rfl rfl rfl rfl
    { pre_eq := fun rb => by rw [VDec.Lift.readCallArgValsSret_7, VDec.Lift.regsOfArgsSret_7]
      post_eq := fun _ _ => rfl } hcallees
    (irFnOk_abiSret7 fun ab sret a0 a1 a2 a3 a4 a5 a6 => by
      rw [show drConsumeMsgKeyIR.entry = 0 from rfl, show drConsumeMsgKeyIR.allocas = [380] from rfl]
      dsimp only [specV, VDec.Lift.abiCallPostSret, postBody, allocasUninit]
      rw [sepConj_assoc]
      refine IRReaches.pure_left fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
        hsret_al, hsret_bnd, _, _, hpn_le, hsln_le⟩ => ?_
      rcases hx8.symm with rfl; rcases hx0.symm with rfl; rcases hx1.symm with rfl
      rcases hx2.symm with rfl; rcases hx5.symm with rfl; rcases hx6 with rfl
      refine IRReaches.conseq (P' := ChainKeyAt ckPtr .full ck ∗ _) (by sep_perm) ?_
      unfold ChainKeyAt; rw [sepConj_assoc]; refine IRReaches.pure_left fun _ => ?_
      refine IRReaches.conseq (by rw [alloca_split_entry (ab 0)]; sep_perm) ?_
      ir_blk drConsumeMsgKey_ir_0
      rw [hw3]
      rcases herr with ⟨hle_ctr, hmax_lt⟩ | hlt_ctr
      · ir_branch_bv hcs
        swap; · exfalso; simp only [decide_eq_false_iff_not] at hcs; exact hcs (BitVec.le_def.mp hle_ctr)
        have hnlt : ¬ (counter < ck.index) := BitVec.not_lt.mpr hle_ctr
        have hpn_eq : ratchetConsumeMkPhysNeed rs ck counter = mallocPhysCost 36 := by
          simp only [ratchetConsumeMkPhysNeed, hnlt, hmax_lt, ↓reduceIte]
        have hsln_eq : ratchetConsumeMkSlotsNeed rs ck counter = mallocSlotsCost 36 := by
          simp only [ratchetConsumeMkSlotsNeed, hnlt, hmax_lt, ↓reduceIte]
        refine IRReaches.bupd (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hck_forget) (bupd_frame_r _ _))) ?_
        refine IRReaches.conseq (by sep_perm)
          (dr_too_far_b11 m rsPtr theirEkPtr ckPtr sretPtr dqEk rs theirEk ck counter
            msgType a4 addrStrPtr (BitVec.ofNat 64 addrStr.length) physAvail slotsAvail ab _ _ _
            hmax_lt hmaxJumps hw4 (by rw [hpn_eq] at hphys; omega) (by rw [hsln_eq] at hslots; omega)
            hsret_al hsret_bnd (by
          rw [consumeMessageKey_too_far_eq F rs theirEk ck counter msgType hle_ctr hmax_lt]; dsimp only [Except.map]
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (physAvail - mallocPhysCost 36)))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (slotsAvail - mallocSlotsCost 36)))
          rw [pure_eq_emp ⟨by rw [hpn_eq] at hphys; omega, by rw [hsln_eq] at hslots; omega⟩, emp_sepConj]; sep_perm))
      · ir_branch_bv hcs
        · exfalso; simp only [decide_eq_true_eq] at hcs; exact BitVec.not_le.mpr hlt_ctr (BitVec.le_def.mpr hcs)
        refine IRReaches.bupd (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_pair hck_forget
            (bupd_forget_entry_alloca (ab 0) counter ck.index addrStrPtr (BitVec.ofNat 64 addrStr.length))))
            (bupd_frame_r _ _))) ?_
        refine IRReaches.conseq (by sep_perm)
          (dr_lt_b1 m F rsPtr theirEkPtr sretPtr dqEk rs theirEk ck counter msgType physAvail slotsAvail
            ab _ _ _ hsret_al hsret_bnd hlt_ctr hchains (by
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
          rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]; sep_perm)))
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  have hcall := AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hstack hle)
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) hcall
  dsimp only [ratchetConsumeMessageKeySpec, specV]
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_perm))

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2b
