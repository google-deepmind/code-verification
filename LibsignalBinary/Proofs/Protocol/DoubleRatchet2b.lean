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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5DrConsumeMsgKeyDecomp
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Contracts for `RatchetState::consume_message_key` (`Protocol.DoubleRatchet2b`)

Proves the `tooFarInFuture` (`InvalidMessage`) and full `counter < ck.index` (both found
`Ok(.seed k)` and not-found `DuplicatedMessage`) branches of `P109`
(`RatchetState::consume_message_key`) via ProofLib V5 Tier-0 `MidProg`
(`GeneratedLean.VDec.ProtoV5DrConsumeMsgKeyDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2b

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  ptsTo_uninit_of_full sepExists sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right sepImp_mp_symm
  pure_sepConj_intro_left bupd_mono bupd_frame_r bupd_sepConj bupd_trans bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open ProofLib.V4 (AllocaId BlockId CallConvId SymId Val V4Fn wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc FrameChunksAbLayout aapcs64CallConv arm64V4Arch atomLiveVeneersLoaded_of_noVeneers
)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidFn MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_sret_first bupd_pair
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustDeallocSym rustNoAllocShimSpec rdlAllocSpec
)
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
  cst16_off190Atom cst16_off190AtomId cst16_off170AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId
  rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
)
open GeneratedLean.VDec.ProtoV5DrConsumeMsgKeyDecomp (
  drConsumeMsgKey_cc drConsumeMsgKey_ccTable drConsumeMsgKey_hints
  drConsumeMsgKey_l2 drConsumeMsgKey_lowerSoundWith_liveVeneers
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

/-- Predicate characterizing the branches proved via `VDec`: `tooFarInFuture` and the entire
`counter < ck.index` branch (both found `Ok(.seed k)` and not-found `DuplicatedMessage`). -/
@[expose] def IsVDecErrBranch (rs : RatchetState) (_theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) : Prop :=
  (ck.index ≤ counter ∧ rs.maxForwardJumps < (counter - ck.index).toNat) ∨
  counter < ck.index

/-! ## 2. ProofLib V5 `MidProg`, External Callee Environment, & Live-Veneer Linking -/

private def drErrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr findRecvChainIdxAtom.id
  | 1 => pl.symAddr maxLogLevelFilterSym
  | 2 => pl.symAddr rustNoAllocShimSym
  | 3 => pl.symAddr rustAllocSym
  | 4 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
  | 5 => pl.atomAddr cst16_off190AtomId
  | 6 => pl.atomAddr cst16_off170AtomId
  | 7 => pl.atomAddr rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
  | 8 => pl.symAddr "memmove"
  | 9 => pl.symAddr rustDeallocSym
  | 10 => pl.symAddr "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_"
  | 11 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId
  | 12 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId
  | 13 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId
  | 99 => pl.atomAddr ratchetConsumeMessageKeyAtom.id
  | _ => 0#64

private def drErrStackOf (stackRem : Nat) : SymId → Nat
  | 99 => 480 + stackRem
  | _ => stackRem

private def drErrMidFn : MidFn :=
  { cc := 0
    fn := drConsumeMsgKey_l2
    abPred := FrameChunksAbLayout drConsumeMsgKey_hints.frameSize drConsumeMsgKey_hints.chunks }

private def drErrProg : MidProg :=
  MidProg.add MidProg.empty 99 drErrMidFn

private def rdlAllocPre (heap : Nat → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ MAX_MALLOC_REQ ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧
        mallocPhysCost x0.toNat ≤ pa ∧ mallocSlotsCost x0.toNat ≤ sa⌝ ∗ heap pa sa
  | _ => ⌜False⌝

private def rdlAllocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, _], [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ USER_VA_LIMIT ∧
        r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 x0.toNat ∗ block r0 x0.toNat ∗
      heap (pa - mallocPhysCost x0.toNat) (sa - mallocSlotsCost x0.toNat)
  | _, _ => ⌜False⌝

private def deallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  | _ => ⌜False⌝

private def deallocPost (heap : Nat → Nat → SepProp) (pa sa : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ => heap pa sa

private def memmovePre (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = base + BitVec.ofNat 64 dstOff ∧ x1 = base + BitVec.ofNat 64 srcOff ∧
        dstOff + x2.toNat ≤ bufBs.length ∧ srcOff + x2.toNat ≤ bufBs.length ∧
        x2.toNat < 2 ^ 63 ∧ base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗ ptsTo base .full bufBs
  | _ => ⌜False⌝

private def memmovePost (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, _, x2], [r0] =>
      ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff
        (AtomSep.Pure.readSlice bufBs srcOff x2.toNat)) ∗ ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def findRecvPre (block : BitVec 64 → Nat → SepProp) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (bufPtr : BitVec 64) (rcs : List ReceiverChain) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = bufPtr ∧ x1 = BitVec.ofNat 64 rcs.length ∧ x2 = theirEkPtr ∧
        104 * rcs.length < 2 ^ 63 ∧ (rcs.length = 0 ∨ bufPtr.toNat + 104 * rcs.length ≤ 2 ^ 64)⌝ ∗
      ProtoChainSliceOwn block bufPtr .full (rcs.map .ofReceiverChain) ∗
      PublicKeyAt theirEkPtr dqEk theirEk
  | _ => ⌜False⌝

private def findRecvPost (block : BitVec 64 → Nat → SepProp) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (bufPtr : BitVec 64) (rcs : List ReceiverChain) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0, r1] =>
      ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
        | some idx => r0 = 1#64 ∧ r1 = BitVec.ofNat 64 idx
        | none => r0 = 0#64⌝ ∗
      ProtoChainSliceOwn block bufPtr .full (rcs.map .ofReceiverChain) ∗
      PublicKeyAt theirEkPtr dqEk theirEk
  | _, _ => ⌜False⌝

private def drErrExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey) :
    Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (drErrSymAddr pl) drConsumeMsgKey_ccTable
    |>.withCall 2 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)))
    |>.withCallFam 3 3 (fun (x : Nat × Nat) =>
      mkV4GprSpec 3 2 1 (rdlAllocPre m.Heap x.1 x.2) (rdlAllocPost m.Heap m.Block x.1 x.2)))
    |>.withCallFam 9 6 (fun (x : BitVec 64 × Nat × Nat × Nat) =>
      mkV4GprSpec 6 3 0 (deallocPre m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2)
        (deallocPost m.Heap x.2.2.1 x.2.2.2)))
    |>.withCallFam 8 5 (fun (x : BitVec 64 × List (BitVec 8) × Nat × Nat) =>
      mkV4GprSpec 5 3 1 (memmovePre x.1 x.2.1 x.2.2.1 x.2.2.2)
        (memmovePost x.1 x.2.1 x.2.2.1 x.2.2.2)))
    |>.withCallFam 0 1 (fun (x : BitVec 64 × List ReceiverChain) =>
      mkV4GprSpec 1 3 2 (findRecvPre m.Block theirEkPtr dqEk theirEk x.1 x.2)
        (findRecvPost m.Block theirEkPtr dqEk theirEk x.1 x.2))

private theorem drErrExt_calls_find {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (bufPtr : BitVec 64) (rcs : List ReceiverChain) :
    (drErrExt m theirEkPtr dqEk theirEk).calls 0 1
      (mkV4GprSpec 1 3 2 (findRecvPre m.Block theirEkPtr dqEk theirEk bufPtr rcs)
        (findRecvPost m.Block theirEkPtr dqEk theirEk bufPtr rcs)) :=
  Arm64EnvCtx.withCallFam_self _ 0 1 _ (bufPtr, rcs)

private theorem drErrExt_calls_memmove {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    (drErrExt m theirEkPtr dqEk theirEk).calls 8 5
      (mkV4GprSpec 5 3 1 (memmovePre base bufBs dstOff srcOff)
        (memmovePost base bufBs dstOff srcOff)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 8 5 _ (base, bufBs, dstOff, srcOff))

private theorem drErrExt_calls_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (ptr : BitVec 64) (req pa sa : Nat) :
    (drErrExt m theirEkPtr dqEk theirEk).calls 9 6
      (mkV4GprSpec 6 3 0 (deallocPre m.Heap m.Block ptr req pa sa) (deallocPost m.Heap pa sa)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 9 6 _ (ptr, req, pa, sa)))

private theorem drErrExt_calls_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (pa sa : Nat) :
    (drErrExt m theirEkPtr dqEk theirEk).calls 3 3
      (mkV4GprSpec 3 2 1 (rdlAllocPre m.Heap pa sa) (rdlAllocPost m.Heap m.Block pa sa)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 3 3 _ (pa, sa))))

private theorem drErrExt_calls_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey) :
    (drErrExt m theirEkPtr dqEk theirEk).calls 2 2
      (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inl ⟨rfl, rfl, rfl⟩))))

private theorem dr_err_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Arm64ExtSound onExit ctx (drErrExt m theirEkPtr dqEk theirEk) (drErrStackOf stackRem) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (drErrSymAddr pl) drConsumeMsgKey_ccTable) (drErrStackOf stackRem) .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 2) (ccId := 2) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    h0 rfl (Nat.zero_le _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Nat × Nat) (sym := 3) (ccId := 3)
    (nArgs := 2) (nRets := 1)
    (abiSpec := fun x => rdlAllocSpec m.Heap m.Block x.1 x.2 m.mallocStackNeed)
    (preFn := fun x => rdlAllocPre m.Heap x.1 x.2)
    (postFn := fun x => rdlAllocPost m.Heap m.Block x.1 x.2)
    h1 rfl (fun _ => hst_alloc) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => rust_alloc_in_runtime_ctx m x.1 x.2 hpl.runtime hrt hm)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × Nat × Nat × Nat)
    (sym := 9) (ccId := 6) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x => freeBlockNoRefundSpec m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2 m.freeStackNeed)
    (preFn := fun x => deallocPre m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2)
    (postFn := fun x => deallocPost m.Heap x.2.2.1 x.2.2.2)
    h2 rfl (fun _ => hst_free) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => dealloc_no_refund_in_runtime_ctx m x.1 x.2.1 x.2.2.1 x.2.2.2 hpl hrt hm)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × List (BitVec 8) × Nat × Nat)
    (sym := 8) (ccId := 5) (nArgs := 3) (nRets := 1)
    (abiSpec := fun x => memmoveInBufSpec x.1 x.2.1 x.2.2.1 x.2.2.2)
    (preFn := fun x => memmovePre x.1 x.2.1 x.2.2.1 x.2.2.2)
    (postFn := fun x => memmovePost x.1 x.2.1 x.2.2.1 x.2.2.2)
    h3 rfl (fun _ => Nat.zero_le _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hmemmove x.1 x.2.1 x.2.2.1 x.2.2.2)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × List ReceiverChain)
    (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 2)
    (abiSpec := fun x => findReceiverChainIndexSpec m.Block x.1 theirEkPtr .full dqEk x.2 theirEk)
    (preFn := fun x => findRecvPre m.Block theirEkPtr dqEk theirEk x.1 x.2)
    (postFn := fun x => findRecvPost m.Block theirEkPtr dqEk theirEk x.1 x.2)
    h4 rfl (fun _ => hst_find) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => find_receiver_chain_index_atom_ok m.Block x.1 theirEkPtr .full dqEk x.2 theirEk
      hpl hcore hfind hro hlog hbb hlog_align hlog_bnd)

private theorem dr_err_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (stackRem : Nat) (hst_alloc : m.mallocStackNeed ≤ stackRem) (hst_free : m.freeStackNeed ≤ stackRem)
    (hst_find : 384 ≤ stackRem)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    Arm64ProgLinked onExit ctx drErrProg (drErrExt m theirEkPtr dqEk theirEk) (drErrStackOf stackRem) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
  have hven : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded ratchetConsumeMessageKeyAtom drConsumeMsgKey_hints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers ratchetConsumeMessageKeyAtom.id))
  have hExt := dr_err_ext_sound m theirEkPtr dqEk theirEk stackRem
    hst_alloc hst_free hst_find hpl hcore hfind hro hrt hm hlog hbb hmemmove hlog_align hlog_bnd
  refine (arm64ProgLinked_empty hExt).add (sym := 99) (mf := drErrMidFn) (cc := drConsumeMsgKey_cc) rfl ?_
  intro envCtx hSym _ _ hEnv
  refine drConsumeMsgKey_lowerSoundWith_liveVeneers onExit pl ctx envCtx stackRem
    (fun d => drErrStackOf stackRem d.sym) hcode hven ?_ ?_ ?_ ?_
  · intro d hd
    simp only [drConsumeMsgKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
  · intro desc calleeCc sig spec hmem hCc hSig hCall
    have hTarget : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
        pl.resolveTarget desc.target desc.addend = drErrSymAddr pl desc.sym := by
      simp only [drConsumeMsgKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, rfl, ?_⟩ <;>
        simp [drErrSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero]
      rfl
    refine ⟨hTarget.2.1, ?_⟩
    rw [hTarget.2.2]
    rw [hTarget.1] at hSig
    exact hEnv desc.sym desc.ccId calleeCc sig spec hCc hSig hCall
  · intro desc hmem
    rw [hSym]
    simp only [drConsumeMsgKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      simp [drErrExt, LinkPlacement.resolveTarget, BitVec.add_zero] <;> rfl
  · intro desc hmem
    rw [hSym]
    simp only [drConsumeMsgKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp [drErrExt, LinkPlacement.resolveTarget, BitVec.add_zero] <;> rfl

private def drBlkCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := drErrProg
    ext := drErrExt m theirEkPtr dqEk theirEk
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := drConsumeMsgKey_l2
    ab := ab
    post := post
    tailPost := post }

private def drPost {ab : AllocaId → BitVec 64} (k : List Val → SepProp) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic drConsumeMsgKey_l2.allocas ab ∗ k rets)

private theorem sret_split_err (p : BitVec 64) :
    ptsToUninit p 0x58 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 32) := by
  have s1 := ptsToUninit_add (addr := p) (m := 4) (n := 84) (by decide +kernel)
  have s2 := ptsToUninit_add (addr := p + 4#64) (m := 4) (n := 80) (by decide +kernel)
  have s3 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 72) (by decide +kernel)
  have s4 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 64) (by decide +kernel)
  have s5 := ptsToUninit_add (addr := p + 24#64) (m := 32) (n := 32) (by decide +kernel)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at s1 s2 s3 s4 s5
  rw [s1, s2, s3, s4, s5]

private theorem leBytes64_bvInsertBits_32 (lo hi : BitVec 32) :
    leBytes64 (ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64)) =
      leBytes32 lo ++ leBytes32 hi := by
  have heq : ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64) =
      lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32) := by
    unfold ProofLib.V4.bvInsertBits; bv_solve
  rw [heq, leBytes64_or_u32_shl32]

private theorem dr_dup_msg_b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (k : List Val → SepProp)
    (sretPtr : BitVec 64) (ckIdx counter : BitVec 32) (R : SepProp)
    (hab : (ab 0).toNat + 384 ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.duplicatedMessage ckIdx counter)) ∗
        R ⊢ |==> k []) :
    (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 0x58 ∗ ptsToUninit (ab 0) 384 ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 8
        [.int .w64 (counter.zeroExtend 64), .int .w64 sretPtr, .int .w64 (ckIdx.zeroExtend 64)] := by
  dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
  rw [sret_split_err sretPtr]
  unfold MaxLogOffCtx
  prog_enter
  prog_pure_n 7
  prog_materialize (sretPtr + 4#64)
  intro pad4 hpad4
  prog_materialize (sretPtr + 24#64)
  intro speTail32 hspeTail32
  prog_materialize (sretPtr + 56#64)
  intro outTail32 houtTail32
  prog_steps_block
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  dsimp only [drPost]
  have htag23 : (9223372036854775831#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 23 := by
    decide +kernel
  have hp40 :
      (ptsTo (sretPtr + 16#64) .full (leBytes64 (ProofLib.V4.bvInsertBits 32 32 (ckIdx.zeroExtend 64) (counter.zeroExtend 64))) ∗
        ptsTo (sretPtr + 24#64) .full speTail32) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32) := by
    rw [leBytes64_bvInsertBits_32]
    have ha := ptsTo_append (addr := sretPtr + 16#64) (dq := .full)
      (bs1 := leBytes32 ckIdx ++ leBytes32 counter) (bs2 := speTail32) (by simp [hspeTail32])
    simp only [List.length_append, AtomSep.Pure.leBytes32_length, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega]; exact ha.symm
  have hpack :
      (ptsTo sretPtr .full (leBytes32 2#32) ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 23)) ∗
        ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32) ∗
        ptsTo (sretPtr + 56#64) .full outTail32) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.duplicatedMessage ckIdx counter)) := by
    dsimp only [ConsumeMessageKeyResultOwn, SignalProtocolErrorOwn, ptsToU32, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ outTail32)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, hpad4, houtTail32⟩, emp_sepConj]
    have hspe :
        (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 23)) ∗
          ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32)) ⊢
        ∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv (.duplicatedMessage ckIdx counter)⌝ ∗
          SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv := by
      refine Entails.trans ?_ (sepExists_intro _ (.copy 23 (leBytes32 ckIdx ++ leBytes32 counter ++ speTail32)))
      dsimp only [SignalProtocolErrorValOwn, ptsToU64]
      rw [pure_eq_emp ⟨speTail32, hspeTail32, rfl⟩, emp_sepConj,
          pure_eq_emp ⟨by bv_omega, rfl, by simp [hspeTail32]⟩, emp_sepConj]; exact Entails.rfl
    sep_rw [hspe]; sep_frame
  simp only [Val.encodeLE, htag23]
  refine Entails.trans (Q := (|==> k []) ∗ ptsToUninit (ab 0) 384) ?_
    (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))))
  · sep_rw [Entails.of_eq hp40, hpack]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hret) (by sep_cancel))
  · prog_reclaim

private theorem dr_too_far_b11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rsPtr theirEkPtr ckPtr sretPtr : BitVec 64)
    (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (mtReg addrPtr addrLen : BitVec 64) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) (k : List Val → SepProp) (R : SepProp)
    (hab : (ab 0).toNat + 384 ≤ 2 ^ 64)
    (hmax_lt : rs.maxForwardJumps < (counter - ck.index).toNat)
    (hmaxJumps : rs.maxForwardJumps < 2 ^ 64) (hmt : mtReg.truncate 8 = messageTypeByte msgType)
    (hpa36 : mallocPhysCost 36 ≤ physAvail) (hsa36 : mallocSlotsCost 36 ≤ slotsAvail)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.invalidMessage msgType .tooFarInFuture)) ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗
        m.Heap (physAvail - mallocPhysCost 36) (slotsAvail - mallocSlotsCost 36) ∗ R ⊢ |==> k []) :
    (MaxLogOffCtx pl ∗ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ∗
      RODataAtomLoaded cst16_off190Atom pl ∗ ptsToUninit sretPtr 0x58 ∗
      RatchetStateOwn m.Block rsPtr .full rs ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (ab 0) 124 ∗ ptsTo (ab 0 + 124#64) .full (leBytes32 counter) ∗
      ptsTo (ab 0 + 128#64) .full (leBytes64 addrPtr) ∗
      ptsTo (ab 0 + 136#64) .full (leBytes64 addrLen) ∗
      ptsToUninit (ab 0 + 144#64) 4 ∗ ptsTo (ab 0 + 148#64) .full (leBytes32 ck.index) ∗
      ptsToUninit (ab 0 + 152#64) 8 ∗ ptsToUninit (ab 0 + 160#64) 224 ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 11
        [.int .w64 ckPtr, .int .w64 mtReg, .int .w64 ((counter - ck.index).zeroExtend 64),
         .int .w64 (counter.zeroExtend 64), .int .w64 sretPtr, .int .w64 rsPtr,
         .int .w64 theirEkPtr, .int .w64 (ab 0 + 256#64), .int .w64 (ck.index.zeroExtend 64),
         .int .w64 (ab 0 + 384#64)] := by
  dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
  refine Entails.trans (Q := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
  unfold RatchetStateOwn; rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun padRs => ?_
  rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hrs176, hpadRs⟩ => ?_
  prog_enter
  prog_steps_block
  have hnot_ule : (BitVec.zeroExtend 64 (counter - ck.index)).ule (BitVec.ofNat 64 rs.maxForwardJumps) = false := by
    cases h : (BitVec.zeroExtend 64 (counter - ck.index)).ule (BitVec.ofNat 64 rs.maxForwardJumps) with
    | false => rfl
    | true =>
      exfalso
      have htn : ((counter - ck.index).zeroExtend 64).toNat ≤ (BitVec.ofNat 64 rs.maxForwardJumps).toNat :=
        BitVec.ule_iff_le.mp h
      rw [ofNat64_toNat hmaxJumps] at htn
      have hz : ((counter - ck.index).zeroExtend 64).toNat = (counter - ck.index).toNat := by bv_omega
      omega
  rw [hnot_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hrepack_rs :
      (VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
        ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
        ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (rsPtr + 0xac#64) .full padRs) ⊢
      RatchetStateOwn m.Block rsPtr .full rs := by
    unfold RatchetStateOwn; refine Entails.trans ?_ (sepExists_intro _ padRs)
    rw [pure_eq_emp ⟨hrs176, hpadRs⟩, emp_sepConj]; exact Entails.rfl
  refine Entails.trans (by sep_rw [hrepack_rs]; exact Entails.rfl) ?_
  unfold MaxLogOffCtx
  prog_enter
  prog_steps_block
  have hsret_sp : ptsToUninit sretPtr 0x58 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 4 ∗
       ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗
       ptsToUninit (sretPtr + 32#64) 8 ∗ ptsToUninit (sretPtr + 40#64) 1 ∗
       ptsToUninit (sretPtr + 41#64) 15 ∗ ptsToUninit (sretPtr + 56#64) 32) := by
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun q a b h => ptsToUninit_add h
    rw [show (0x58 : Nat) = 4 + (4 + (16 + (8 + (8 + (1 + (15 + 32)))))) from rfl]
    repeat (rw [sp _ _ _ (by decide +kernel)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsret_sp]
  prog_enter
  prog_materialize (sretPtr + 4#64)
  intro pad4 hpad4
  prog_materialize (sretPtr + 41#64)
  intro tail15 htail15
  prog_materialize (sretPtr + 56#64)
  intro outTail32 houtTail32
  prog_ext_call! (drErrExt_calls_shim m theirEkPtr dqEk theirEk) => _
  prog_steps_block
  prog_ext_call! (drErrExt_calls_alloc m theirEkPtr dqEk theirEk physAvail slotsAvail) => strBuf
  rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hstrNe, _, _, hstrBnd⟩ => ?_
  prog_steps_block
  have hstr_ne : (strBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hstrNe
  rw [hstr_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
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
        lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 32 := by decide +kernel
    refine Entails.trans (roDataAtomLoaded_noRelocs rfl (by decide +kernel)) ?_
    conv => lhs; rw [hsp]
    rw [ptsTo_append (by decide +kernel), ptsTo_append (by decide +kernel)]
    simp only [show (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16).length = 16 by decide +kernel,
      show (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16 ++
        (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 16).take 16).length = 32 by decide +kernel]
    sep_perm
  have hro190_open : RODataAtomLoaded cst16_off190Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes :=
    roDataAtomLoaded_noRelocs rfl (by decide +kernel)
  have hstr_sp : ptsToUninit strBuf (36#64).toNat =
      (ptsToUninit strBuf 16 ∗ ptsToUninit (strBuf + 16#64) 16 ∗ ptsToUninit (strBuf + 32#64) 4) := by
    rw [show (36#64 : BitVec 64).toNat = 16 + (16 + 4) from rfl,
        ptsToUninit_add (by decide +kernel), ptsToUninit_add (by decide +kernel)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by rw [hstr_sp]; sep_rw [hro292_open, hro190_open]; exact Entails.rfl) ?_
  have hsym4 :
      (ProofLib.Core.V5.progArch arm64V4Arch .erased drErrProg
        (drErrExt m theirEkPtr dqEk theirEk) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
        (drErrExt m theirEkPtr dqEk theirEk) 4 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id := rfl
  have hsym5 :
      (ProofLib.Core.V5.progArch arm64V4Arch .erased drErrProg
        (drErrExt m theirEkPtr dqEk theirEk) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
        (drErrExt m theirEkPtr dqEk theirEk) 5 =
      pl.atomAddr cst16_off190Atom.id := rfl
  rw [← hsym4, ← hsym5]
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  dsimp only [drPost]
  have hmt8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 mtReg)) =
      messageTypeByte msgType := by
    rw [← hmt]; bv_omega
  have hcst190 :
      Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes
        (List.drop 0 cst16_off190Atom.bytes))) =
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 24) ++ leBytes64 36#64 := by decide +kernel
  let bs1 := Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes
    (List.drop 0 (lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.take 16))))
  let bs2 := Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes
    (List.drop 0 ((lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.bytes.drop 16).take 16))))
  have hbs1_len : bs1.length = 16 := by decide +kernel
  have hbs2_len : bs2.length = 16 := by decide +kernel
  let strBs := (bs1 ++ bs2) ++ leBytes32 1701999988#32
  have hstr_merge :
      (ptsTo strBuf .full bs1 ∗ ptsTo (strBuf + 16#64) .full bs2 ∗
        ptsTo (strBuf + 32#64) .full (leBytes32 1701999988#32)) =
      ptsTo strBuf .full strBs := by
    have h1 := ptsTo_append (addr := strBuf) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
    have h2 := ptsTo_append (addr := strBuf) (dq := .full) (bs1 := bs1 ++ bs2)
      (bs2 := leBytes32 1701999988#32) (by simp [hbs1_len, hbs2_len])
    simp only [hbs1_len, List.length_append, hbs2_len, Nat.reduceAdd] at h1 h2
    dsimp only [strBs]; rw [← sepConj_assoc, ← h1, ← h2]
  have hvec :
      (ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes64 36#64) ∗
        ptsTo (sretPtr + 24#64) .full (leBytes64 strBuf) ∗
        ptsTo (sretPtr + 32#64) .full (leBytes64 36#64) ∗
        ptsTo strBuf .full strBs ∗ m.Block strBuf (36#64).toNat) ⊢
      RustVecU8Own m.Block ((sretPtr + 8#64) + 8#64) .full strBs := by
    dsimp only [RustVecU8Own, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ 36)
    refine Entails.trans ?_ (sepExists_intro _ strBuf)
    have h36_ne0 : ¬ (36 : Nat) = 0 := by decide +kernel
    have hstr_len : strBs.length = 36 := by simp [strBs, hbs1_len, hbs2_len]
    simp only [h36_ne0, hstr_len, Nat.sub_self, BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte,
      ptsToUninit_zero, show (36#64 : BitVec 64).toNat = 36 from rfl]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl _, by decide +kernel, hstrNe, hstrBnd⟩, emp_sepConj]
    sep_perm
  have ht16 :
      (ptsTo (sretPtr + 40#64) .full [messageTypeByte msgType] ∗ ptsTo (sretPtr + 41#64) .full tail15) =
      ptsTo ((sretPtr + 8#64) + 32#64) .full (messageTypeByte msgType :: tail15) := by
    have ha := ptsTo_append (addr := sretPtr + 40#64) (dq := .full)
      (bs1 := [messageTypeByte msgType]) (bs2 := tail15) (by simp [htail15])
    rw [List.length_singleton, show (sretPtr + 40#64) + 1#64 = sretPtr + 41#64 by bv_omega] at ha
    rw [show (sretPtr + 8#64) + 32#64 = sretPtr + 40#64 by bv_omega]; exact ha.symm
  have hpack :
      (ptsTo sretPtr .full (leBytes32 2#32) ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 24)) ∗
        RustVecU8Own m.Block ((sretPtr + 8#64) + 8#64) .full strBs ∗
        ptsTo ((sretPtr + 8#64) + 32#64) .full (messageTypeByte msgType :: tail15) ∗
        ptsTo (sretPtr + 56#64) .full outTail32) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.invalidMessage msgType .tooFarInFuture)) := by
    dsimp only [ConsumeMessageKeyResultOwn, SignalProtocolErrorOwn, ptsToU32, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ outTail32)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, hpad4, houtTail32⟩, emp_sepConj]
    have hspe :
        (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 24)) ∗
          RustVecU8Own m.Block ((sretPtr + 8#64) + 8#64) .full strBs ∗
          ptsTo ((sretPtr + 8#64) + 32#64) .full (messageTypeByte msgType :: tail15)) ⊢
        ∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv (.invalidMessage msgType .tooFarInFuture)⌝ ∗
          SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv := by
      refine Entails.trans ?_ (sepExists_intro _ (.withString 24 strBs (messageTypeByte msgType :: tail15)))
      dsimp only [SignalProtocolErrorValOwn, ptsToU64]
      rw [pure_eq_emp ⟨strBs, tail15, htail15, rfl⟩, emp_sepConj,
          pure_eq_emp ⟨by bv_omega, rfl, by simp [htail15]⟩, emp_sepConj]; exact Entails.rfl
    sep_rw [hspe]; sep_frame
  have h8_sp : ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 24) ++ leBytes64 36#64) =
      (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 24)) ∗
       ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes64 36#64)) := by
    simpa only [AtomSep.Pure.leBytes64_length] using
      ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
        (bs1 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 24)) (bs2 := leBytes64 36#64) (by decide +kernel)
  have h36_tn : (36#64 : BitVec 64).toNat = 36 := rfl
  rw [hcst190]
  simp only [Val.encodeLE, Val.as64, Val.asInt, hmt8]
  rw [h8_sp]
  have hstep1 :
      (ptsTo sretPtr .full (leBytes32 2#32) ∗
        (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 24)) ∗
          ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes64 36#64)) ∗
        ptsTo (sretPtr + 32#64) .full (leBytes64 36#64) ∗
        ptsTo (sretPtr + 24#64) .full (leBytes64 strBuf) ∗
        ptsTo (strBuf + 32#64) .full (leBytes32 1701999988#32) ∗
        ptsTo (strBuf + 16#64) .full bs2 ∗ ptsTo strBuf .full bs1 ∗
        ptsTo (sretPtr + 40#64) .full [messageTypeByte msgType] ∗
        ptsTo (sretPtr + 56#64) .full outTail32 ∗ ptsTo (sretPtr + 41#64) .full tail15 ∗
        ptsTo (sretPtr + 4#64) .full pad4 ∗
        m.Block strBuf (36#64).toNat ∗
        m.Heap (physAvail - mallocPhysCost (36#64).toNat) (slotsAvail - mallocSlotsCost (36#64).toNat) ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗ R) ⊢ |==> k [] := by
    rw [h36_tn]
    refine Entails.trans ?_ hret
    sep_rw [Entails.of_eq hstr_merge, hvec, Entails.of_eq ht16, hpack]; sep_perm
  refine Entails.trans (Q := (|==> k []) ∗
      (ptsTo (ab 0 + 152#64) .full (leBytes64 ((counter - ck.index).zeroExtend 64)) ∗
        ptsToUninit (ab 0) 124 ∗ ptsTo (ab 0 + 124#64) .full (leBytes32 counter) ∗
        ptsTo (ab 0 + 128#64) .full (leBytes64 addrPtr) ∗
        ptsTo (ab 0 + 136#64) .full (leBytes64 addrLen) ∗
        ptsToUninit (ab 0 + 144#64) 4 ∗ ptsTo (ab 0 + 148#64) .full (leBytes32 ck.index) ∗
        ptsToUninit (ab 0 + 160#64) 224)) ?_
    (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))))
  · refine Entails.trans (by dsimp only [bs1, bs2, Val.encodeLE]; sep_cancel) (sepConj_mono_left _ hstep1)
  · prog_reclaim

private theorem bupd_forget_entry_alloca (p : BitVec 64) (c1 c2 : BitVec 32) (a1 a2 : BitVec 64) :
    (ptsToUninit p 124 ∗ ptsTo (p + 124#64) .full (leBytes32 c1) ∗
      ptsTo (p + 128#64) .full (leBytes64 a1) ∗ ptsTo (p + 136#64) .full (leBytes64 a2) ∗
      ptsToUninit (p + 144#64) 4 ∗ ptsTo (p + 148#64) .full (leBytes32 c2) ∗
      ptsToUninit (p + 152#64) 8 ∗ ptsToUninit (p + 160#64) 224) ⊢ |==> ptsToUninit p 384 := by
  have f1 : ptsTo (p + 124#64) .full (leBytes32 c1) ⊢ |==> ptsToUninit (p + 124#64) 4 :=
    ptsTo_uninit_of_full (p + 124#64) (leBytes32 c1)
  have f2 : ptsTo (p + 128#64) .full (leBytes64 a1) ⊢ |==> ptsToUninit (p + 128#64) 8 :=
    ptsTo_uninit_of_full (p + 128#64) (leBytes64 a1)
  have f3 : ptsTo (p + 136#64) .full (leBytes64 a2) ⊢ |==> ptsToUninit (p + 136#64) 8 :=
    ptsTo_uninit_of_full (p + 136#64) (leBytes64 a2)
  have f4 : ptsTo (p + 148#64) .full (leBytes32 c2) ⊢ |==> ptsToUninit (p + 148#64) 4 :=
    ptsTo_uninit_of_full (p + 148#64) (leBytes32 c2)
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_pair (bupd_pair f1 f2) (bupd_pair f3 f4)))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun q a b h => ptsToUninit_add h
  conv => rhs; rw [show (384 : Nat) = 124 + (4 + (8 + (8 + (4 + (4 + (8 + 224)))))) from rfl]
  repeat (conv => rhs; rw [sp _ _ _ (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem bv64_step_104 (mkBuf : BitVec 64) (pos : Nat) :
    ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 56#64) + 104#64 =
      (mkBuf + BitVec.ofNat 64 (104 * (pos + 1))) + 56#64 := by bv_omega

private theorem bv64_sub_104 (rem' : Nat) :
    BitVec.ofNat 64 (104 * (rem' + 1)) - 104#64 = BitVec.ofNat 64 (104 * rem') := by bv_omega

private theorem bv64_sub_104_len (n : Nat) (hn : 1 ≤ n) :
    BitVec.ofNat 64 (104 * n) - 104#64 = BitVec.ofNat 64 (104 * (n - 1)) := by
  cases n with
  | zero => omega
  | succ m => simpa using bv64_sub_104 m

private theorem vec_empty_payload_eq (block : BitVec 64 → Nat → SepProp) (cap : Nat) (bufPtr : BitVec 64) :
    (if cap = 0 then emp
     else ptsTo bufPtr .full [] ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 0) cap ∗ block bufPtr cap) =
    OptVecBlock block cap bufPtr := by
  by_cases hc0 : cap = 0
  · subst hc0; simp only [OptVecBlock, ↓reduceIte]
  · simp only [OptVecBlock, hc0, ↓reduceIte, AtomSep.ptsTo_nil, emp_sepConj]
    rw [show bufPtr + BitVec.ofNat 64 0 = bufPtr by bv_omega]

private theorem alloca_split_b50 (p : BitVec 64) :
    ptsToUninit p 384 =
      (ptsToUninit p 40 ∗
       ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗
       ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 4 ∗ ptsToUninit (p + 76#64) 4 ∗
       ptsToUninit (p + 80#64) 8 ∗ ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8 ∗
       ptsToUninit (p + 104#64) 56 ∗ ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 48 ∗
       ptsToUninit (p + 224#64) 32 ∗ ptsToUninit (p + 256#64) 16 ∗ ptsToUninit (p + 272#64) 112) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [show (384 : Nat) = 40 + (8 + (8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 +
        (56 + (16 + (48 + (32 + (16 + 112)))))))))))))) from rfl]
  repeat (rw [sp _ _ _ (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem alloca_split_b59_lo (p : BitVec 64) :
    ptsToUninit p 40 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 4 ∗ ptsToUninit (p + 20#64) 4 ∗ ptsToUninit (p + 24#64) 8 ∗
       ptsToUninit (p + 32#64) 4 ∗ ptsToUninit (p + 36#64) 4) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [show (40 : Nat) = 4 + (4 + (8 + (4 + (4 + (8 + (4 + 4)))))) from rfl]
  repeat (rw [sp _ _ _ (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem alloca_split_b59_hi (p : BitVec 64) :
    ptsToUninit (p + 224#64) 32 =
      (ptsToUninit (p + 224#64) 7 ∗ ptsToUninit (p + 231#64) 1 ∗ ptsToUninit (p + 232#64) 8 ∗
       ptsToUninit (p + 240#64) 1 ∗ ptsToUninit (p + 241#64) 7 ∗ ptsToUninit (p + 248#64) 2 ∗
       ptsToUninit (p + 250#64) 1 ∗ ptsToUninit (p + 251#64) 5) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [show (32 : Nat) = 7 + (1 + (8 + (1 + (7 + (2 + (1 + 5)))))) from rfl]
  repeat (rw [sp _ _ _ (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem sret_split_found (p : BitVec 64) :
    ptsToUninit p 0x58 =
      (ptsToUninit p 8 ∗
       ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 1 ∗
       ptsToUninit (p + 27#64) 4 ∗ ptsToUninit (p + 31#64) 1 ∗
       ptsToUninit (p + 32#64) 8 ∗
       ptsToUninit (p + 40#64) 2 ∗ ptsToUninit (p + 42#64) 1 ∗
       ptsToUninit (p + 43#64) 8 ∗ ptsToUninit (p + 51#64) 8 ∗ ptsToUninit (p + 59#64) 8 ∗
       ptsToUninit (p + 67#64) 1 ∗ ptsToUninit (p + 68#64) 4 ∗ ptsToUninit (p + 72#64) 3 ∗
       ptsToUninit (p + 75#64) 8 ∗ ptsToUninit (p + 83#64) 1 ∗ ptsToUninit (p + 84#64) 4) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [show (0x58 : Nat) = 8 + (8 + (8 + (2 + (1 + (4 + (1 + (8 +
        (2 + (1 + (8 + (8 + (8 + (1 + (4 + (3 + (8 + (1 + 4))))))))))))))))) from rfl]
  repeat (rw [sp _ _ _ (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem eq_leBytes16 {bs : List (BitVec 8)} (h : bs.length = 2) :
    bs = leBytes16 (word16OfBytesLE bs 0) := by
  have h1 := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (show bs.length ≤ 2 by omega)] at h1
  exact h1.symm

private theorem eq_leBytes32 {bs : List (BitVec 8)} (h : bs.length = 4) :
    bs = leBytes32 (word32OfBytesLE bs 0) := by
  have h1 := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (show bs.length ≤ 4 by omega)] at h1
  exact h1.symm

private theorem eq_leBytes64 {bs : List (BitVec 8)} (h : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := by
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (show bs.length ≤ 8 by omega)] at h1
  exact h1.symm

private theorem eq_singleton {bs : List (BitVec 8)} (h : bs.length = 1) : ∃ b, bs = [b] := by
  rcases bs with _ | ⟨b, _ | _⟩ <;> simp at h; exact ⟨b, rfl⟩

private theorem val_eq_int_w64 {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> simp [Val.ty] at h; exact ⟨x, rfl⟩
  | _ => simp [Val.ty] at h

private theorem pack_sret_tail52 (p : BitVec 64)
    (b36 b40 b42 b43 b51 b59 b67 b68 b71 b75 b83 b84 : List (BitVec 8))
    (h36 : b36.length = 4) (h40 : b40.length = 2) (h42 : b42.length = 1)
    (h43 : b43.length = 8) (h51 : b51.length = 8) (h59 : b59.length = 8)
    (h67 : b67.length = 1) (h68 : b68.length = 3) (h71 : b71.length = 4)
    (h75 : b75.length = 8) (h83 : b83.length = 1) (h84 : b84.length = 4) :
    ∃ tail52 : List (BitVec 8), tail52.length = 52 ∧
      (ptsTo (p + 36#64) .full b36 ∗ ptsTo (p + 40#64) .full b40 ∗
       ptsTo (p + 42#64) .full b42 ∗ ptsTo (p + 43#64) .full b43 ∗
       ptsTo (p + 51#64) .full b51 ∗ ptsTo (p + 59#64) .full b59 ∗
       ptsTo (p + 67#64) .full b67 ∗ ptsTo (p + 68#64) .full b68 ∗
       ptsTo (p + 71#64) .full b71 ∗ ptsTo (p + 75#64) .full b75 ∗
       ptsTo (p + 83#64) .full b83 ∗ ptsTo (p + 84#64) .full b84) =
      ptsTo (p + 0x24#64) .full tail52 := by
  have m : ∀ (q r : BitVec 64) (a b : List (BitVec 8)),
      r = q + BitVec.ofNat 64 a.length → a.length + b.length ≤ 2 ^ 64 →
      (ptsTo q .full a ∗ ptsTo r .full b) = ptsTo q .full (a ++ b) := by
    intro q r a b hr hle; subst hr; exact (ptsTo_append hle).symm
  refine ⟨b36 ++ (b40 ++ (b42 ++ (b43 ++ (b51 ++ (b59 ++ (b67 ++ (b68 ++ (b71 ++ (b75 ++ (b83 ++ b84)))))))))),
    by simp [h36, h40, h42, h43, h51, h59, h67, h68, h71, h75, h83, h84], ?_⟩
  rw [m (p + 83#64) (p + 84#64) _ _ (by simp [h83, BitVec.add_assoc]) (by simp [h83, h84]),
      m (p + 75#64) (p + 83#64) _ _ (by simp [h75, BitVec.add_assoc]) (by simp [h75, h83, h84]),
      m (p + 71#64) (p + 75#64) _ _ (by simp [h71, BitVec.add_assoc]) (by simp [h71, h75, h83, h84]),
      m (p + 68#64) (p + 71#64) _ _ (by simp [h68, BitVec.add_assoc]) (by simp [h68, h71, h75, h83, h84]),
      m (p + 67#64) (p + 68#64) _ _ (by simp [h67, BitVec.add_assoc]) (by simp [h67, h68, h71, h75, h83, h84]),
      m (p + 59#64) (p + 67#64) _ _ (by simp [h59, BitVec.add_assoc]) (by simp [h59, h67, h68, h71, h75, h83, h84]),
      m (p + 51#64) (p + 59#64) _ _ (by simp [h51, BitVec.add_assoc]) (by simp [h51, h59, h67, h68, h71, h75, h83, h84]),
      m (p + 43#64) (p + 51#64) _ _ (by simp [h43, BitVec.add_assoc]) (by simp [h43, h51, h59, h67, h68, h71, h75, h83, h84]),
      m (p + 42#64) (p + 43#64) _ _ (by simp [h42, BitVec.add_assoc]) (by simp [h42, h43, h51, h59, h67, h68, h71, h75, h83, h84]),
      m (p + 40#64) (p + 42#64) _ _ (by simp [h40, BitVec.add_assoc]) (by simp [h40, h42, h43, h51, h59, h67, h68, h71, h75, h83, h84]),
      m (p + 36#64) (p + 40#64) _ _ (by simp [h36, BitVec.add_assoc]) (by simp [h36, h40, h42, h43, h51, h59, h67, h68, h71, h75, h83, h84])]

private theorem dr_lt_found_sret_b59 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr sretPtr sBuf : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey)
    (u2 ctr64 ck64 x22 w23 b15 : BitVec 64)
    (mk : MessageKeyGenerator) (sCap : Nat)
    (ab : AllocaId → BitVec 64) (k : List Val → SepProp) (R_ab R : SepProp)
    (hsPtr_eq : (x22 >>> 40) ||| ((w23 ||| (b15 <<< 32)) <<< 24) = sBuf)
    (hsLe : mk.seed.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hsNz : sBuf ≠ 0#64)
    (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 384 ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hfg_ab : R_ab ⊢ |==> (ptsToUninit (ab 0 + 48#64) 176 ∗ ptsToUninit (ab 0 + 264#64) 120))
    (hret : ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed mk)) ∗ R ⊢ |==> k []) :
    (ptsToUninit (ab 0) 40 ∗
      ptsTo (ab 0 + 40#64) .full (leBytes64 0#64) ∗
      ptsToUninit (ab 0 + 224#64) 32 ∗
      ptsTo (ab 0 + 256#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      R_ab ∗
      ptsToUninit sretPtr 0x58 ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full mk.seed ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 mk.seed.length) (sCap - mk.seed.length) ∗
         m.Block sBuf sCap) ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 59
        [.int .w64 u2, .int .w64 ctr64, .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 mk.seed.length >>> 24),
         .int .w64 (BitVec.ofNat 64 mk.seed.length <<< 40),
         .int .w64 ck64, .int .w64 (ab 0 + 384#64),
         .int .w64 (w23 ||| (b15 <<< 32)), .int .w64 (x22 >>> 40),
         .int .w64 (mk.counter.zeroExtend 64), .int .w64 1#64] := by
  dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
  rw [alloca_split_b59_lo (ab 0), alloca_split_b59_hi (ab 0), sret_split_found sretPtr]
  prog_enter
  prog_pure_n 7
  prog_materialize (ab 0 + 4#64); intro g4 hg4
  prog_materialize (ab 0 + 8#64); intro g8 hg8
  prog_materialize (ab 0 + 20#64); intro g20 hg20
  prog_materialize (ab 0 + 24#64); intro g24 hg24
  prog_materialize (ab 0 + 36#64); intro g36 hg36
  prog_materialize (ab 0 + 224#64); intro g224 hg224
  prog_materialize (ab 0 + 232#64); intro g232 hg232
  prog_materialize (ab 0 + 240#64); intro g240 hg240
  prog_materialize (ab 0 + 248#64); intro g248 hg248
  prog_materialize (ab 0 + 250#64); intro g250 hg250
  prog_materialize (sretPtr + 72#64); intro g72 hg72
  obtain ⟨b240, hb240⟩ := eq_singleton hg240
  obtain ⟨b250, hb250⟩ := eq_singleton hg250
  rw [eq_leBytes32 hg4, eq_leBytes64 hg8, eq_leBytes32 hg20, eq_leBytes64 hg24,
      eq_leBytes32 hg36, eq_leBytes64 hg232, hb240, eq_leBytes16 hg248, hb250]
  prog_steps_block
  -- Split g224 (7B) as 4 + 3 for the first overlapping load at ab 0 + 224
  have hg224_43 : ptsTo (ab 0 + 224#64) .full g224 =
      (ptsTo (ab 0 + 224#64) .full (leBytes32 (word32OfBytesLE (g224.take 4) 0)) ∗
       ptsTo (ab 0 + 228#64) .full (g224.drop 4)) := by
    have ha := ptsTo_append (addr := ab 0 + 224#64) (dq := .full)
      (bs1 := g224.take 4) (bs2 := g224.drop 4) (by simp [hg224])
    simp only [List.take_append_drop, List.length_take, hg224,
      show min 4 7 = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [← eq_leBytes32 (show (g224.take 4).length = 4 by simp [hg224])]; exact ha
  have hg224_34 : ptsTo (ab 0 + 224#64) .full g224 =
      (ptsTo (ab 0 + 224#64) .full (g224.take 3) ∗
       ptsTo (ab 0 + 227#64) .full (leBytes32 (word32OfBytesLE (g224.drop 3) 0))) := by
    have ha := ptsTo_append (addr := ab 0 + 224#64) (dq := .full)
      (bs1 := g224.take 3) (bs2 := g224.drop 3) (by simp [hg224])
    simp only [List.take_append_drop, List.length_take, hg224,
      show min 3 7 = 3 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [← eq_leBytes32 (show (g224.drop 3).length = 4 by simp [hg224])]; exact ha
  rw [hg224_43]
  prog_enter
  prog_steps_block
  -- Re-split g224 as 3 + 4 for the overlapping load at ab 0 + 227
  refine Entails.trans (by
    sep_rw [Entails.of_eq hg224_43.symm, Entails.of_eq hg224_34]; exact Entails.rfl) ?_
  prog_steps_block
  -- Split sretPtr + 68 (4B stored) + sretPtr + 72 (g72, 3B) into 68 (3B) + 71 (4B leBytes32) for the overlapping store at 71
  have hs68_sp : ∀ bs4 : List (BitVec 8), bs4.length = 4 →
      (ptsTo (sretPtr + 68#64) .full bs4 ∗ ptsTo (sretPtr + 72#64) .full g72) =
      (ptsTo (sretPtr + 68#64) .full (bs4.take 3) ∗
       ptsTo (sretPtr + 71#64) .full (leBytes32 (word32OfBytesLE (bs4.drop 3 ++ g72) 0))) := by
    intro bs4 hbs4
    have a1 := ptsTo_append (addr := sretPtr + 68#64) (dq := .full)
      (bs1 := bs4.take 3) (bs2 := bs4.drop 3) (by simp [hbs4])
    have a2 := ptsTo_append (addr := sretPtr + 71#64) (dq := .full)
      (bs1 := bs4.drop 3) (bs2 := g72) (by simp [hbs4, hg72])
    simp only [List.take_append_drop, List.length_take, List.length_drop, hbs4,
      show min 3 4 = 3 from rfl, show 4 - 3 = 1 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2
    rw [a1, sepConj_assoc, ← a2, ← eq_leBytes32 (show (bs4.drop 3 ++ g72).length = 4 by simp [hbs4, hg72])]
  simp only [Val.encodeLE, Val.asInt]
  refine Entails.trans (by
    sep_rw [Entails.of_eq (hs68_sp (leBytes32 (word32OfBytesLE (g224.take 4) 0))
      (AtomSep.Pure.leBytes32_length _))]; exact Entails.rfl) ?_
  prog_steps_block
  prog_enter
  prog_steps_block
  dsimp only [drPost]
  simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte,
    List.drop_zero,
    show List.take 8 (leBytes64 0#64) = leBytes64 0#64 by
      exact List.take_of_length_le (by simp),
    ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Split the merged w64 store at sretPtr (tag=1, pad4=g36) and sretPtr + 32 (mk.counter, g20)
  have hs0_sp :
      ptsTo sretPtr .full (leBytes64 (ProofLib.V4.bvInsertBits 32 32 1#64 (BitVec.zeroExtend 64 (word32OfBytesLE g36 0)))) =
      (ptsTo sretPtr .full (leBytes32 1#32) ∗ ptsTo (sretPtr + 4#64) .full (leBytes32 (word32OfBytesLE g36 0))) := by
    have h1 := leBytes64_bvInsertBits_32 1#32 (word32OfBytesLE g36 0)
    rw [show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl] at h1
    rw [h1]; exact ptsTo_append (by simp)
  have hs32_sp :
      ptsTo (sretPtr + 32#64) .full
        (leBytes64 (ProofLib.V4.bvInsertBits 32 32 (mk.counter.zeroExtend 64) ((word32OfBytesLE g20 0).zeroExtend 64))) =
      (ptsTo (sretPtr + 32#64) .full (leBytes32 mk.counter) ∗
       ptsTo (sretPtr + 36#64) .full (leBytes32 (word32OfBytesLE g20 0))) := by
    rw [leBytes64_bvInsertBits_32]
    have ha := ptsTo_append (addr := sretPtr + 32#64) (dq := .full)
      (bs1 := leBytes32 mk.counter) (bs2 := leBytes32 (word32OfBytesLE g20 0)) (by simp)
    simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd] at ha
    exact ha
  -- Assemble sretPtr + 24..32 (seed length) via reassemble_seed_len_bytes
  have hlen_recomb :
      (ptsTo (sretPtr + 24#64) .full (leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40))) ∗
       ptsTo (sretPtr + 26#64) .full [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40) >>> 16)] ∗
       ptsTo (sretPtr + 27#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.ofNat 64 mk.seed.length >>> 24))) ∗
       ptsTo (sretPtr + 31#64) .full [BitVec.truncate 8 ((BitVec.ofNat 64 mk.seed.length >>> 24) >>> 32)]) =
      ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 mk.seed.length) := by
    have a1 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40)))
      (bs2 := [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40) >>> 16)]) (by simp)
    have a2 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40) >>> 16)])
      (bs2 := leBytes32 (BitVec.truncate 32 (BitVec.ofNat 64 mk.seed.length >>> 24))) (by simp)
    have a3 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 mk.seed.length <<< 40) >>> 40) >>> 16)] ++
        leBytes32 (BitVec.truncate 32 (BitVec.ofNat 64 mk.seed.length >>> 24)))
      (bs2 := [BitVec.truncate 8 ((BitVec.ofNat 64 mk.seed.length >>> 24) >>> 32)]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
      List.length_singleton, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3
    rw [← sepConj_assoc, ← a1, ← sepConj_assoc, ← a2, ← a3]
    exact congrArg (ptsTo (sretPtr + 24#64) .full) (reassemble_seed_len_bytes (BitVec.ofNat 64 mk.seed.length))
  have hsret24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  rw [hsPtr_eq]
  have hpack_t52_ent :
      ∀ (v51 : BitVec 64) (v84 : BitVec 32),
      (ptsTo (sretPtr + 36#64) .full (leBytes32 (word32OfBytesLE g20 0)) ∗
       ptsTo (sretPtr + 40#64) .full (leBytes16 (word16OfBytesLE g248 0)) ∗
       ptsTo (sretPtr + 42#64) .full [b250] ∗
       ptsTo (sretPtr + 43#64) .full (leBytes64 (word64OfBytesLE g24 0)) ∗
       ptsTo (sretPtr + 51#64) .full (leBytes64 v51) ∗
       ptsTo (sretPtr + 59#64) .full (leBytes64 (word64OfBytesLE g232 0)) ∗
       ptsTo (sretPtr + 67#64) .full [b240] ∗
       ptsTo (sretPtr + 68#64) .full ((leBytes32 (word32OfBytesLE (g224.take 4) 0)).take 3) ∗
       ptsTo (sretPtr + 71#64) .full (leBytes32 (word32OfBytesLE (g224.drop 3) 0)) ∗
       ptsTo (sretPtr + 75#64) .full (leBytes64 (word64OfBytesLE g8 0)) ∗
       ptsTo (sretPtr + 83#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (word32OfBytesLE g4 0))] ∗
       ptsTo (sretPtr + 84#64) .full (leBytes32 v84)) ⊢
      ∃ₛ tail52 : List (BitVec 8), ⌜tail52.length = 52⌝ ∗ ptsTo (sretPtr + 0x24#64) .full tail52 := by
    intro v51 v84
    obtain ⟨tail52, htail52, hEq⟩ := pack_sret_tail52 sretPtr
      (leBytes32 (word32OfBytesLE g20 0)) (leBytes16 (word16OfBytesLE g248 0)) [b250]
      (leBytes64 (word64OfBytesLE g24 0)) (leBytes64 v51) (leBytes64 (word64OfBytesLE g232 0))
      [b240] ((leBytes32 (word32OfBytesLE (g224.take 4) 0)).take 3)
      (leBytes32 (word32OfBytesLE (g224.drop 3) 0)) (leBytes64 (word64OfBytesLE g8 0))
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (word32OfBytesLE g4 0))] (leBytes32 v84)
      (AtomSep.Pure.leBytes32_length _) (AtomSep.Pure.leBytes16_length _) rfl
      (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
      rfl (by simp) (AtomSep.Pure.leBytes32_length _)
      (AtomSep.Pure.leBytes64_length _) rfl (AtomSep.Pure.leBytes32_length _)
    rw [hEq]
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    exact pure_sepConj_intro_left htail52 Entails.rfl
  refine Entails.trans (by
    sep_rw [Entails.of_eq hs0_sp, Entails.of_eq hs32_sp, Entails.of_eq hlen_recomb]
    sep_rw [hpack_t52_ent 0#64 (BitVec.truncate 32 u2)]
    exact Entails.rfl) ?_
  refine Entails.trans (Q := (∃ₛ tail52 : List (BitVec 8), ⌜tail52.length = 52⌝ ∗ ptsTo (sretPtr + 0x24#64) .full tail52) ∗ _)
    (by sep_perm) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun tail52 => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun htail52 => ?_
  have hpack_ok :
      (ptsTo sretPtr .full (leBytes32 1#32) ∗
       ptsTo (sretPtr + 4#64) .full (leBytes32 (word32OfBytesLE g36 0)) ∗
       ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
       ptsTo (sretPtr + 16#64) .full (leBytes64 sBuf) ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
       (if sCap = 0 then emp
        else ptsTo sBuf .full mk.seed ∗
          ptsToUninit (sBuf + BitVec.ofNat 64 mk.seed.length) (sCap - mk.seed.length) ∗
          m.Block sBuf sCap) ∗
       ptsTo (sretPtr + 32#64) .full (leBytes32 mk.counter) ∗
       ptsTo (sretPtr + 0x24#64) .full tail52) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed mk)) := by
    dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn, RustVecU8Own, ptsToU32, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (word32OfBytesLE g36 0)))
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, AtomSep.Pure.leBytes32_length _, htail52⟩, emp_sepConj]
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ sCap)
    refine Entails.trans ?_ (sepExists_intro _ sBuf)
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hsret24, hsLe, hs63, hsNz, hsBnd⟩ (by sep_perm)
  refine Entails.trans
    (Q := ((|==> k []) ∗ (|==> (ptsToUninit (ab 0 + 48#64) 176 ∗ ptsToUninit (ab 0 + 264#64) 120))) ∗
      ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full (leBytes32 (word32OfBytesLE g4 0)) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 (word64OfBytesLE g8 0)) ∗
      ptsToUninit (ab 0 + 16#64) 4 ∗ ptsTo (ab 0 + 20#64) .full (leBytes32 (word32OfBytesLE g20 0)) ∗
      ptsTo (ab 0 + 24#64) .full (leBytes64 (word64OfBytesLE g24 0)) ∗
      ptsToUninit (ab 0 + 32#64) 4 ∗ ptsTo (ab 0 + 36#64) .full (leBytes32 (word32OfBytesLE g36 0)) ∗
      ptsTo (ab 0 + 40#64) .full (leBytes64 0#64) ∗
      ptsTo (ab 0 + 224#64) .full (g224.take 3) ∗
      ptsTo (ab 0 + 227#64) .full (leBytes32 (word32OfBytesLE (g224.drop 3) 0)) ∗
      ptsToUninit (ab 0 + 231#64) 1 ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 (word64OfBytesLE g232 0)) ∗
      ptsTo (ab 0 + 240#64) .full [b240] ∗ ptsToUninit (ab 0 + 241#64) 7 ∗
      ptsTo (ab 0 + 248#64) .full (leBytes16 (word16OfBytesLE g248 0)) ∗
      ptsTo (ab 0 + 250#64) .full [b250] ∗ ptsToUninit (ab 0 + 251#64) 5 ∗
      ptsTo (ab 0 + 256#64) .full (leBytes64 (BitVec.ofNat 64 sCap)))
    ?_ (Entails.trans (sepConj_mono_left _ (bupd_sepConj _ _))
      (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _)))))
  · sep_rw [hpack_ok]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left _ (sepConj_mono hret hfg_ab))
  · have hfg224 : (ptsTo (ab 0 + 224#64) .full (g224.take 3) ∗
        ptsTo (ab 0 + 227#64) .full (leBytes32 (word32OfBytesLE (g224.drop 3) 0))) ⊢
        |==> ptsToUninit (ab 0 + 224#64) 7 := by
      rw [← hg224_34]; exact hg224 ▸ ptsTo_uninit_of_full (ab 0 + 224#64) g224
    have hfg240 : ptsTo (ab 0 + 240#64) .full [b240] ⊢ |==> ptsToUninit (ab 0 + 240#64) 1 :=
      ptsTo_uninit_of_full (ab 0 + 240#64) [b240]
    have hfg250 : ptsTo (ab 0 + 250#64) .full [b250] ⊢ |==> ptsToUninit (ab 0 + 250#64) 1 :=
      ptsTo_uninit_of_full (ab 0 + 250#64) [b250]
    refine Entails.trans
      (Q := (|==> (ptsToUninit (ab 0 + 224#64) 7 ∗ ptsToUninit (ab 0 + 240#64) 1 ∗ ptsToUninit (ab 0 + 250#64) 1)) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono_left _ (bupd_pair hfg224 (bupd_pair hfg240 hfg250))))
      (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))))
    prog_reclaim

private theorem bupd_forget_ab59 (p : BitVec 64)
    (cBuf mBuf iBuf sretPtr x22 : BitVec 64) (mCap iCap : Nat) (mkCtr : BitVec 32)
    (sCap16 : BitVec 16) (sCap2 b15 : BitVec 8) (w23 : BitVec 32) (sBuf3 : List (BitVec 8))
    (hsBuf3 : sBuf3.length = 3) :
    (ptsTo (p + 48#64) .full (leBytes64 cBuf) ∗ ptsTo (p + 56#64) .full (leBytes64 mBuf) ∗
     ptsTo (p + 64#64) .full (leBytes64 iBuf) ∗ ptsToUninit (p + 72#64) 4 ∗
     ptsTo (p + 76#64) .full (leBytes32 mkCtr) ∗ ptsTo (p + 80#64) .full (leBytes64 (BitVec.ofNat 64 iCap)) ∗
     ptsTo (p + 88#64) .full (leBytes64 sretPtr) ∗ ptsTo (p + 96#64) .full (leBytes64 (BitVec.ofNat 64 mCap)) ∗
     ptsToUninit (p + 104#64) 56 ∗
     ptsTo (p + 160#64) .full (leBytes16 sCap16) ∗ ptsTo (p + 162#64) .full [sCap2] ∗
     ptsTo (p + 163#64) .full (leBytes64 x22) ∗ ptsTo (p + 171#64) .full (leBytes32 w23) ∗
     ptsTo (p + 175#64) .full [b15] ∗ ptsToUninit (p + 176#64) 48 ∗
     ptsTo (p + 264#64) .full sBuf3 ∗ ptsTo (p + 267#64) .full (leBytes32 w23 ++ [b15]) ∗
     ptsToUninit (p + 272#64) 112) ⊢
    |==> (ptsToUninit (p + 48#64) 176 ∗ ptsToUninit (p + 264#64) 120) := by
  have fg : ∀ (q : BitVec 64) (bs : List (BitVec 8)) (n : Nat), bs.length = n →
      ptsTo q .full bs ⊢ |==> ptsToUninit q n := fun q bs n h => h ▸ ptsTo_uninit_of_full q bs
  have h1 := fg (p + 48#64) (leBytes64 cBuf) 8 (AtomSep.Pure.leBytes64_length _)
  have h2 := fg (p + 56#64) (leBytes64 mBuf) 8 (AtomSep.Pure.leBytes64_length _)
  have h3 := fg (p + 64#64) (leBytes64 iBuf) 8 (AtomSep.Pure.leBytes64_length _)
  have h4 := fg (p + 76#64) (leBytes32 mkCtr) 4 (AtomSep.Pure.leBytes32_length _)
  have h5 := fg (p + 80#64) (leBytes64 (BitVec.ofNat 64 iCap)) 8 (AtomSep.Pure.leBytes64_length _)
  have h6 := fg (p + 88#64) (leBytes64 sretPtr) 8 (AtomSep.Pure.leBytes64_length _)
  have h7 := fg (p + 96#64) (leBytes64 (BitVec.ofNat 64 mCap)) 8 (AtomSep.Pure.leBytes64_length _)
  have h8 := fg (p + 160#64) (leBytes16 sCap16) 2 (AtomSep.Pure.leBytes16_length _)
  have h9 := fg (p + 162#64) [sCap2] 1 rfl
  have h10 := fg (p + 163#64) (leBytes64 x22) 8 (AtomSep.Pure.leBytes64_length _)
  have h11 := fg (p + 171#64) (leBytes32 w23) 4 (AtomSep.Pure.leBytes32_length _)
  have h12 := fg (p + 175#64) [b15] 1 rfl
  have h13 := fg (p + 264#64) sBuf3 3 hsBuf3
  have h14 := fg (p + 267#64) (leBytes32 w23 ++ [b15]) 5 (by simp)
  refine Entails.trans (bupd_pair h1 (bupd_pair h2 (bupd_pair h3 (bupd_pair (bupd_intro _)
    (bupd_pair h4 (bupd_pair h5 (bupd_pair h6 (bupd_pair h7 (bupd_pair (bupd_intro _)
    (bupd_pair h8 (bupd_pair h9 (bupd_pair h10 (bupd_pair h11 (bupd_pair h12
    (bupd_pair (bupd_intro _) (bupd_pair h13 (bupd_pair h14 (bupd_intro _)))))))))))))))))) ?_
  refine bupd_mono ?_
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  have h176 : ptsToUninit (p + 48#64) 176 =
      (ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗
       ptsToUninit (p + 72#64) 4 ∗ ptsToUninit (p + 76#64) 4 ∗ ptsToUninit (p + 80#64) 8 ∗
       ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 56 ∗
       ptsToUninit (p + 160#64) 2 ∗ ptsToUninit (p + 162#64) 1 ∗ ptsToUninit (p + 163#64) 8 ∗
       ptsToUninit (p + 171#64) 4 ∗ ptsToUninit (p + 175#64) 1 ∗ ptsToUninit (p + 176#64) 48) := by
    rw [show (176 : Nat) = 8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 + (56 + (2 + (1 + (8 + (4 + (1 + 48))))))))))))) from rfl]
    repeat (rw [sp _ _ _ (by decide +kernel)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h120 : ptsToUninit (p + 264#64) 120 =
      (ptsToUninit (p + 264#64) 3 ∗ ptsToUninit (p + 267#64) 5 ∗ ptsToUninit (p + 272#64) 112) := by
    rw [show (120 : Nat) = 3 + (5 + 112) from rfl]
    repeat (rw [sp _ _ _ (by decide +kernel)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h176, h120]; sep_perm

private theorem dr_lt_found_dealloc_b54 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr sretPtr mBuf iBuf : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey)
    (u0 ctr64 x22 w23 ck64 sLen64 b15 : BitVec 64) (mkCtr : BitVec 32)
    (mCap iCap pa sa : Nat) (ab : AllocaId → BitVec 64) (k : List Val → SepProp) (R : SepProp)
    (hm63 : mCap < 2 ^ 63) (hmNz : mBuf ≠ 0#64)
    (hi63 : iCap < 2 ^ 63) (hiNz : iBuf ≠ 0#64)
    (h59 : ∀ u2 : BitVec 64,
      (ptsTo (ab 0 + 56#64) .full (leBytes64 mBuf) ∗
        ptsTo (ab 0 + 64#64) .full (leBytes64 iBuf) ∗
        ptsTo (ab 0 + 76#64) .full (leBytes32 mkCtr) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes64 (BitVec.ofNat 64 iCap)) ∗
        ptsTo (ab 0 + 88#64) .full (leBytes64 sretPtr) ∗
        ptsTo (ab 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 mCap)) ∗
        m.Heap pa sa ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 59
        [.int .w64 u2, .int .w64 ctr64, .int .w64 sretPtr, .int .w64 (sLen64 >>> 24),
         .int .w64 (sLen64 <<< 40), .int .w64 ck64, .int .w64 (ab 0 + 384#64),
         .int .w64 (w23 ||| (b15 <<< 32)), .int .w64 (x22 >>> 40),
         .int .w64 (mkCtr.zeroExtend 64), .int .w64 1#64]) :
    (ptsTo (ab 0 + 56#64) .full (leBytes64 mBuf) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes64 iBuf) ∗
      ptsTo (ab 0 + 76#64) .full (leBytes32 mkCtr) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes64 (BitVec.ofNat 64 iCap)) ∗
      ptsTo (ab 0 + 88#64) .full (leBytes64 sretPtr) ∗
      ptsTo (ab 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 mCap)) ∗
      OptVecBlock m.Block mCap mBuf ∗ OptVecBlock m.Block iCap iBuf ∗
      m.Heap pa sa ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 54
        [.int .w64 u0, .int .w64 ctr64, .int .w64 x22, .int .w64 w23,
         .int .w64 ck64, .int .w64 (ab 0 + 384#64), .int .w64 sLen64, .int .w64 b15] := by
  dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
  prog_enter
  prog_steps_block
  have h56 : ∀ u1 : BitVec 64,
      (ptsTo (ab 0 + 56#64) .full (leBytes64 mBuf) ∗
        ptsTo (ab 0 + 64#64) .full (leBytes64 iBuf) ∗
        ptsTo (ab 0 + 76#64) .full (leBytes32 mkCtr) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes64 (BitVec.ofNat 64 iCap)) ∗
        ptsTo (ab 0 + 88#64) .full (leBytes64 sretPtr) ∗
        ptsTo (ab 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 mCap)) ∗
        OptVecBlock m.Block iCap iBuf ∗ m.Heap pa sa ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 56
        [.int .w64 u1, .int .w64 ctr64, .int .w64 (sLen64 <<< 40),
         .int .w64 ck64, .int .w64 (ab 0 + 384#64), .int .w64 sLen64,
         .int .w64 (w23 ||| (b15 <<< 32)), .int .w64 (x22 >>> 40)] := by
    intro u1
    dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
    prog_enter
    prog_steps_block
    by_cases hi0 : iCap = 0
    · subst hi0
      rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl,
          show OptVecBlock m.Block 0 iBuf = emp by simp [OptVecBlock]]
      simp only [↓reduceIte]
      exact Entails.trans (by sep_perm) (h59 u1)
    · have hi_ne : (BitVec.ofNat 64 iCap == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h0
        have ht := congrArg BitVec.toNat h0
        rw [ofNat64_toNat (by omega)] at ht; simp at ht; exact hi0 ht
      rw [hi_ne, show OptVecBlock m.Block iCap iBuf = (ptsToUninit iBuf iCap ∗ m.Block iBuf iCap) by
        simp [OptVecBlock, hi0]]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_steps_block
      prog_ext_call! (drErrExt_calls_dealloc m theirEkPtr dqEk theirEk iBuf iCap pa sa) => _
      prog_steps_block
      prog_enter
      prog_steps_block
      exact Entails.trans (by sep_perm) (h59 (mkCtr.zeroExtend 64))
  by_cases hm0 : mCap = 0
  · subst hm0
    rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl,
        show OptVecBlock m.Block 0 mBuf = emp by simp [OptVecBlock]]
    simp only [↓reduceIte]
    exact Entails.trans (by sep_perm) (h56 u0)
  · have hm_ne : (BitVec.ofNat 64 mCap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h0
      have ht := congrArg BitVec.toNat h0
      rw [ofNat64_toNat (by omega)] at ht; simp at ht; exact hm0 ht
    rw [hm_ne, show OptVecBlock m.Block mCap mBuf = (ptsToUninit mBuf mCap ∗ m.Block mBuf mCap) by
      simp [OptVecBlock, hm0]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps_block
    prog_ext_call! (drErrExt_calls_dealloc m theirEkPtr dqEk theirEk mBuf mCap pa sa) => _
    prog_steps_block
    obtain ⟨u1, rfl⟩ := val_eq_int_w64 (by assumption)
    exact Entails.trans (by sep_perm) (h56 u1)

private theorem dr_lt_found_b50 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr sretPtr elemPtr mkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (ckIdx counter : BitVec 32)
    (mk : MessageKeyGenerator) (tailMks : List ProtoMessageKeyData)
    (mkLen pa sa : Nat) (ab : AllocaId → BitVec 64) (k : List Val → SepProp) (R : SepProp)
    (hmkLen_pos : 1 ≤ mkLen) (hmkLen_lt : 104 * mkLen < 2 ^ 63)
    (htail_len : tailMks.length < mkLen)
    (hmkPtr_bnd : mkPtr.toNat + (104 + 104 * tailMks.length) ≤ 2 ^ 64)
    (hseed_ne : mk.seed ≠ [])
    (hab : (ab 0).toNat + 384 ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed mk)) ∗
        ProtoMessageKeySliceOwn m.Block mkPtr .full tailMks ∗
        ptsToUninit (mkPtr + BitVec.ofNat 64 (104 * tailMks.length)) 104 ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 (mkLen - 1)) ∗
        m.Heap pa sa ∗ R ⊢ |==> k []) :
    (ProtoMessageKeyOwn m.Block mkPtr .full (.ofGenerator mk) ∗
      ProtoMessageKeySliceOwn m.Block (mkPtr + 104#64) .full tailMks ∗
      ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 mkLen) ∗
      ptsToUninit sretPtr 0x58 ∗ ptsToUninit (ab 0) 384 ∗ m.Heap pa sa ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 50
        [.int .w64 (mkPtr + 56#64), .int .w64 (BitVec.ofNat 64 (104 * tailMks.length)),
         .int .w64 (counter.zeroExtend 64), .int .w64 sretPtr,
         .int .w64 (ckIdx.zeroExtend 64), .int .w64 (ab 0 + 384#64),
         .int .w64 (BitVec.ofNat 64 mkLen), .int .w64 elemPtr] := by
  dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
  rw [alloca_split_b50 (ab 0)]
  unfold ProtoMessageKeyOwn ProtoMessageKeyData.ofGenerator
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun padMk => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpadMk⟩ => ?_
  refine Entails.trans (Q := RustVecU8Own m.Block mkPtr .full [] ∗ _) (by sep_perm) ?_
  conv_lhs => arg 1; unfold RustVecU8Own
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cBuf => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hc63, hcNz, _⟩ => ?_
  refine Entails.trans (Q := RustVecU8Own m.Block (mkPtr + 24#64) .full [] ∗ _) (by sep_perm) ?_
  conv_lhs => arg 1; unfold RustVecU8Own
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun mCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun mBuf => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hm63, hmNz, _⟩ => ?_
  refine Entails.trans (Q := RustVecU8Own m.Block (mkPtr + 48#64) .full [] ∗ _) (by sep_perm) ?_
  conv_lhs => arg 1; unfold RustVecU8Own
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun iCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun iBuf => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hi63, hiNz, _⟩ => ?_
  refine Entails.trans (Q := RustVecU8Own m.Block (mkPtr + 72#64) .full mk.seed ∗ _) (by sep_perm) ?_
  conv_lhs => arg 1; unfold RustVecU8Own
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sBuf => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hsLe, hs63, hsNz, hsBnd⟩ => ?_
  simp only [↓reduceIte, List.length_nil, Nat.sub_zero,
    BitVec.add_assoc, BitVec.reduceAdd, vec_empty_payload_eq m.Block]
  have hpair_s := ptsToU64_pair_eq (mkPtr + 72#64) (BitVec.ofNat 64 sCap) sBuf
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_s
  rw [← leBytes128_pair64 (BitVec.ofNat 64 sCap) sBuf] at hpair_s
  refine Entails.trans (Q := (ptsToU64 (mkPtr + 72#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (mkPtr + 80#64) .full sBuf) ∗ _) (by sep_perm) ?_
  rw [hpair_s]
  prog_enter
  prog_steps_block
  obtain ⟨hdr104, hhdr104, hpack_hdr⟩ := pack_mk_hdr104 mkPtr
    (BitVec.ofNat 64 cCap) cBuf (BitVec.ofNat 64 0)
    (BitVec.ofNat 64 mCap) mBuf (BitVec.ofNat 64 0)
    (BitVec.ofNat 64 iCap) iBuf (BitVec.ofNat 64 0)
    (BitVec.ofNat 64 mk.seed.length)
    (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf) 0))
    mk.counter padMk (by simp) hpadMk
  have hreloc := reloc_protoMessageKeySlice m.Block .full tailMks (mkPtr + 104#64) mkPtr (by omega)
  refine Entails.trans (Q := ProtoMessageKeySliceOwn m.Block (mkPtr + 104#64) .full tailMks ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hreloc) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun tailRaw => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun htailRaw_len => ?_
  have hmerge_mm :
      (ptsTo mkPtr .full hdr104 ∗ ptsTo (mkPtr + 104#64) .full tailRaw) =
      ptsTo mkPtr .full (hdr104 ++ tailRaw) := by
    have ha := ptsTo_append (addr := mkPtr) (dq := .full) (bs1 := hdr104) (bs2 := tailRaw)
      (by omega)
    rw [hhdr104] at ha; exact ha.symm
  refine Entails.trans (Q := ptsTo mkPtr .full (hdr104 ++ tailRaw) ∗ _)
    (by rw [← hmerge_mm, ← hpack_hdr]; sep_perm) ?_
  have htail_toNat : (BitVec.ofNat 64 (104 * tailMks.length)).toNat = 104 * tailMks.length :=
    ofNat64_toNat (by omega)
  prog_ext_call! (drErrExt_calls_memmove m theirEkPtr dqEk theirEk mkPtr (hdr104 ++ tailRaw) 0 104) => mmRet
  · simp [htail_toNat, hhdr104, htailRaw_len]; omega
  obtain ⟨rem104, hrem104_len, hws_eq⟩ := writeSlice_erase_104 (tailRaw := tailRaw) hhdr104
  rw [htail_toNat, ← htailRaw_len, hws_eq]
  have hsplit_mm :
      ptsTo mkPtr .full (tailRaw ++ rem104) =
      (ptsTo mkPtr .full tailRaw ∗ ptsTo (mkPtr + BitVec.ofNat 64 (104 * tailMks.length)) .full rem104) := by
    have ha := ptsTo_append (addr := mkPtr) (dq := .full) (bs1 := tailRaw) (bs2 := rem104) (by omega)
    rw [htailRaw_len] at ha; exact ha
  refine Entails.trans (by
    rw [hsplit_mm]
    sep_rw [sepImp_mp_symm (ptsTo mkPtr .full tailRaw) (ProtoMessageKeySliceOwn m.Block mkPtr .full tailMks)]
    exact Entails.rfl) ?_
  prog_steps_block
  have hcCap_add1 : (BitVec.ofNat 64 cCap + 1#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0
    have ht := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_add, ofNat64_toNat (show cCap < 2 ^ 64 by omega),
      BitVec.toNat_ofNat] at ht; omega
  rw [hcCap_add1]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter
  prog_steps_block
  have hsLen_ne0 : (BitVec.ofNat 64 mk.seed.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0
    have ht := congrArg BitVec.toNat h0
    rw [ofNat64_toNat (by omega)] at ht; simp at ht
    exact hseed_ne ht
  rw [hsLen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hq_sp, hq_11, hq_ptr⟩ := split_q16_3shift (BitVec.ofNat 64 sCap) sBuf
  have hab160_sp :
      ptsTo (ab 0 + 160#64) .full
        (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf) 0)) =
      (ptsTo (ab 0 + 160#64) .full (leBytes16 ((BitVec.ofNat 64 sCap).truncate 16)) ∗
       ptsTo (ab 0 + 162#64) .full [(BitVec.ofNat 64 sCap).extractLsb' 16 8] ∗
       ptsTo (ab 0 + 163#64) .full (leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40))) ∗
       ptsTo (ab 0 + 171#64) .full (leBytes32 ((sBuf >>> 24).truncate 32)) ∗
       ptsTo (ab 0 + 175#64) .full [sBuf.extractLsb' 56 8]) := by
    rw [leBytes128_pair64, hq_sp]
    have a1 := ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16) ++ [(BitVec.ofNat 64 sCap).extractLsb' 16 8] ++
        leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40)) ++
        leBytes32 ((sBuf >>> 24).truncate 32))
      (bs2 := [sBuf.extractLsb' 56 8]) (by simp)
    have a2 := ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16) ++ [(BitVec.ofNat 64 sCap).extractLsb' 16 8] ++
        leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40)))
      (bs2 := leBytes32 ((sBuf >>> 24).truncate 32)) (by simp)
    have a3 := ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16) ++ [(BitVec.ofNat 64 sCap).extractLsb' 16 8])
      (bs2 := leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40))) (by simp)
    have a4 := ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16))
      (bs2 := [(BitVec.ofNat 64 sCap).extractLsb' 16 8]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes64_length,
      AtomSep.Pure.leBytes32_length, List.length_singleton, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3 a4
    rw [a1, a2, a3, a4]; sep_perm
  have hab256_sp :
      ptsTo (ab 0 + 256#64) .full
        (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf) 0)) =
      (ptsTo (ab 0 + 256#64) .full (leBytes16 ((BitVec.ofNat 64 sCap).truncate 16)) ∗
       ptsTo (ab 0 + 258#64) .full [(BitVec.ofNat 64 sCap).extractLsb' 16 8] ∗
       ptsTo (ab 0 + 259#64) .full (leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40))) ∗
       ptsTo (ab 0 + 267#64) .full (leBytes32 ((sBuf >>> 24).truncate 32) ++ [sBuf.extractLsb' 56 8])) := by
    rw [leBytes128_pair64, hq_sp]
    have a1 := ptsTo_append (addr := ab 0 + 256#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16) ++ [(BitVec.ofNat 64 sCap).extractLsb' 16 8] ++
        leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40)))
      (bs2 := leBytes32 ((sBuf >>> 24).truncate 32) ++ [sBuf.extractLsb' 56 8]) (by simp)
    have a2 := ptsTo_append (addr := ab 0 + 256#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16) ++ [(BitVec.ofNat 64 sCap).extractLsb' 16 8])
      (bs2 := leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40))) (by simp)
    have a3 := ptsTo_append (addr := ab 0 + 256#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16))
      (bs2 := [(BitVec.ofNat 64 sCap).extractLsb' 16 8]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes64_length,
      List.length_singleton, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, List.append_assoc] at a1 a2 a3 ⊢
    rw [a1, a2, a3]; sep_perm
  simp only [Val.encodeLE]
  rw [hab160_sp, hab256_sp]
  prog_enter
  prog_steps_block
  simp only [Val.encodeLE]
  -- Recombine ab 0 + 256 (2B), 258 (1B), 259 (8B) into ab 0 + 256 (8B: sCap) + 264 (3B)
  have hab256_recomb :
      (ptsTo (ab 0 + 256#64) .full (leBytes16 ((BitVec.ofNat 64 sCap).truncate 16)) ∗
       ptsTo (ab 0 + 258#64) .full [(BitVec.ofNat 64 sCap).extractLsb' 16 8] ∗
       ptsTo (ab 0 + 259#64) .full (leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40)))) =
      (ptsTo (ab 0 + 256#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
       ptsTo (ab 0 + 264#64) .full ((leBytes64 sBuf).take 3)) := by
    have a1 := ptsTo_append (addr := ab 0 + 256#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16))
      (bs2 := [(BitVec.ofNat 64 sCap).extractLsb' 16 8]) (by simp)
    have a2 := ptsTo_append (addr := ab 0 + 256#64) (dq := .full)
      (bs1 := leBytes16 ((BitVec.ofNat 64 sCap).truncate 16) ++ [(BitVec.ofNat 64 sCap).extractLsb' 16 8])
      (bs2 := leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40))) (by simp)
    have a3 := ptsTo_append (addr := ab 0 + 256#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 sCap)) (bs2 := (leBytes64 sBuf).take 3) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes64_length,
      List.length_singleton, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3
    rw [← sepConj_assoc, ← a1, ← a2, hq_11, a3]
  refine Entails.trans (by sep_rw [Entails.of_eq hab256_recomb]; exact Entails.rfl) ?_
  refine Entails.trans (Q := ⌜mmRet = mkPtr⌝ ∗ _) (by sep_perm) ?_
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  let R_b54 :=
    ptsTo (ab 0 + 256#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
    ptsTo (ab 0 + 264#64) .full ((leBytes64 sBuf).take 3) ∗
    ptsTo (ab 0 + 267#64) .full (leBytes32 ((sBuf >>> 24).truncate 32) ++ [sBuf.extractLsb' 56 8]) ∗
    ptsTo (ab 0 + 160#64) .full (leBytes16 ((BitVec.ofNat 64 sCap).truncate 16)) ∗
    ptsTo (ab 0 + 162#64) .full [(BitVec.ofNat 64 sCap).extractLsb' 16 8] ∗
    ptsTo (ab 0 + 163#64) .full (leBytes64 ((BitVec.ofNat 64 sCap >>> 24) ||| (sBuf <<< 40))) ∗
    ptsTo (ab 0 + 171#64) .full (leBytes32 ((sBuf >>> 24).truncate 32)) ∗
    ptsTo (ab 0 + 175#64) .full [sBuf.extractLsb' 56 8] ∗
    ptsTo (elemPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 mkLen - 1#64)) ∗
    ProtoMessageKeySliceOwn m.Block mkPtr .full tailMks ∗
    ptsTo (mkPtr + BitVec.ofNat 64 (104 * tailMks.length)) .full rem104 ∗
    ptsTo (ab 0 + 40#64) .full (leBytes64 0#64) ∗
    ptsTo (ab 0 + 48#64) .full (leBytes64 cBuf) ∗
    (if sCap = 0 then emp
     else ptsTo sBuf .full mk.seed ∗
       ptsToUninit (sBuf + BitVec.ofNat 64 mk.seed.length) (sCap - mk.seed.length) ∗
       m.Block sBuf sCap) ∗
    ptsToUninit sretPtr 88 ∗
    ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 72#64) 4 ∗
    ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 176#64) 48 ∗
    ptsToUninit (ab 0 + 224#64) 32 ∗ ptsToUninit (ab 0 + 272#64) 112 ∗ R
  have h59 : ∀ u2 : BitVec 64,
      (ptsTo (ab 0 + 56#64) .full (leBytes64 mBuf) ∗
        ptsTo (ab 0 + 64#64) .full (leBytes64 iBuf) ∗
        ptsTo (ab 0 + 76#64) .full (leBytes32 mk.counter) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes64 (BitVec.ofNat 64 iCap)) ∗
        ptsTo (ab 0 + 88#64) .full (leBytes64 sretPtr) ∗
        ptsTo (ab 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 mCap)) ∗
        m.Heap pa sa ∗ R_b54) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 59
        [.int .w64 u2, .int .w64 (counter.zeroExtend 64), .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 mk.seed.length >>> 24),
         .int .w64 (BitVec.ofNat 64 mk.seed.length <<< 40),
         .int .w64 (ckIdx.zeroExtend 64), .int .w64 (ab 0 + 384#64),
         .int .w64 ((((sBuf >>> 24).truncate 32).zeroExtend 64) ||| (((sBuf.extractLsb' 56 8).zeroExtend 64) <<< 32)),
         .int .w64 ((BitVec.ofNat 64 sCap >>> 24 ||| sBuf <<< 40) >>> 40),
         .int .w64 (mk.counter.zeroExtend 64), .int .w64 1#64] := by
    intro u2
    have hfg_ab := bupd_forget_ab59 (ab 0) cBuf mBuf iBuf sretPtr
      (BitVec.ofNat 64 sCap >>> 24 ||| sBuf <<< 40) mCap iCap mk.counter
      ((BitVec.ofNat 64 sCap).truncate 16) ((BitVec.ofNat 64 sCap).extractLsb' 16 8)
      (sBuf.extractLsb' 56 8) ((sBuf >>> 24).truncate 32) ((leBytes64 sBuf).take 3) (by simp)
    have hfg_rem : ptsTo (mkPtr + BitVec.ofNat 64 (104 * tailMks.length)) .full rem104 ⊢
        |==> ptsToUninit (mkPtr + BitVec.ofNat 64 (104 * tailMks.length)) 104 :=
      hrem104_len ▸ ptsTo_uninit_of_full _ rem104
    have hsub1 : BitVec.ofNat 64 mkLen - 1#64 = BitVec.ofNat 64 (mkLen - 1) :=
      ofNat64_sub_one hmkLen_pos (by omega)
    dsimp only [R_b54]
    rw [hsub1]
    refine Entails.trans (by sep_perm)
      (dr_lt_found_sret_b59 m theirEkPtr sretPtr sBuf dqEk theirEk u2
        (counter.zeroExtend 64) (ckIdx.zeroExtend 64)
        (BitVec.ofNat 64 sCap >>> 24 ||| sBuf <<< 40)
        (((sBuf >>> 24).truncate 32).zeroExtend 64) ((sBuf.extractLsb' 56 8).zeroExtend 64)
        mk sCap ab k _
        (ProtoMessageKeySliceOwn m.Block mkPtr .full tailMks ∗
         ptsTo (mkPtr + BitVec.ofNat 64 (104 * tailMks.length)) .full rem104 ∗
         ptsTo (elemPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 (mkLen - 1))) ∗ m.Heap pa sa ∗ R)
        hq_ptr hsLe hs63 hsNz hsBnd hab hsret_al hsret_bnd hfg_ab
        (Entails.trans (Q := (|==> ptsToUninit (mkPtr + BitVec.ofNat 64 (104 * tailMks.length)) 104) ∗ _)
          (Entails.trans (by sep_perm) (sepConj_mono_left _ hfg_rem))
          (Entails.trans (bupd_frame_r _ _)
            (Entails.trans (bupd_mono (Entails.trans (by dsimp only [ptsToU64]; sep_perm) hret))
              (Entails.of_eq (bupd_trans _))))))
  by_cases hc0 : cCap = 0
  · subst hc0
    rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl,
        show OptVecBlock m.Block 0 cBuf = emp by simp [OptVecBlock]]
    simp only [↓reduceIte]
    exact Entails.trans (by dsimp only [R_b54]; sep_perm)
      (dr_lt_found_dealloc_b54 m theirEkPtr sretPtr mBuf iBuf dqEk theirEk
        (((BitVec.ofNat 64 sCap).truncate 16).zeroExtend 64)
        (counter.zeroExtend 64)
        (BitVec.ofNat 64 sCap >>> 24 ||| sBuf <<< 40)
        (((sBuf >>> 24).truncate 32).zeroExtend 64)
        (ckIdx.zeroExtend 64) (BitVec.ofNat 64 mk.seed.length)
        ((sBuf.extractLsb' 56 8).zeroExtend 64)
        mk.counter mCap iCap pa sa ab k R_b54 hm63 hmNz hi63 hiNz h59)
  · have hc_ne : (BitVec.ofNat 64 cCap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h0
      have ht := congrArg BitVec.toNat h0
      rw [ofNat64_toNat (by omega)] at ht; simp at ht; exact hc0 ht
    rw [hc_ne, show OptVecBlock m.Block cCap cBuf = (ptsToUninit cBuf cCap ∗ m.Block cBuf cCap) by
      simp [OptVecBlock, hc0]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps_block
    prog_ext_call! (drErrExt_calls_dealloc m theirEkPtr dqEk theirEk cBuf cCap pa sa) => _
    prog_steps_block
    obtain ⟨u0, rfl⟩ := val_eq_int_w64 (by assumption)
    exact Entails.trans (by dsimp only [R_b54]; sep_perm)
      (dr_lt_found_dealloc_b54 m theirEkPtr sretPtr mBuf iBuf dqEk theirEk
        u0 (counter.zeroExtend 64)
        (BitVec.ofNat 64 sCap >>> 24 ||| sBuf <<< 40)
        (((sBuf >>> 24).truncate 32).zeroExtend 64)
        (ckIdx.zeroExtend 64) (BitVec.ofNat 64 mk.seed.length)
        ((sBuf.extractLsb' 56 8).zeroExtend 64)
        mk.counter mCap iCap pa sa ab k R_b54 hm63 hmNz hi63 hiNz h59)

private theorem bv64_add_104_succ (mkBuf : BitVec 64) (pos : Nat) :
    mkBuf + BitVec.ofNat 64 (104 * (pos + 1)) = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 104#64 := by
  bv_omega

private theorem bv64_pos_rem_104 (mkBuf : BitVec 64) (pos rem len : Nat) (h : pos + (rem + 1) = len) :
    (mkBuf + BitVec.ofNat 64 (104 * pos)) + BitVec.ofNat 64 (104 * rem) =
      mkBuf + BitVec.ofNat 64 (104 * (len - 1)) := by
  have h1 : 104 * pos + 104 * rem = 104 * (len - 1) := by omega
  bv_omega

private theorem bv64_sub1_add104 (mkBuf : BitVec 64) (len : Nat) (h : 1 ≤ len) :
    (mkBuf + BitVec.ofNat 64 (104 * (len - 1))) + BitVec.ofNat 64 104 =
      mkBuf + BitVec.ofNat 64 (104 * len) := by
  have h1 : 104 * (len - 1) + 104 = 104 * len := by omega
  bv_omega

private theorem dr_lt_b1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rsPtr theirEkPtr sretPtr : BitVec 64) (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (k : List Val → SepProp) (R_ab R : SepProp)
    (hab : (ab 0).toNat + 384 ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hlt : counter < ck.index) (hchains : ChainsOk rs)
    (hfg_ab : R_ab ⊢ |==> ptsToUninit (ab 0) 384)
    (hret :
      let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
        RatchetStateOwn m.Block rsPtr .full rs' ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        m.Heap pa sa ∗ R ⊢ |==> k []) :
    (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 0x58 ∗ RatchetStateOwn m.Block rsPtr .full rs ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗ m.Heap pa sa ∗ R_ab ∗ R) ⊢
      (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 1
        [.int .w64 (counter.zeroExtend 64), .int .w64 sretPtr, .int .w64 rsPtr,
         .int .w64 theirEkPtr, .int .w64 (ck.index.zeroExtend 64), .int .w64 (ab 0 + 384#64)] := by
  dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
  refine Entails.trans (Q := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
  unfold RatchetStateOwn; rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun padRs => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hrs176, hpadRs⟩ => ?_
  refine Entails.trans (Q := VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗ _)
    (by sep_perm) ?_
  unfold VecProtoChainOwn
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun rcCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun rcBuf => ?_
  rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩ => ?_
  have hml_rc : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length = rs.receiverChains.length :=
    List.length_map _
  rw [hml_rc] at hrcLe ⊢
  refine Entails.trans
    (by sep_rw [Entails.of_eq (vecProtoChain_payload_split m.Block rcBuf rcCap rs.receiverChains hrcLe)]; exact Entails.rfl) ?_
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
  have hf_pre2 : rs.receiverChains.length = 0 ∨ rcBuf.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 := by
    by_cases h0 : rcCap = 0
    · left; omega
    · right; omega
  prog_enter
  prog_steps_block
  refine Entails.trans (Q := (|==> ptsToUninit (ab 0) 384) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hfg_ab))
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_)
        (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch drErrProg
          (drErrExt m theirEkPtr dqEk theirEk) {} ab (fun o _ => onExit o) 0 1 [9, 6, 4] [] _ _).elim_bupd))
  prog_ext_call! (drErrExt_calls_find m theirEkPtr dqEk theirEk rcBuf rs.receiverChains) => (rTag, rIdx)
  · exact ⟨rfl, rfl, rfl, by omega, hf_pre2⟩
  rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hret_find => ?_
  prog_steps_block
  have hfind_eq : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
      rs.findReceiverChainIndex theirEk := rfl
  rw [hfind_eq] at hret_find
  cases hci_opt : rs.findReceiverChainIndex theirEk with
  | none =>
    rw [hci_opt] at hret_find
    have hcmk := consumeMessageKey_lt_chain_none F rs theirEk ck counter msgType hlt hci_opt
    rw [hret_find, show (0#64 != 1#64) = true from rfl]; simp only [↓reduceIte]
    prog_enter
    prog_steps_block
    refine Entails.trans (by dsimp only [R_rs_tail] at hpack_rs; sep_rw [hpack_rs]; sep_perm)
      (dr_dup_msg_b8 m theirEkPtr dqEk theirEk ab k sretPtr ck.index counter _
        hab hsret_al hsret_bnd (by
          rw [hcmk] at hret; dsimp only [Except.map] at hret
          exact Entails.trans (by sep_perm) hret))
  | some ci =>
    rw [hci_opt] at hret_find; obtain ⟨hrTag, hrIdx⟩ := hret_find
    have hci_lt : ci < rs.receiverChains.length := findIdx_lt_length hci_opt
    obtain ⟨ch, hch_get⟩ : ∃ ch, rs.receiverChains[ci]? = some ch := Option.isSome_iff_exists.mp (by simp [hci_lt])
    rw [hrTag, show (1#64 != 1#64) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps_block
    have hnot_ule_ci : (BitVec.ofNat 64 rs.receiverChains.length).ule rIdx = false := by
      rw [hrIdx]
      cases h : (BitVec.ofNat 64 rs.receiverChains.length).ule (BitVec.ofNat 64 ci) with
      | false => rfl
      | true =>
        exfalso
        have hle := BitVec.ule_iff_le.mp h
        have h1 : (BitVec.ofNat 64 rs.receiverChains.length).toNat = rs.receiverChains.length :=
          ofNat64_toNat (by omega)
        have h2 : (BitVec.ofNat 64 ci).toNat = ci := ofNat64_toNat (by omega)
        rw [BitVec.le_def, h1, h2] at hle; omega
    rw [hnot_ule_ci]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hrc_split := protoChainSliceOwn_split m.Block .full (rs.receiverChains.map .ofReceiverChain) rcBuf ci
      (.ofReceiverChain ch) (by simp [hch_get])
    refine Entails.trans (by sep_rw [Entails.of_eq hrc_split]; exact Entails.rfl) ?_
    generalize helem_eq : rcBuf + BitVec.ofNat 64 (104 * ci) = elemPtr
    refine Entails.trans (Q := ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain ch) ∗ _) (by sep_perm) ?_
    unfold ProtoChainOwn ProtoChainData.ofReceiverChain; rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun helem104 => ?_
    refine Entails.trans (Q := VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full (ch.messageKeys.map .ofGenerator) ∗ _)
      (by sep_perm) ?_
    unfold VecProtoMessageKeyOwn
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun mkCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun mkBuf => ?_
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨helem24, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩ => ?_
    have hml_mk : (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).length = ch.messageKeys.length :=
      List.length_map _
    rw [hml_mk] at hmkLe ⊢
    have hmadd_eq : rcBuf + rIdx * 104#64 = elemPtr := by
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
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [← hmadd_eq]
    prog_enter
    prog_steps_block
    rw [hmadd_eq]
    cases hmkz : (BitVec.ofNat 64 ch.messageKeys.length == 0#64) with
    | true =>
      simp only [↓reduceIte]
      have hnil : ch.messageKeys = [] :=
        List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hmkz))
      have hcmk := consumeMessageKey_lt_key_none F rs theirEk ck counter msgType ci ch hlt hci_opt hch_get (by simp [hnil])
      prog_enter
      prog_steps_block
      refine Entails.trans (by
          dsimp only [R_ch_tail, R_ch_outer, R_rs_tail] at hrepack_all
          sep_rw [hrepack_all]; sep_perm)
        (dr_dup_msg_b8 m theirEkPtr dqEk theirEk ab k sretPtr ck.index counter
          (RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗ m.Heap pa sa ∗ R)
          hab hsret_al hsret_bnd (by
            rw [hcmk] at hret; dsimp only [Except.map] at hret
            exact Entails.trans (by sep_perm) hret))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmk_pos : 1 ≤ ch.messageKeys.length := by
        by_contra h0
        have hz : ch.messageKeys.length = 0 := by omega
        rw [hz] at hmkz; exact Bool.noConfusion hmkz
      have hmkCap_ne0 : ¬ mkCap = 0 := by omega
      simp only [hmkCap_ne0, ↓reduceIte]
      prog_enter
      prog_steps_block
      have hmul_mk : BitVec.ofNat 64 ch.messageKeys.length * 104#64 =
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
          curPtr = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 56#64 →
          remB = BitVec.ofNat 64 (104 * rem) →
          (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 0x58 ∗
            ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) ∗
            ptsToUninit (ab 0) 384 ∗ R_loop) ⊢
          (drBlkCtx m theirEkPtr dqEk theirEk ab (drPost (ab := ab) k)).wpBlk 5
            [.int .w64 curPtr, .int .w64 1#64, .int .w64 rIdx, .int .w64 remB,
             .int .w64 (counter.zeroExtend 64), .int .w64 sretPtr, .int .w64 rsPtr, .int .w64 idxV,
             .int .w64 (ck.index.zeroExtend 64), .int .w64 (ab 0 + 384#64),
             .int .w64 (BitVec.ofNat 64 ch.messageKeys.length), .int .w64 elemPtr] := by
        intro rem
        induction rem with
        | zero | succ rem' ih =>
          intro pos curPtr remB idxV hpr hprev hcur hrem
          dsimp only [MidBlockCtx.wpBlk, drBlkCtx]
          have hpos_lt : pos < ch.messageKeys.length := by omega
          obtain ⟨mk, hk_get⟩ : ∃ mk, ch.messageKeys[pos]? = some mk := Option.isSome_iff_exists.mp (by simp [hpos_lt])
          have hsplit := protoMessageKeySliceOwn_split m.Block .full (ch.messageKeys.map .ofGenerator)
            mkBuf pos (.ofGenerator mk) (by simp [hk_get])
          refine Entails.trans (Q := ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator mk) ∗ _)
            (by sep_rw [Entails.of_eq hsplit]; sep_perm) ?_
          unfold ProtoMessageKeyOwn ProtoMessageKeyData.ofGenerator
          rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun padMk => ?_
          rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hcur104, hpadMk⟩ => ?_
          have haddr : curPtr + 40#64 = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64 := by
            rw [hcur, BitVec.add_assoc]; rfl
          rw [← haddr]
          prog_enter
          prog_steps_block
          rw [haddr]
          have hrepack_mk :
              (RustVecU8Own m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full [] ∗
                RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 24#64) .full [] ∗
                RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 48#64) .full [] ∗
                RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 72#64) .full mk.seed ∗
                ptsToU32 ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64) .full mk.counter ∗
                ptsTo ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 100#64) .full padMk) ⊢
              ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator mk) := by
            dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
            refine Entails.trans ?_ (sepExists_intro _ padMk)
            exact pure_sepConj_intro_left ⟨hcur104, hpadMk⟩ (by sep_perm)
          cases heq : (mk.counter == counter) with
          | true =>
            simp only [↓reduceIte]
            have hfind_pos : ch.messageKeys.findIdx? (fun x => x.counter == counter) = some pos := by
              cases hopt : ch.messageKeys.findIdx? (fun x => x.counter == counter) with
              | none =>
                rw [← findIdxFrom_zero] at hopt
                exact absurd ((findIdxFrom_none_forall _ ch.messageKeys 0 hopt pos hpos_lt mk hk_get).symm.trans heq)
                  (by decide +kernel)
              | some p =>
                obtain ⟨⟨kp, hkp, heqp⟩, hprevp⟩ := findIdx?_some_spec (fun x => x.counter == counter) ch.messageKeys p hopt
                by_cases h1 : p < pos
                · exact absurd ((hprev p h1 kp hkp).symm.trans heqp) (by decide +kernel)
                · by_cases h2 : pos < p
                  · exact absurd ((hprevp pos h2 mk hk_get).symm.trans heq) (by decide +kernel)
                  · exact congrArg some (by omega)
            have hcmk := consumeMessageKey_lt_key_some F rs theirEk ck counter msgType ci pos ch mk
              hlt hci_opt hch_get hfind_pos hk_get
            have hseed_ne : mk.seed ≠ [] :=
              (hchains ch (mem_of_getElem?_some rs.receiverChains ci ch hch_get)).2 mk
                (mem_of_getElem?_some ch.messageKeys pos mk hk_get)
            set tailMks := (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).drop (pos + 1)
            have htail_len : tailMks.length = ch.messageKeys.length - 1 - pos := by
              simp [tailMks]; omega
            have hmkPtr_toNat : (mkBuf + BitVec.ofNat 64 (104 * pos)).toNat = mkBuf.toNat + 104 * pos := by
              have h1 : (BitVec.ofNat 64 (104 * pos)).toNat = 104 * pos := ofNat64_toNat (by omega)
              rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
            have hmkPtr_bnd : (mkBuf + BitVec.ofNat 64 (104 * pos)).toNat + (104 + 104 * tailMks.length) ≤ 2 ^ 64 := by
              rw [hmkPtr_toNat, htail_len]; omega
            have hrem_eq : remB = BitVec.ofNat 64 (104 * tailMks.length) := by
              rw [hrem, htail_len]; congr 1; congr 1; omega
            rw [hcur, hrem_eq]
            refine Entails.trans (Q := ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator mk) ∗
                ProtoMessageKeySliceOwn m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 104#64) .full tailMks ∗
                ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
                ptsToUninit sretPtr 0x58 ∗ ptsToUninit (ab 0) 384 ∗ m.Heap pa sa ∗ _)
              (by
                dsimp only [R_loop, R_ch_tail]
                rw [← bv64_add_104_succ mkBuf pos]
                sep_rw [hrepack_mk]; sep_perm)
              (dr_lt_found_b50 m theirEkPtr sretPtr elemPtr (mkBuf + BitVec.ofNat 64 (104 * pos))
                dqEk theirEk ck.index counter mk tailMks ch.messageKeys.length pa sa ab k _
                hmk_pos (by omega) (by omega) hmkPtr_bnd hseed_ne hab hsret_al hsret_bnd ?_)
            -- Repack RatchetStateOwn for `ch.messageKeys.eraseIdx pos`
            set ch' : ReceiverChain := { ch with messageKeys := ch.messageKeys.eraseIdx pos }
            set rs' : RatchetState := { rs with receiverChains := rs.receiverChains.set ci ch' }
            have herase_eq : (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).take pos ++ tailMks =
                ch'.messageKeys.map ProtoMessageKeyData.ofGenerator := by
              dsimp only [tailMks, ch']
              rw [← List.map_take, ← List.map_drop, ← List.map_append, take_append_drop_succ_eq_eraseIdx]
            have herase_len : ch'.messageKeys.length = ch.messageKeys.length - 1 := by
              dsimp only [ch']; rw [List.length_eraseIdx_of_lt hpos_lt]
            have hslice_merge :
                (ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.map .ofGenerator).take pos) ∗
                 ProtoMessageKeySliceOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full tailMks) =
                ProtoMessageKeySliceOwn m.Block mkBuf .full (ch'.messageKeys.map .ofGenerator) := by
              have ha := protoMessageKeySliceOwn_append m.Block .full
                ((ch.messageKeys.map .ofGenerator).take pos) tailMks mkBuf
              have htl : ((ch.messageKeys.map ProtoMessageKeyData.ofGenerator).take pos).length = pos := by
                simp; omega
              rw [htl, herase_eq] at ha; exact ha.symm
            have huninit_merge :
                (ptsToUninit ((mkBuf + BitVec.ofNat 64 (104 * pos)) + BitVec.ofNat 64 (104 * tailMks.length)) 104 ∗
                 ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (mkCap - ch.messageKeys.length))) =
                ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch'.messageKeys.length))
                  (104 * (mkCap - ch'.messageKeys.length)) := by
              rw [htail_len, bv64_pos_rem_104 mkBuf pos (ch.messageKeys.length - 1 - pos) ch.messageKeys.length (by omega),
                  herase_len]
              have hsum : 104 * (mkCap - (ch.messageKeys.length - 1)) = 104 + 104 * (mkCap - ch.messageKeys.length) := by omega
              rw [hsum, ptsToUninit_add (by omega), bv64_sub1_add104 mkBuf ch.messageKeys.length hmk_pos]
            have hch'_own :
                (RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
                 RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
                 ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
                 ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
                 ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 (ch.messageKeys.length - 1)) ∗
                 ProtoMessageKeySliceOwn m.Block mkBuf .full (ch'.messageKeys.map .ofGenerator) ∗
                 ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch'.messageKeys.length))
                   (104 * (mkCap - ch'.messageKeys.length)) ∗
                 m.Block mkBuf (104 * mkCap) ∗
                 OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey)) ⊢
                ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain ch') := by
              dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain, VecProtoMessageKeyOwn, ch']
              refine pure_sepConj_intro_left helem104 ?_; sep_cancel
              refine Entails.trans ?_ (sepExists_intro _ mkCap)
              refine Entails.trans ?_ (sepExists_intro _ mkBuf)
              simp only [List.length_map, List.length_eraseIdx_of_lt hpos_lt, hmkCap_ne0, ↓reduceIte]
              exact pure_sepConj_intro_left ⟨helem24, by omega, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩ (by sep_perm)
            have hrs'_own :
                (ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain ch') ∗ R_ch_outer) ⊢
                RatchetStateOwn m.Block rsPtr .full rs' := by
              have hlen_set : rs'.receiverChains.length = rs.receiverChains.length := by
                dsimp only [rs']; simp
              have hmap_set : rs'.receiverChains.map ProtoChainData.ofReceiverChain =
                  (rs.receiverChains.map ProtoChainData.ofReceiverChain).set ci (.ofReceiverChain ch') := by
                dsimp only [rs']; rw [List.map_set]
              have hset_slice := protoChainSliceOwn_set m.Block .full
                (rs.receiverChains.map .ofReceiverChain) rcBuf ci (.ofReceiverChain ch') (by simp [hci_lt])
              rw [← hmap_set] at hset_slice
              have h1 := pack_ratchetState_full m.Block rsPtr rs' padRs rcCap rcBuf
                hrs176 hpadRs hrs24 (by rw [hlen_set]; exact hrcLe) hrc63 hrc104_63 hrcNz hrcAl hrcBnd
              have h2 := vecProtoChain_payload_split m.Block rcBuf rcCap rs'.receiverChains (by rw [hlen_set]; exact hrcLe)
              simp only [↓reduceIte] at h2
              dsimp only [R_ch_outer, R_rs_tail]
              rw [← helem_eq]
              refine Entails.trans ?_ h1
              rw [h2, hlen_set]; sep_rw [Entails.of_eq hset_slice]; sep_perm
            rw [hcmk] at hret; dsimp only [Except.map] at hret
            have hslice_merge' :
                (ProtoMessageKeySliceOwn m.Block mkBuf .full
                  ((ch.messageKeys.map fun mkg =>
                    { cipherKey := [], macKey := [], iv := [], seed := mkg.seed, index := mkg.counter }).take pos) ∗
                 ProtoMessageKeySliceOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full tailMks) =
                ProtoMessageKeySliceOwn m.Block mkBuf .full (ch'.messageKeys.map .ofGenerator) := hslice_merge
            refine Entails.trans ?_ hret
            sep_rw [Entails.of_eq hslice_merge', Entails.of_eq huninit_merge, hch'_own, hrs'_own]
            sep_cancel
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            prog_enter
            prog_steps_block
            first
            | (rw [hrem]
               rw [show (0#64 != 0#64) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
               have hfind_none : ch.messageKeys.findIdx? (fun x => x.counter == counter) = none := by
                 cases hopt : ch.messageKeys.findIdx? (fun x => x.counter == counter) with
                 | none => rfl
                 | some p =>
                   obtain ⟨⟨kp, hkp, heqp⟩, _⟩ := findIdx?_some_spec (fun x => x.counter == counter) ch.messageKeys p hopt
                   have hp_lt : p < ch.messageKeys.length := findIdx_lt_length hopt
                   by_cases hltp : p < pos
                   · exact absurd ((hprev p hltp kp hkp).symm.trans heqp) (by decide +kernel)
                   · have hpeq : p = pos := by omega
                     subst hpeq; cases Option.some.inj (hkp.symm.trans hk_get)
                     exact absurd (heq.symm.trans heqp) (by decide +kernel)
               have hcmk := consumeMessageKey_lt_key_none F rs theirEk ck counter msgType ci ch hlt hci_opt hch_get hfind_none
               prog_enter
               prog_steps_block
               refine Entails.trans (by
                 sep_rw [hrepack_mk, Entails.of_eq hsplit.symm]
                 have htmp := hrepack_all; simp only [hmkCap_ne0, ↓reduceIte] at htmp
                 dsimp only [R_ch_tail, R_ch_outer, R_rs_tail] at htmp
                 dsimp only [R_loop, R_ch_tail, R_ch_outer, R_rs_tail]; sep_rw [htmp]; sep_perm)
                 (dr_dup_msg_b8 m theirEkPtr dqEk theirEk ab k sretPtr ck.index counter
                   (RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗ m.Heap pa sa ∗ R)
                   hab hsret_al hsret_bnd (by
                     rw [hcmk] at hret; dsimp only [Except.map] at hret
                     exact Entails.trans (by sep_perm) hret)))
            | (have hrem_ne : (remB != 0#64) = true := by
                 rw [hrem, bne_iff_ne]
                 intro h0; have ht := congrArg BitVec.toNat h0
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
               rw [hrem_ne]; simp only [↓reduceIte]
               refine Entails.trans (by sep_rw [hrepack_mk, Entails.of_eq hsplit.symm]; sep_perm)
                 (ih (pos + 1) (curPtr + 104#64) (remB - 104#64) (idxV + 1#64) (by omega)
                   (fun j hj y hy => by
                     by_cases hjp : j < pos
                     · exact hprev j hjp y hy
                     · have hjeq : j = pos := by omega
                       subst hjeq; cases Option.some.inj (hy.symm.trans hk_get); exact heq)
                   (by rw [hcur]; exact bv64_step_104 mkBuf pos)
                   (by rw [hrem]; exact bv64_sub_104 rem')))
      refine Entails.trans (by dsimp only [R_loop, R_ch_tail, R_ch_outer, R_rs_tail]; sep_perm)
        (hloop (ch.messageKeys.length - 1) 0 (mkBuf + 56#64)
          (BitVec.ofNat 64 (104 * ch.messageKeys.length) - 104#64) 0#64 (by omega)
          (fun _ hj => absurd hj (Nat.not_lt_zero _))
          (by simp) (bv64_sub_104_len ch.messageKeys.length hmk_pos))

/-! ## 4. Top-Level V5 Contract (`IsVDecErrBranch`) -/

/-- V5 `0-sorry` atom-level contract for `RatchetState::consume_message_key` (`P109`) on the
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
  have hst_find : 384 ≤ stackRem := Nat.le_trans (by decide +kernel) (Nat.le_max_left _ _)
  have hLinked := dr_err_prog_linked m theirEkPtr dqEk theirEk stackRem
    hst_alloc hst_free hst_find hpl hcore hfind hcmk hro hrt hm hlog hbb hmemmove hlog_align hlog_bnd
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    match xs with
    | [x0, x1, x2, x3, x4, x5, x6] =>
      ⌜x8 = sretPtr ∧ x0 = rsPtr ∧ x1 = theirEkPtr ∧ x2 = ckPtr ∧
        x3.truncate 32 = counter ∧ x4.truncate 8 = messageTypeByte msgType ∧
        x5 = addrStrPtr ∧ x6 = BitVec.ofNat 64 addrStr.length ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 0x58 ∗
      RatchetStateOwn m.Block rsPtr .full rs ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ChainKeyAt ckPtr .full ck ∗
      ptsTo addrStrPtr dqAddr addrStr ∗
      m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn m.Block rsPtr .full rs' ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗
      ptsTo addrStrPtr dqAddr addrStr ∗
      m.Heap pa sa
  refine abiCallOk_of_wpProgCall_sret_first (sym := 99) (ccId := 0) (cc := drConsumeMsgKey_cc)
    (nArgs := 7) (tp := 0#64) hLinked rfl hstack preFn postFn
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro x8 xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · dsimp only [preFn]
    have hro292 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl :=
      Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
    have hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl :=
      Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
    have hctx_ext : ctx ⊢ MaxLogOffCtx pl ∗
        RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ∗
        RODataAtomLoaded cst16_off190Atom pl := by
      have d1 := Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hlog)
      have d2 := Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hro292)
      exact Entails.trans d1 (Entails.trans (sepConj_mono_left _ d2)
        (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hro190)) (by sep_perm)))
    refine Entails.trans (sepConj_mono_left _ hctx_ext) ?_
    rw [AtomSep.sepConj_comm, sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
      hsret_al, hsret_bnd, _, _, hpn_le, hsln_le⟩ => ?_
    rcases hx8.symm with rfl; rcases hx0.symm with rfl; rcases hx1.symm with rfl
    rcases hx2.symm with rfl; rcases hx5.symm with rfl; rcases hx6 with rfl
    refine Entails.trans (Q := ChainKeyAt ckPtr .full ck ∗ _) (by sep_perm) ?_
    unfold ChainKeyAt; rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    dsimp only [drErrProg]
    prog_inline
    intro ab _
    dsimp only [drErrMidFn]
    prog_alloca_split (ab 0) into [124, 4, 8, 8, 4, 4, 8, 224]
    prog_enter
    prog_steps_block
    refine Entails.trans (Q := ⌜(ab 0).toNat + 384 ≤ 2 ^ 64⌝ ∗ _) (by dsimp only; sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun hab => ?_
    rw [hw3]
    simp only [Val.encodeLE]
    have hck_fg : (ptsTo ckPtr .full (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) .full ck.index) ⊢
        |==> ptsToUninit ckPtr 36 := by
      have f1 : ptsTo ckPtr .full (keyToBytes32 ck.key) ⊢ |==> ptsToUninit ckPtr 32 :=
        (show (keyToBytes32 ck.key).length = 32 by simp [keyToBytes32]) ▸ ptsTo_uninit_of_full ckPtr _
      have f2 : ptsToU32 (ckPtr + 32#64) .full ck.index ⊢ |==> ptsToUninit (ckPtr + 32#64) 4 :=
        ptsTo_uninit_of_full (ckPtr + 32#64) (leBytes32 ck.index)
      refine Entails.trans (bupd_pair f1 f2) (bupd_mono ?_)
      rw [show (36 : Nat) = 32 + 4 from rfl, ptsToUninit_add (by decide +kernel)]; exact Entails.rfl
    rcases herr with ⟨hle_ctr, hmax_lt⟩ | hlt_ctr
    · have hule : ck.index.ule counter = true := BitVec.ule_iff_le.mpr hle_ctr
      rw [hule]; simp only [↓reduceIte]
      have hcmk_eq := consumeMessageKey_too_far_eq F rs theirEk ck counter msgType hle_ctr hmax_lt
      have hnlt : ¬ (counter < ck.index) := BitVec.not_lt.mpr hle_ctr
      have hp36 : ratchetConsumeMkPhysNeed rs ck counter = mallocPhysCost 36 := by
        unfold ratchetConsumeMkPhysNeed; simp only [hnlt, ↓reduceIte, hmax_lt]
      have hs36 : ratchetConsumeMkSlotsNeed rs ck counter = mallocSlotsCost 36 := by
        unfold ratchetConsumeMkSlotsNeed; simp only [hnlt, ↓reduceIte, hmax_lt]
      refine Entails.trans (by sep_perm)
        (dr_too_far_b11 m rsPtr theirEkPtr ckPtr sretPtr dqEk rs theirEk ck counter msgType
          x4 addrStrPtr (BitVec.ofNat 64 addrStr.length) physAvail slotsAvail ab _ _
          hab hmax_lt hmaxJumps hw4 (by omega) (by omega) hsret_al hsret_bnd ?_)
      refine Entails.trans (Q := (|==> ptsToUninit ckPtr 36) ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono_left _ hck_fg))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      dsimp only [matchGprList, postFn]
      rw [hcmk_eq]; dsimp only [Except.map]
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 36))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 36))
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
    · have hule : ck.index.ule counter = false := by
        cases h : ck.index.ule counter with
        | false => rfl
        | true => exact absurd (BitVec.ule_iff_le.mp h) (BitVec.not_le.mpr hlt_ctr)
      rw [hule]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm)
        (dr_lt_b1 m F rsPtr theirEkPtr sretPtr dqEk rs theirEk ck counter msgType
          physAvail slotsAvail ab _ _ _ hab hsret_al hsret_bnd hlt_ctr hchains
          (bupd_forget_entry_alloca (ab 0) counter ck.index addrStrPtr (BitVec.ofNat 64 addrStr.length)) ?_)
      cases hres : RatchetState.consumeMessageKey F theirEk ck counter msgType rs with
      | mk res rs' =>
        dsimp only
        refine Entails.trans (Q := (|==> ptsToUninit ckPtr 36) ∗ _)
          (Entails.trans (by sep_perm) (sepConj_mono_left _ hck_fg))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        dsimp only [matchGprList, postFn]
        rw [hres]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ physAvail)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
  · simp at hLen

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2b
