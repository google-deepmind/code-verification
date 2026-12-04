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
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame

/-!
# VDec Error-Branch Contract for `RatchetState::consume_message_key` (`Protocol.DoubleRatchet2b`)

Proves the `tooFarInFuture` (`InvalidMessage`) and `counter < ck.index` not-found
(`DuplicatedMessage`) error branches of `P109` (`RatchetState::consume_message_key`) via
`ProofLib.VDec` (`GeneratedLean.VDec.DrConsumeMsgKeyDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails Reaches emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  ptsTo_uninit_of_full sepExists sepExists_intro sepConj_assoc emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right
  pure_sepConj_intro_left bupd_mono bupd_frame_r bupd_sepConj bupd_trans
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey MessageKeyGenerator ReceiverChain RatchetState
  MessageType SignalProtocolError Mut
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.SessionModel.AdvanceAndFrame (exec_bind)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx
  ProtocolMergedRoCtx maxLogLevelFilterSym subtleBlackBoxDalekSym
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
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenVal)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetConsumeMessageKeyAtom ConsumeMessageKeyResultOwn
  FindIdxRetRegs findReceiverChainIndexSpec protoChainSliceOwn_split findIdx_lt_length
  findIdxFrom findIdxFrom_zero find_receiver_chain_index_atom_ok
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMessageKeySpec ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed
  ratchetConsumeMkStackNeed protoMessageKeySliceOwn_split vecProtoChain_payload_split
  pack_ratchetState_full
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
  drConsumeMsgKey_ir_14 drConsumeMsgKey_ir_15 drConsumeMsgKey_ir_61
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

/-- Predicate characterizing the two error branches proved via `VDec`: `tooFarInFuture` and
`counter < ck.index` not-found (`DuplicatedMessage`). -/
@[expose] def IsVDecErrBranch (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) : Prop :=
  (ck.index ≤ counter ∧ rs.maxForwardJumps < (counter - ck.index).toNat) ∨
  (counter < ck.index ∧
    (rs.findReceiverChainIndex theirEk = none ∨
      ∃ ci ch, rs.findReceiverChainIndex theirEk = some ci ∧ rs.receiverChains[ci]? = some ch ∧
        ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = none))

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
    (hcallees : VDec.Lift.CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms)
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
    fun _ => False,
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False, fun _ => False, fun _ => False,
    fun s => ∃ bufPtr rcs, s = abiCallSpec 3 2 (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk)
  ]

private theorem dr_err_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64) (dqEk : Dfrac) (theirEk : PublicKey)
    (stackRem : Nat) (hst_alloc : m.mallocStackNeed ≤ stackRem) (hst_find : 384 ≤ stackRem)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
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
  | 1 | 3 | 4 | 5 => cases h; exact calleeEntryOk_data
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers ratchetConsumeMessageKeyAtom.id r.offset)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, {}, Nat.zero_le _, rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 6 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers ratchetConsumeMessageKeyAtom.id r.offset)
      fun _ ⟨bufPtr, rcs, hs⟩ => ⟨findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk, hs, {},
        by simpa [findReceiverChainIndexSpec] using hst_find,
        find_receiver_chain_index_atom_ok m.Block bufPtr theirEkPtr .full dqEk rcs theirEk
          hpl hcore hrat hsess hro hlog hbb hlog_align hlog_bnd⟩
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
    (sretPtr : BitVec 64) (pad4 speTail32 outTail32 : List (BitVec 8)) (ckIdx counter : BitVec 32)
    (v1 v2 : Val) (v3 : BitVec 64) (v4 v5 : Val) (R : SepProp)
    (hpad4 : pad4.length = 4) (hspeTail32 : speTail32.length = 32) (houtTail32 : outTail32.length = 32)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.duplicatedMessage ckIdx counter)) ∗
        ptsToUninit (ab 0) 380 ∗ R ⊢ post []) :
    IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 7
      [.i64 sretPtr, v1, v2, .i64 v3, v4, v5, .i64 (ckIdx.zeroExtend 64), .i64 (counter.zeroExtend 64)]
      (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 4 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗ ptsTo (sretPtr + 24#64) .full speTail32 ∗
        ptsTo (sretPtr + 56#64) .full outTail32 ∗ ptsToUninit (ab 0) 380 ∗ R) tailPost := by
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
  ir_blk drConsumeMsgKey_ir_61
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
    (pad4 tail15 outTail32 : List (BitVec 8)) (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (mtReg addrPtr addrLen : BitVec 64) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (R : SepProp)
    (hpad4 : pad4.length = 4) (htail15 : tail15.length = 15) (houtTail32 : outTail32.length = 32)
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
        RODataAtomLoaded cst16_off190Atom pl ∗
        ptsToUninit sretPtr 4 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 16 ∗
        ptsToUninit (sretPtr + 40#64) 1 ∗ ptsTo (sretPtr + 41#64) .full tail15 ∗
        ptsTo (sretPtr + 56#64) .full outTail32 ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗ m.Heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 120 ∗ ptsToU32 (ab 0 + 120#64) .full counter ∗
        ptsToU64 (ab 0 + 124#64) .full addrPtr ∗ ptsToU64 ((ab 0 + 124#64) + 8#64) .full addrLen ∗
        ptsToUninit (ab 0 + 140#64) 4 ∗ ptsToU32 (ab 0 + 144#64) .full ck.index ∗
        ptsToUninit (ab 0 + 148#64) 8 ∗ ptsToUninit (ab 0 + 156#64) 224 ∗ R) tailPost := by
  refine IRReaches.conseq (P' := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
  unfold RatchetStateOwn; rw [Carbon.sepExists_sepConj_left]; refine IRReaches.exists_left fun padRs => ?_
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
  ir_blk drConsumeMsgKey_ir_61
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

private theorem dr_lt_not_found_b1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rsPtr theirEkPtr sretPtr : BitVec 64)
    (pad4 speTail32 outTail32 : List (BitVec 8)) (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ckIdx counter : BitVec 32)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (R : SepProp)
    (hpad4 : pad4.length = 4) (hspeTail32 : speTail32.length = 32) (houtTail32 : outTail32.length = 32)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hnotfound : rs.findReceiverChainIndex theirEk = none ∨
      ∃ ci ch, rs.findReceiverChainIndex theirEk = some ci ∧ rs.receiverChains[ci]? = some ch ∧
        ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = none)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.error (.duplicatedMessage ckIdx counter)) ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        ptsToUninit (ab 0) 380 ∗ R ⊢ post []) :
    IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 1
      [.i64 rsPtr, .i64 theirEkPtr, .i64 sretPtr, .i64 (ckIdx.zeroExtend 64), .i64 (counter.zeroExtend 64)]
      (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 4 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗ ptsTo (sretPtr + 24#64) .full speTail32 ∗
        ptsTo (sretPtr + 56#64) .full outTail32 ∗ RatchetStateOwn m.Block rsPtr .full rs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 380 ∗ R) tailPost := by
  refine IRReaches.conseq (P' := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
  unfold RatchetStateOwn; rw [Carbon.sepExists_sepConj_left]; refine IRReaches.exists_left fun padRs => ?_
  rw [sepConj_assoc]; refine IRReaches.pure_left fun ⟨hrs176, hpadRs⟩ => ?_
  refine IRReaches.conseq (P' := VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗ _) (by sep_perm) ?_
  unfold VecProtoChainOwn
  rw [Carbon.sepExists_sepConj_left]; refine IRReaches.exists_left fun rcCap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine IRReaches.exists_left fun rcBuf => ?_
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
    ir_branch_bv hne
    · refine IRReaches.conseq (by dsimp only [R_rs_tail] at hpack_rs; sep_rw [hpack_rs]; sep_perm)
        (dr_dup_msg_b7 m theirEkPtr dqEk theirEk ab post tailPost sretPtr pad4 speTail32 outTail32 ckIdx counter
          _ _ _ _ _ _ hpad4 hspeTail32 houtTail32 hsret_al hsret_bnd (Entails.trans (by sep_perm) hret))
    · exfalso; rw [hret_find] at hne; revert hne; decide
  | some ci =>
    rw [hci_opt] at hret_find; dsimp only [FindIdxRetRegs] at hret_find; obtain ⟨hrTag, hrIdx⟩ := hret_find
    have hci_lt : ci < rs.receiverChains.length := findIdx_lt_length hci_opt
    obtain ⟨ch, hch_get⟩ : ∃ ch, rs.receiverChains[ci]? = some ch := Option.isSome_iff_exists.mp (by simp [hci_lt])
    have hkeys_none : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = none := by
      rcases hnotfound with hn | ⟨ci', ch', hci', hch', hkn⟩
      · rw [hci_opt] at hn; cases hn
      · cases Option.some.inj (hci'.symm.trans hci_opt); cases Option.some.inj (hch'.symm.trans hch_get); exact hkn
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
    rw [Carbon.sepExists_sepConj_left]; refine IRReaches.exists_left fun mkCap => ?_
    rw [Carbon.sepExists_sepConj_left]; refine IRReaches.exists_left fun mkBuf => ?_
    rw [sepConj_assoc]
    refine IRReaches.pure_left fun ⟨helem24, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩ => ?_
    have hml_mk : (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).length = ch.messageKeys.length := List.length_map _
    rw [hml_mk] at hmkLe ⊢
    have hmadd_eq : rcBuf + rIdx * BitVec.zeroExtend 64 104#32 = elemPtr := by
      rw [hrIdx, ← helem_eq]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      change (ci % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ci) % 2 ^ 64; omega
    let R_ch_tail :=
      RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
      RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
      ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
      ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey) ∗
      ProtoChainSliceOwn m.Block rcBuf .full ((rs.receiverChains.map .ofReceiverChain).take ci) ∗
      ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))) .full
        ((rs.receiverChains.map .ofReceiverChain).drop (ci + 1)) ∗ R_rs_tail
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
      dsimp only [R_ch_tail]
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hch_own) ?_)
      rw [← helem_eq]; refine Entails.trans (by sep_perm) (Entails.trans ?_ hpack_rs)
      rw [hrc_split]; sep_perm
    ir_blk drConsumeMsgKey_ir_3
    rw [hmadd_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps; ir_undef u3
    ir_branch_bv hmkz
    · refine IRReaches.conseq (by
        simp only [↓reduceIte]
        dsimp only [R_ch_tail, R_rs_tail] at hrepack_all
        sep_rw [hrepack_all]; sep_perm)
        (dr_dup_msg_b7 m theirEkPtr dqEk theirEk ab post tailPost sretPtr pad4 speTail32 outTail32 ckIdx counter
          _ _ _ _ _ _ hpad4 hspeTail32 houtTail32 hsret_al hsret_bnd (Entails.trans (by sep_perm) hret))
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
    have hall_ne := findIdxFrom_none_forall (fun mk => mk.counter == counter) ch.messageKeys 0
      (by rwa [findIdxFrom_zero])
    let R_loop :=
      ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (mkCap - ch.messageKeys.length)) ∗
      m.Block mkBuf (104 * mkCap) ∗ R_ch_tail ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗ R
    have hloop : ∀ (rem pos : Nat) (curPtr remB idxV : BitVec 64),
        pos + (rem + 1) = ch.messageKeys.length →
        curPtr = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 0x38#64 →
        remB = BitVec.ofNat 64 (104 * rem) →
        IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab post 5
          [.i64 curPtr, .i64 (counter.zeroExtend 64), .i64 sretPtr, .i64 remB,
           .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 elemPtr, .i64 idxV,
           .i64 rsPtr, .i64 rTag, .i64 rIdx, .i64 (ckIdx.zeroExtend 64)]
          (MaxLogOffCtx pl ∗ ptsToUninit sretPtr 4 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
            ptsToUninit (sretPtr + 8#64) 16 ∗ ptsTo (sretPtr + 24#64) .full speTail32 ∗
            ptsTo (sretPtr + 56#64) .full outTail32 ∗
            ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) ∗
            ptsToUninit (ab 0) 380 ∗ R_loop) tailPost := by
      intro rem
      induction rem with
      | zero | succ rem' ih =>
        intro pos curPtr remB idxV hpr hcur hrem
        have hpos_lt : pos < ch.messageKeys.length := by omega
        obtain ⟨k, hk_get⟩ : ∃ k, ch.messageKeys[pos]? = some k := Option.isSome_iff_exists.mp (by simp [hpos_lt])
        have hsplit := protoMessageKeySliceOwn_split m.Block .full (ch.messageKeys.map .ofGenerator)
          mkBuf pos (.ofGenerator k) (by simp [hk_get])
        refine IRReaches.conseq (P' := ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator k) ∗ _)
          (by sep_rw [Entails.of_eq hsplit]; sep_perm) ?_
        unfold ProtoMessageKeyOwn ProtoMessageKeyData.ofGenerator
        rw [Carbon.sepExists_sepConj_left]; refine IRReaches.exists_left fun padMk => ?_
        rw [sepConj_assoc]; refine IRReaches.pure_left fun ⟨hcur104, hpadMk⟩ => ?_
        have haddr : curPtr + 0x28#64 = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64 := by rw [hcur]; bv_omega
        ir_blk drConsumeMsgKey_ir_5
        ir_branch_bv heq
        · exfalso
          have hkne := hall_ne pos hpos_lt k hk_get
          simp only [beq_iff_eq] at heq; simp only [beq_eq_false_iff_ne] at hkne; exact hkne heq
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
        ir_blk drConsumeMsgKey_ir_6
        first
        | (rw [hrem]; ir_branch_bv hne0
           · exfalso; revert hne0; decide
           refine IRReaches.conseq (by
             sep_rw [hrepack_mk, Entails.of_eq hsplit.symm]
             have htmp := hrepack_all; simp only [hmkCap_ne0, ↓reduceIte] at htmp
             dsimp only [R_ch_tail, R_rs_tail] at htmp
             dsimp only [R_loop, R_ch_tail, R_rs_tail]; sep_rw [htmp]; sep_perm)
             (dr_dup_msg_b7 m theirEkPtr dqEk theirEk ab post tailPost sretPtr pad4 speTail32 outTail32 ckIdx counter
               _ _ _ _ _ _ hpad4 hspeTail32 houtTail32 hsret_al hsret_bnd (Entails.trans (by sep_perm) hret)))
        | (ir_branch_bv hne0; swap
           · exfalso; rw [hrem] at hne0
             have hlt64 : 104 * (rem' + 1) < 2 ^ 64 := by omega
             have hsub_ne : (BitVec.ofNat 64 (104 * (rem' + 1)) - 0x68#64) + 0x68#64 ≠ 0#64 := by
               intro h0; have ht := congrArg BitVec.toNat h0
               rw [BitVec.sub_add_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; simp at ht
             simp only [bne_eq_false_iff_eq] at hne0; exact hsub_ne hne0
           refine IRReaches.conseq (by sep_rw [hrepack_mk, Entails.of_eq hsplit.symm]; sep_perm)
             (ih (pos + 1) (curPtr + 0x68#64) (remB - 0x68#64) (idxV + 1#64) (by omega)
               (by rw [hcur]; bv_omega) (by rw [hrem]; bv_omega)))
    refine IRReaches.conseq (by dsimp only [R_loop, R_ch_tail, R_rs_tail]; sep_perm)
      (hloop (ch.messageKeys.length - 1) 0 (mkBuf + 0x38#64)
        (BitVec.ofNat 64 (104 * ch.messageKeys.length) - 0x68#64) 0#64 (by omega) (by bv_omega) (by bv_omega))

/-! ## 4. Top-Level VDec Contract for Error Branches (`IsVDecErrBranch`) -/

/-- VDec `0-sorry` atom-level contract for `RatchetState::consume_message_key` (`P109`) on the
`tooFarInFuture` and `counter < ck.index` not-found (`DuplicatedMessage`) branches. -/
theorem ratchet_consume_message_key_vdec_err_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (herr : IsVDecErrBranch rs theirEk ck counter) (hmaxJumps : rs.maxForwardJumps < 2 ^ 64)
    (hphys : ratchetConsumeMkPhysNeed rs ck counter ≤ physNeed)
    (hslots : ratchetConsumeMkSlotsNeed rs ck counter ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed m panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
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
  have hst_find : 384 ≤ stackRem := Nat.le_trans (by decide) (Nat.le_max_left _ _)
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hro292 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcallees := dr_err_callees_ok m theirEkPtr dqEk theirEk stackRem
    hst_alloc hst_find hpl hcore hsess hrat hro hrt hm hlog hbb hlog_align hlog_bnd
  have hctx_dup : ctx ⊢ ctx ∗ MaxLogOffCtx pl ∗
      RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ∗
      RODataAtomLoaded cst16_off190Atom pl := by
    have d1 := Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right ctx hlog)
    have d2 := Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right ctx hro292)
    have d3 := Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right ctx hro190)
    exact Entails.trans d1 (Entails.trans (sepConj_mono_left _ d2)
      (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ d3)) (by sep_perm)))
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  dsimp only [ratchetConsumeMessageKeySpec]
  rw [sret_split_err sretPtr]
  refine Reaches.conseq (P' := ptsToUninit (sretPtr + 4#64) 4 ∗ _) (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.materialize_uninit (sretPtr + 4#64) 4 fun pad4 hpad4 => ?_
  refine Reaches.conseq (P' := ptsToUninit (sretPtr + 56#64) 32 ∗ _) (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.materialize_uninit (sretPtr + 56#64) 32 fun outTail32 houtTail32 => ?_
  let postBody : SepProp :=
    let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn m.Block rsPtr .full rs' ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗ ptsTo addrStrPtr dqAddr addrStr ∗ m.Heap pa sa
  let mkSpec (sretMid : SepProp) : AbiSpec := {
    stackNeed := 480 + stackRem
    pre := fun rb' =>
      ⌜rb'.x8 = sretPtr ∧ rb'.x0 = rsPtr ∧ rb'.x1 = theirEkPtr ∧ rb'.x2 = ckPtr ∧
        rb'.x3.truncate 32 = counter ∧ rb'.x4.truncate 8 = messageTypeByte msgType ∧
        rb'.x5 = addrStrPtr ∧ rb'.x6 = BitVec.ofNat 64 addrStr.length ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      MaxLogOffCtx pl ∗ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl ∗
      RODataAtomLoaded cst16_off190Atom pl ∗
      ptsToUninit sretPtr 4 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToUninit (sretPtr + 8#64) 16 ∗ sretMid ∗ ptsTo (sretPtr + 56#64) .full outTail32 ∗
      RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ChainKeyAt ckPtr .full ck ∗ ptsTo addrStrPtr dqAddr addrStr ∗ m.Heap physAvail slotsAvail
    post := fun _ _ => postBody
  }
  have hrepack_sret : ∀ (sretMid : SepProp),
      (∀ ab sret a0 a1 a2 a3 a4 a5 a6,
        let args := [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
        IRReaches drConsumeMsgKeyIR (drErrCallees m theirEkPtr dqEk theirEk) ab
          (fun rv => VDec.Lift.abiCallPostSret (mkSpec sretMid) args 0 rv ∗ ptsToUninit (ab 0) 380 ∗ emp)
          0 args
          ((mkSpec sretMid).pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗
            ptsToUninit (ab 0) 380 ∗ emp)
          (tailPost := VDec.Lift.abiCallPostSret (mkSpec sretMid) args 0)) →
      Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id)
        (ptsTo (sretPtr + 56#64) .full outTail32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
          ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ sretMid ∗
          ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp cap ∗
          ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
            rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
            rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
            addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
            physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
          ChainKeyAt ckPtr .full ck ∗ ptsTo addrStrPtr dqAddr addrStr ∗ m.Heap physAvail slotsAvail)
        (fun x => ⌜x = rb.x30⌝ ∗ ∃ₛ rb', ⌜Carbon.CalleeSavedPreservedFor Carbon.AbiFlavor.sysv rb rb'⌝ ∗
          Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp cap ∗ postBody) := by
    intro sretMid hfn
    have hok := liftFnAtom_abi_sret_sound_withMaxCalleeStack ratchetConsumeMessageKeyAtom
      drConsumeMsgKeyMachCFG drConsumeMsgKeyHints drConsumeMsgKeyIR
      (drErrCallees m theirEkPtr dqEk theirEk) (mkSpec sretMid) 7 0 stackRem
      hcode drConsumeMsgKey_decompiled drConsumeMsgKey_all64 rfl rfl rfl rfl
      { pre_eq := fun rb => by rw [VDec.Lift.readCallArgValsSret_7, VDec.Lift.regsOfArgsSret_7]
        post_eq := fun _ _ => rfl } hcallees
      (irFnOk_abiSret7 fun ab sret a0 a1 a2 a3 a4 a5 a6 => by
        rw [show drConsumeMsgKeyIR.entry = 0 from rfl, show drConsumeMsgKeyIR.allocas = [380] from rfl]
        exact hfn ab sret a0 a1 a2 a3 a4 a5 a6)
    have hcall := AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hstack hle)
    refine Reaches.conseq ?_ (fun _ => Entails.rfl) hcall
    dsimp only [mkSpec]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_perm))
  have hck_forget :
      ptsTo ckPtr .full (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) .full ck.index ⊢
      |==> ptsToUninit ckPtr 36 := by
    have f1 : ptsTo ckPtr .full (keyToBytes32 ck.key) ⊢ |==> ptsToUninit ckPtr 32 := by
      simpa [keyToBytes32] using ptsTo_uninit_of_full ckPtr (keyToBytes32 ck.key)
    have f2 : ptsToU32 (ckPtr + 32#64) .full ck.index ⊢ |==> ptsToUninit (ckPtr + 32#64) 4 :=
      ptsTo_uninit_of_full (ckPtr + 32#64) (leBytes32 ck.index)
    refine Entails.trans (bupd_pair f1 f2) (bupd_mono ?_)
    rw [← ptsToUninit_add (by decide)]; exact Entails.rfl
  rcases herr with ⟨hle_ctr, hmax_lt⟩ | ⟨hlt_ctr, hnf⟩
  · have hsp32 : ptsToUninit (sretPtr + 24#64) 32 =
        (ptsToUninit (sretPtr + 24#64) 16 ∗ ptsToUninit (sretPtr + 40#64) 1 ∗ ptsToUninit (sretPtr + 41#64) 15) := by
      have s1 := ptsToUninit_add (addr := sretPtr + 24#64) (m := 16) (n := 16) (by decide)
      have s2 := ptsToUninit_add (addr := sretPtr + 40#64) (m := 1) (n := 15) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at s1 s2; rw [s1, s2]
    refine Reaches.conseq (P' := ptsToUninit (sretPtr + 41#64) 15 ∗ _) (by rw [hsp32]; sep_perm) (fun _ => Entails.rfl) ?_
    refine Reaches.materialize_uninit (sretPtr + 41#64) 15 fun tail15 htail15 => ?_
    refine Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
      (hrepack_sret (ptsToUninit (sretPtr + 24#64) 16 ∗ ptsToUninit (sretPtr + 40#64) 1 ∗ ptsTo (sretPtr + 41#64) .full tail15)
        fun ab sret a0 a1 a2 a3 a4 a5 a6 => ?_)
    dsimp only [mkSpec, VDec.Lift.abiCallPostSret, postBody]
    rw [sepConj_assoc]
    refine IRReaches.pure_left fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
      hsret_al, hsret_bnd, _, _, hpn_le, hsln_le⟩ => ?_
    rcases hx8.symm with rfl; rcases hx0.symm with rfl; rcases hx1.symm with rfl
    rcases hx2.symm with rfl; rcases hx5.symm with rfl; rcases hx6 with rfl
    refine IRReaches.conseq (P' := ChainKeyAt ckPtr .full ck ∗ _) (by sep_perm) ?_
    unfold ChainKeyAt; rw [sepConj_assoc]; refine IRReaches.pure_left fun _ => ?_
    refine IRReaches.conseq (by rw [alloca_split_entry (ab 0)]; sep_perm) ?_
    ir_blk drConsumeMsgKey_ir_0
    rw [hw3]; ir_branch_bv hcs
    swap; · exfalso; simp only [decide_eq_false_iff_not] at hcs; exact hcs (BitVec.le_def.mp hle_ctr)
    have hnlt : ¬ (counter < ck.index) := BitVec.not_lt.mpr hle_ctr
    have hpn_eq : ratchetConsumeMkPhysNeed rs ck counter = mallocPhysCost 36 := by
      simp only [ratchetConsumeMkPhysNeed, hnlt, hmax_lt, ↓reduceIte]
    have hsln_eq : ratchetConsumeMkSlotsNeed rs ck counter = mallocSlotsCost 36 := by
      simp only [ratchetConsumeMkSlotsNeed, hnlt, hmax_lt, ↓reduceIte]
    refine IRReaches.bupd (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hck_forget) (bupd_frame_r _ _))) ?_
    refine IRReaches.conseq (by sep_perm)
      (dr_too_far_b11 m rsPtr theirEkPtr ckPtr sretPtr pad4 tail15 outTail32 dqEk rs theirEk ck counter
        msgType a4 addrStrPtr (BitVec.ofNat 64 addrStr.length) physAvail slotsAvail ab _ _ _
        hpad4 htail15 houtTail32 hmax_lt hmaxJumps hw4 (by rw [hpn_eq] at hphys; omega) (by rw [hsln_eq] at hslots; omega)
        hsret_al hsret_bnd ?_)
    rw [consumeMessageKey_too_far_eq F rs theirEk ck counter msgType hle_ctr hmax_lt]; dsimp only [Except.map]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (physAvail - mallocPhysCost 36)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (slotsAvail - mallocSlotsCost 36)))
    rw [pure_eq_emp ⟨by rw [hpn_eq] at hphys; omega, by rw [hsln_eq] at hslots; omega⟩, emp_sepConj]; sep_perm
  · refine Reaches.conseq (P' := ptsToUninit (sretPtr + 24#64) 32 ∗ _) (by sep_perm) (fun _ => Entails.rfl) ?_
    refine Reaches.materialize_uninit (sretPtr + 24#64) 32 fun speTail32 hspeTail32 => ?_
    refine Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
      (hrepack_sret (ptsTo (sretPtr + 24#64) .full speTail32) fun ab sret a0 a1 a2 a3 a4 a5 a6 => ?_)
    dsimp only [mkSpec, VDec.Lift.abiCallPostSret, postBody]
    rw [sepConj_assoc]
    refine IRReaches.pure_left fun ⟨hx8, hx0, hx1, hx2, hw3, _, hx5, hx6,
      hsret_al, hsret_bnd, _, _, _, _⟩ => ?_
    rcases hx8.symm with rfl; rcases hx0.symm with rfl; rcases hx1.symm with rfl
    rcases hx2.symm with rfl; rcases hx5.symm with rfl; rcases hx6 with rfl
    refine IRReaches.conseq (P' := ChainKeyAt ckPtr .full ck ∗ _) (by sep_perm) ?_
    unfold ChainKeyAt; rw [sepConj_assoc]; refine IRReaches.pure_left fun _ => ?_
    refine IRReaches.conseq (by rw [alloca_split_entry (ab 0)]; sep_perm) ?_
    ir_blk drConsumeMsgKey_ir_0
    rw [hw3]; ir_branch_bv hcs
    · exfalso; simp only [decide_eq_true_eq] at hcs; exact BitVec.not_le.mpr hlt_ctr (BitVec.le_def.mpr hcs)
    have hcmk_eq : RatchetState.consumeMessageKey F theirEk ck counter msgType rs =
        (.error (.duplicatedMessage ck.index counter), rs) := by
      rcases hnf with hn | ⟨ci, ch, hci, hch, hk⟩
      · exact consumeMessageKey_lt_chain_none F rs theirEk ck counter msgType hlt_ctr hn
      · exact consumeMessageKey_lt_key_none F rs theirEk ck counter msgType ci ch hlt_ctr hci hch hk
    refine IRReaches.bupd (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (bupd_pair hck_forget
        (bupd_forget_entry_alloca (ab 0) counter ck.index addrStrPtr (BitVec.ofNat 64 addrStr.length))))
        (bupd_frame_r _ _))) ?_
    refine IRReaches.conseq (by sep_perm)
      (dr_lt_not_found_b1 m rsPtr theirEkPtr sretPtr pad4 speTail32 outTail32 dqEk rs theirEk ck.index counter
        ab _ _ _ hpad4 hspeTail32 houtTail32 hsret_al hsret_bnd hnf ?_)
    rw [hcmk_eq]; dsimp only [Except.map]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
    rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]; sep_perm

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2b
