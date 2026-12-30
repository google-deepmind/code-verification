/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
public import BugInjection.Proofs.Computational.Tier1a.Bug20Clone
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
import ProofLib.Arm64.V5
import GeneratedLean.VDec.BugV5Bug20ConsumeMkDecomp
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# ProofLib V5 Contract for `Natural/Bug20` `consume_message_key` (`Bug20ConsumeMk`)

Proves the `counter < ck.index` found-head branch of the mutated
`RatchetState::consume_message_key` (`bug20ConsumeMkAtom`) under `Natural/Bug20`
(`skipped-message-key-find-without-remove`) via ProofLib V5 Tier-0 `MidProg`
(`GeneratedLean.VDec.BugV5Bug20ConsumeMkDecomp`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepExists sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right
  pure_sepConj_intro_left bupd_mono bupd_frame_r bupd_sepConj bupd_trans bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (AllocaId CallConvId SymId Val V4Fn wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64Loc FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidFn MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_sret_first bupd_pair
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey MessageKeyGenerator ReceiverChain RatchetState
  MessageType SignalProtocolError
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptSenderChainAt RatchetStateOwn
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenVal MessageKeyGenValOwn)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ConsumeMessageKeyResultOwn FindIdxRetRegs findReceiverChainIndexSpec
  protoChainSliceOwn_split findIdx_lt_length
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (pack_ratchetState_full)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_toNat ptsToU64_pair_eq
  ProtoMessageKeyCloneBounded ClonedVecParts max_malloc_req_lt_pow63
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (mkCost vecU8Cost)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (leBytes128_pair64)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (
  bug20ConsumeMkAtom bug20MkCloneRefId
)
open BugInjection.Proofs.Computational.Tier1a.Bug20Clone (
  RustVecU8TightOwn ProtoMessageKeyTightOwn bug20MkCloneCostSpec bug20MkCloneSpec
)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk (
  ratchetConsumeMessageKeySpecOf
)
open GeneratedLean.VDec.BugV5Bug20ConsumeMkDecomp (
  bug20ConsumeMk_cc bug20ConsumeMk_ccTable bug20ConsumeMk_hints
  bug20ConsumeMk_l2 bug20ConsumeMk_lowerSoundWith
)

/-! ## 1. Pure Evaluator & Byte / Separation-Logic Helpers -/

/-- Pure evaluator for `Natural/Bug20`'s mutated `consume_message_key`: on
`counter < ck.index` it returns the matching skipped key without removing it
from `receiverChains[idx].messageKeys`. -/
@[expose] def bug20ConsumeMkEval (F : ShaCompress)
    (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (rs : RatchetState) :
    Except SignalProtocolError MessageKeyGenerator × RatchetState :=
  if counter < ck.index then
    match rs.receiverChains.findIdx?
      (fun c => c.senderRatchetKey == theirEk) with
    | none => (.error (.invalidMessage msgType .tooFarInFuture), rs)
    | some idx =>
      match rs.receiverChains[idx]? with
      | none => (.error (.invalidMessage msgType .tooFarInFuture), rs)
      | some rc =>
        match rc.messageKeys.find? (fun k => k.counter == counter) with
        | none => (.error (.duplicatedMessage ck.index counter), rs)
        | some k => (.ok k, rs)
  else
    RatchetState.consumeMessageKey F theirEk ck counter msgType rs

private theorem b20_leBytes64_or_u32_shl32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) = leBytes32 lo ++ leBytes32 hi := by
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    ext i hi'
    have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  }

private theorem b20_reassemble_seed_len_bytes (wLen : BitVec 64) :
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

private theorem b20_split_q16_3shift (wCap wPtr : BitVec 64) :
    let b01 := leBytes16 (wCap.truncate 16)
    let b2 := wCap.extractLsb' 16 8
    let x22 := (wCap >>> 24) ||| (wPtr <<< 40)
    let w23 := (wPtr >>> 24).truncate 32
    let b15 := wPtr.extractLsb' 56 8
    leBytes64 wCap ++ leBytes64 wPtr = b01 ++ [b2] ++ leBytes64 x22 ++ leBytes32 w23 ++ [b15] ∧
    b01 ++ [b2] ++ leBytes64 x22 = leBytes64 wCap ++ (leBytes64 wPtr).take 3 ∧
    (x22 >>> 40) ||| ((w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)) <<< 24) = wPtr := by
  have hb : ∀ (a b : BitVec 8), (∀ i (hi : i < 8), a[i] = b[i]) → a = b :=
    fun _ _ h => BitVec.eq_of_getElem_eq h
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

private theorem b20_unpack_tight_nil (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    RustVecU8TightOwn block p [] ⊢
      ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64 := by
  unfold RustVecU8TightOwn ClonedVecParts
  refine AtomSep.sepExists_elim fun buf => ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, h0⟩ => ?_
  simp only [List.length_nil, ↓reduceIte, h0 rfl]
  refine Entails.trans (Q := ⌜0 < 2 ^ 63 ∧ 1#64 ≠ 0#64 ∧ (1#64).toNat + 0 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm) ?_
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  sep_cancel

private theorem b20_unpack_tight_nz (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hnz : bs.length ≠ 0) :
    RustVecU8TightOwn block p bs ⊢
      ∃ₛ sBuf : BitVec 64, ⌜sBuf ≠ 0#64 ∧ sBuf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (p + 8#64) .full sBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo sBuf .full bs ∗ block sBuf bs.length := by
  unfold RustVecU8TightOwn ClonedVecParts
  refine AtomSep.sepExists_elim fun sBuf => ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _⟩ => ?_
  simp only [hnz, ↓reduceIte]
  refine Entails.trans (Q := ⌜bs.length < 2 ^ 63 ∧ sBuf ≠ 0#64 ∧ sBuf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hsNe, hsBnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ sBuf)
  exact pure_sepConj_intro_left ⟨hsNe, hsBnd⟩ (by sep_cancel)

private theorem demote_chainKeyAt (p : BitVec 64) (ck : ChainKey) :
    (ptsTo p .full (keyToBytes32 ck.key) ∗ ptsToU32 (p + 32#64) .full ck.index) ⊢
      |==> ptsToUninit p 36 := by
  have h1 : ptsTo p .full (keyToBytes32 ck.key) ⊢ |==> ptsToUninit p 32 := by
    have hlen : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    exact hlen ▸ ptsTo_uninit_of_full p (keyToBytes32 ck.key)
  have h2 : ptsToU32 (p + 32#64) .full ck.index ⊢ |==> ptsToUninit (p + 32#64) 4 :=
    ptsTo_uninit_of_full (p + 32#64) (leBytes32 ck.index)
  refine Entails.trans (bupd_pair h1 h2) (bupd_mono ?_)
  rw [show (36 : Nat) = 32 + 4 from rfl, ptsToUninit_add (by decide +kernel)]
  exact Entails.rfl

private theorem ofNat64_beq_zero_false {n : Nat} (hnz : n ≠ 0) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have ht := congrArg BitVec.toNat h
  rw [ofNat64_toNat hlt] at ht
  simp at ht
  exact hnz ht

/-! ## 2. ProofLib V5 `MidProg`, External Callee Environment, & Linking -/

private def b20SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  | 1 => pl.atomAddr bug20MkCloneRefId
  | 99 => pl.atomAddr bug20ConsumeMkAtom.id
  | s =>
    match bug20ConsumeMk_hints.callees.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match bug20ConsumeMk_hints.syms.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
        match bug20ConsumeMk_hints.dataRefs.find? (·.sym == s) with
        | some d => pl.resolveTarget d.target d.addend
        | none => 0#64

private def b20StackOf (stackRem : Nat) : SymId → Nat
  | 99 => 432 + stackRem
  | _ => stackRem

private def b20MidFn : MidFn :=
  { cc := 0
    fn := bug20ConsumeMk_l2
    abPred := FrameChunksAbLayout bug20ConsumeMk_hints.frameSize bug20ConsumeMk_hints.chunks }

private def b20Prog : MidProg :=
  MidProg.add MidProg.empty 99 b20MidFn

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

private def mkClonePre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat) :
    List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = p.1 ∧ x1 = p.2.1 ∧ p.1.toNat + 104 ≤ 2 ^ 64 ∧
        ProtoMessageKeyCloneBounded p.2.2.1 ∧
        mkCost mallocPhysCost p.2.2.1 ≤ p.2.2.2.1 ∧
        mkCost mallocSlotsCost p.2.2.1 ≤ p.2.2.2.2⌝ ∗
      ptsToUninit p.1 104 ∗ ProtoMessageKeyOwn block p.2.1 .full p.2.2.1 ∗
      heap p.2.2.2.1 p.2.2.2.2
  | _ => ⌜False⌝

private def mkClonePost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ProtoMessageKeyTightOwn block p.1 p.2.2.1 ∗
    ProtoMessageKeyOwn block p.2.1 .full p.2.2.1 ∗
    heap (p.2.2.2.1 - mkCost mallocPhysCost p.2.2.1)
      (p.2.2.2.2 - mkCost mallocSlotsCost p.2.2.1)

private def b20Ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (b20SymAddr pl) bug20ConsumeMk_ccTable
    |>.withCallFam 1 2 (fun (p : BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat) =>
      mkV4GprSpec 2 2 1 (mkClonePre m.Heap m.Block p) (mkClonePost m.Heap m.Block p)))
    |>.withCallFam 0 1 (fun (x : BitVec 64 × List ReceiverChain) =>
      mkV4GprSpec 1 3 2 (findRecvPre m.Block theirEkPtr dqEk theirEk x.1 x.2)
        (findRecvPost m.Block theirEkPtr dqEk theirEk x.1 x.2)))

private theorem b20Ext_calls_find {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (bufPtr : BitVec 64) (rcs : List ReceiverChain) :
    (b20Ext m theirEkPtr dqEk theirEk).calls 0 1
      (mkV4GprSpec 1 3 2 (findRecvPre m.Block theirEkPtr dqEk theirEk bufPtr rcs)
        (findRecvPost m.Block theirEkPtr dqEk theirEk bufPtr rcs)) :=
  Arm64EnvCtx.withCallFam_self _ 0 1 _ (bufPtr, rcs)

private theorem b20Ext_calls_clone {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey)
    (dstPtr srcPtr : BitVec 64) (mk : ProtoMessageKeyData) (pa sa : Nat) :
    (b20Ext m theirEkPtr dqEk theirEk).calls 1 2
      (mkV4GprSpec 2 2 1 (mkClonePre m.Heap m.Block (dstPtr, srcPtr, mk, pa, sa))
        (mkClonePost m.Heap m.Block (dstPtr, srcPtr, mk, pa, sa))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 1 2 _ (dstPtr, srcPtr, mk, pa, sa))

private theorem b20_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (stackRem : Nat)
    (hst_find : 384 ≤ stackRem) (hst_clone : 112 + m.mallocStackNeed ≤ stackRem)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hclone : ∀ dstPtr srcPtr dq mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa m.mallocStackNeed)) :
    Arm64ExtSound onExit ctx (b20Ext m theirEkPtr dqEk theirEk) (b20StackOf stackRem) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (b20SymAddr pl) bug20ConsumeMk_ccTable) (b20StackOf stackRem) .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat)
    (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p => bug20MkCloneSpec m.Heap m.Block m.Block p.1 p.2.1 .full p.2.2.1
      p.2.2.2.1 p.2.2.2.2 m.mallocStackNeed)
    (preFn := fun p => mkClonePre m.Heap m.Block p)
    (postFn := fun p => mkClonePost m.Heap m.Block p)
    h0 rfl (fun _ => hst_clone) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hclone p.1 p.2.1 .full p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × List ReceiverChain)
    (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 2)
    (abiSpec := fun x => findReceiverChainIndexSpec m.Block x.1 theirEkPtr .full dqEk x.2 theirEk)
    (preFn := fun x => findRecvPre m.Block theirEkPtr dqEk theirEk x.1 x.2)
    (postFn := fun x => findRecvPost m.Block theirEkPtr dqEk theirEk x.1 x.2)
    h1 rfl (fun _ => hst_find) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hfind x.1 theirEkPtr .full dqEk x.2 theirEk)

private theorem b20_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (stackRem : Nat)
    (hst_find : 384 ≤ stackRem) (hst_clone : 112 + m.mallocStackNeed ≤ stackRem)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ConsumeMkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ConsumeMkAtom.id off = none)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hclone : ∀ dstPtr srcPtr dq mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa m.mallocStackNeed)) :
    Arm64ProgLinked onExit ctx b20Prog (b20Ext m theirEkPtr dqEk theirEk)
      (b20StackOf stackRem) .sysv := by
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded bug20ConsumeMkAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hnoVen)
  have hExt := b20_ext_sound m theirEkPtr dqEk theirEk stackRem hst_find hst_clone hfind hclone
  refine (arm64ProgLinked_empty hExt).add (sym := 99) (mf := b20MidFn) (cc := bug20ConsumeMk_cc) rfl ?_
  intro envCtx hSym _ _ hEnv
  refine bug20ConsumeMk_lowerSoundWith onExit pl ctx envCtx stackRem
    (fun d => b20StackOf stackRem d.sym) hcode hven ?_ ?_ ?_ ?_
  · intro d hd
    simp only [bug20ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.le_refl _
  · intro desc calleeCc sig spec hmem hCc hSig hCall
    have hTarget : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
        pl.resolveTarget desc.target desc.addend = b20SymAddr pl desc.sym := by
      simp only [bug20ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, rfl, ?_⟩ <;>
        first
        | rfl
        | (simp [b20SymAddr, LinkPlacement.resolveTarget, BitVec.add_zero])
    refine ⟨hTarget.2.1, ?_⟩
    rw [hTarget.2.2]
    rw [hTarget.1] at hSig
    exact hEnv desc.sym desc.ccId calleeCc sig spec hCc hSig hCall
  · intro desc hmem
    rw [hSym]
    simp only [bug20ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro desc hmem
    rw [hSym]
    simp only [bug20ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (BitVec.add_zero _).trans rfl

private def b20BlkCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := b20Prog
    ext := b20Ext m theirEkPtr dqEk theirEk
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := bug20ConsumeMk_l2
    ab := ab
    post := post
    tailPost := post }

private def b20Post {ab : AllocaId → BitVec 64} (k : List Val → SepProp) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic bug20ConsumeMk_l2.allocas ab ∗ k rets)

/-! ## 3. Post-Clone Tail (`blk 6 → 7 → 9 → 11 → 14 → 15 → 59`) -/

private theorem leBytes64_bvInsertBits_32 (lo hi : BitVec 32) :
    leBytes64 (ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64)) =
      leBytes32 lo ++ leBytes32 hi := by
  have heq : ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64) =
      lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32) := by
    unfold ProofLib.V4.bvInsertBits; bv_solve
  rw [heq, b20_leBytes64_or_u32_shl32]

private theorem alloca_split_b14_lo (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 4 ∗
       ptsToUninit (p + 28#64) 4 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [show (48 : Nat) = 16 + (8 + (4 + (4 + (8 + 8)))) from rfl]
  repeat (rw [sp _ _ _ (by decide +kernel)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem alloca_split_b14_hi (p : BitVec 64) :
    ptsToUninit (p + 128#64) 80 =
      (ptsToUninit (p + 128#64) 48 ∗ ptsToUninit (p + 176#64) 7 ∗ ptsToUninit (p + 183#64) 1 ∗
       ptsToUninit (p + 184#64) 8 ∗ ptsToUninit (p + 192#64) 1 ∗ ptsToUninit (p + 193#64) 7 ∗
       ptsToUninit (p + 200#64) 2 ∗ ptsToUninit (p + 202#64) 1 ∗ ptsToUninit (p + 203#64) 5) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  rw [show (80 : Nat) = 48 + (7 + (1 + (8 + (1 + (7 + (2 + (1 + 5))))))) from rfl]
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

private theorem b20_sret_tail_b14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr sretPtr sBuf : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey)
    (v0 x22 w23 b15 : BitVec 64) (k : MessageKeyGenerator)
    (ab : AllocaId → BitVec 64) (postK : List Val → SepProp) (R_ab R : SepProp)
    (hsPtr_eq : (x22 >>> 40) ||| ((w23 ||| (b15 <<< 32)) <<< 24) = sBuf)
    (hkSeedNz : k.seed.length ≠ 0) (hkSeed63 : k.seed.length < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + k.seed.length ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hfg_ab : R_ab ⊢ |==> (ptsToUninit (ab 0 + 48#64) 80 ∗ ptsToUninit (ab 0 + 216#64) 120))
    (hret : ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗ R ⊢ |==> postK []) :
    (ptsToUninit (ab 0) 48 ∗
      ptsToUninit (ab 0 + 128#64) 80 ∗
      ptsTo (ab 0 + 208#64) .full (leBytes64 (BitVec.ofNat 64 k.seed.length)) ∗
      R_ab ∗
      ptsToUninit sretPtr 0x58 ∗
      ptsTo sBuf .full k.seed ∗ m.Block sBuf k.seed.length ∗ R) ⊢
    (b20BlkCtx m theirEkPtr dqEk theirEk ab (b20Post (ab := ab) postK)).wpBlk 14
      [.int .w64 v0, .int .w64 (x22 >>> 40),
       .int .w64 (BitVec.ofNat 64 k.seed.length >>> 24),
       .int .w64 (w23 ||| (b15 <<< 32)),
       .int .w64 sretPtr, .int .w64 (ab 0 + 336#64), .int .w64 1#64,
       .int .w64 (BitVec.ofNat 64 k.seed.length <<< 40),
       .int .w64 (k.counter.zeroExtend 64), .int .w64 b15] := by
  dsimp only [MidBlockCtx.wpBlk, b20BlkCtx]
  rw [alloca_split_b14_lo (ab 0), alloca_split_b14_hi (ab 0), sret_split_found sretPtr]
  prog_enter
  prog_pure_n 3
  prog_materialize (ab 0 + 16#64); intro g16 hg16
  prog_materialize (ab 0 + 24#64); intro g24 hg24
  prog_materialize (ab 0 + 28#64); intro g28 hg28
  prog_materialize (ab 0 + 32#64); intro g32 hg32
  prog_materialize (ab 0 + 40#64); intro g40 hg40
  prog_materialize (ab 0 + 176#64); intro g176 hg176
  prog_materialize (ab 0 + 184#64); intro g184 hg184
  prog_materialize (ab 0 + 192#64); intro g192 hg192
  prog_materialize (ab 0 + 200#64); intro g200 hg200
  prog_materialize (ab 0 + 202#64); intro g202 hg202
  prog_materialize (sretPtr + 72#64); intro g72 hg72
  obtain ⟨b192, hb192⟩ := eq_singleton hg192
  obtain ⟨b202, hb202⟩ := eq_singleton hg202
  rw [eq_leBytes64 hg16, eq_leBytes32 hg24, eq_leBytes32 hg28, eq_leBytes64 hg32,
      eq_leBytes64 hg40, eq_leBytes64 hg184, hb192, eq_leBytes16 hg200, hb202]
  prog_steps_block
  have hg176_43 : ptsTo (ab 0 + 176#64) .full g176 =
      (ptsTo (ab 0 + 176#64) .full (leBytes32 (word32OfBytesLE (g176.take 4) 0)) ∗
       ptsTo (ab 0 + 180#64) .full (g176.drop 4)) := by
    have ha := ptsTo_append (addr := ab 0 + 176#64) (dq := .full)
      (bs1 := g176.take 4) (bs2 := g176.drop 4) (by simp [hg176])
    simp only [List.take_append_drop, List.length_take, hg176,
      show min 4 7 = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [← eq_leBytes32 (show (g176.take 4).length = 4 by simp [hg176])]; exact ha
  have hg176_34 : ptsTo (ab 0 + 176#64) .full g176 =
      (ptsTo (ab 0 + 176#64) .full (g176.take 3) ∗
       ptsTo (ab 0 + 179#64) .full (leBytes32 (word32OfBytesLE (g176.drop 3) 0))) := by
    have ha := ptsTo_append (addr := ab 0 + 176#64) (dq := .full)
      (bs1 := g176.take 3) (bs2 := g176.drop 3) (by simp [hg176])
    simp only [List.take_append_drop, List.length_take, hg176,
      show min 3 7 = 3 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [← eq_leBytes32 (show (g176.drop 3).length = 4 by simp [hg176])]; exact ha
  rw [hg176_43]
  prog_enter
  prog_steps_block
  refine Entails.trans (by
    sep_rw [Entails.of_eq hg176_43.symm, Entails.of_eq hg176_34]; exact Entails.rfl) ?_
  prog_steps_block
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
    sep_rw [Entails.of_eq (hs68_sp (leBytes32 (word32OfBytesLE (g176.take 4) 0))
      (AtomSep.Pure.leBytes32_length _))]; exact Entails.rfl) ?_
  prog_steps_block
  prog_enter
  prog_steps_block
  dsimp only [b20Post]
  simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]
  have hs0_sp :
      ptsTo sretPtr .full (leBytes64 (ProofLib.V4.bvInsertBits 32 32 1#64 (BitVec.zeroExtend 64 (word32OfBytesLE g24 0)))) =
      (ptsTo sretPtr .full (leBytes32 1#32) ∗ ptsTo (sretPtr + 4#64) .full (leBytes32 (word32OfBytesLE g24 0))) := by
    have h1 := leBytes64_bvInsertBits_32 1#32 (word32OfBytesLE g24 0)
    rw [show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl] at h1
    rw [h1]; exact ptsTo_append (by simp)
  have hs32_sp :
      ptsTo (sretPtr + 32#64) .full
        (leBytes64 (ProofLib.V4.bvInsertBits 32 32 (k.counter.zeroExtend 64) ((word32OfBytesLE g28 0).zeroExtend 64))) =
      (ptsTo (sretPtr + 32#64) .full (leBytes32 k.counter) ∗
       ptsTo (sretPtr + 36#64) .full (leBytes32 (word32OfBytesLE g28 0))) := by
    rw [leBytes64_bvInsertBits_32]
    have ha := ptsTo_append (addr := sretPtr + 32#64) (dq := .full)
      (bs1 := leBytes32 k.counter) (bs2 := leBytes32 (word32OfBytesLE g28 0)) (by simp)
    simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd] at ha
    exact ha
  have hlen_recomb :
      (ptsTo (sretPtr + 24#64) .full (leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40))) ∗
       ptsTo (sretPtr + 26#64) .full [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40) >>> 16)] ∗
       ptsTo (sretPtr + 27#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.ofNat 64 k.seed.length >>> 24))) ∗
       ptsTo (sretPtr + 31#64) .full [BitVec.truncate 8 ((BitVec.ofNat 64 k.seed.length >>> 24) >>> 32)]) =
      ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 k.seed.length) := by
    have a1 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40)))
      (bs2 := [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40) >>> 16)]) (by simp)
    have a2 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40) >>> 16)])
      (bs2 := leBytes32 (BitVec.truncate 32 (BitVec.ofNat 64 k.seed.length >>> 24))) (by simp)
    have a3 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40)) ++
        [BitVec.truncate 8 (BitVec.truncate 32 ((BitVec.ofNat 64 k.seed.length <<< 40) >>> 40) >>> 16)] ++
        leBytes32 (BitVec.truncate 32 (BitVec.ofNat 64 k.seed.length >>> 24)))
      (bs2 := [BitVec.truncate 8 ((BitVec.ofNat 64 k.seed.length >>> 24) >>> 32)]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
      List.length_singleton, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3
    rw [← sepConj_assoc, ← a1, ← sepConj_assoc, ← a2, ← a3]
    exact congrArg (ptsTo (sretPtr + 24#64) .full) (b20_reassemble_seed_len_bytes (BitVec.ofNat 64 k.seed.length))
  have hsret24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  rw [hsPtr_eq]
  have hpack_t52_ent :
      (ptsTo (sretPtr + 36#64) .full (leBytes32 (word32OfBytesLE g28 0)) ∗
       ptsTo (sretPtr + 40#64) .full (leBytes16 (word16OfBytesLE g200 0)) ∗
       ptsTo (sretPtr + 42#64) .full [b202] ∗
       ptsTo (sretPtr + 43#64) .full (leBytes64 (word64OfBytesLE g32 0)) ∗
       ptsTo (sretPtr + 51#64) .full (leBytes64 (word64OfBytesLE g40 0)) ∗
       ptsTo (sretPtr + 59#64) .full (leBytes64 (word64OfBytesLE g184 0)) ∗
       ptsTo (sretPtr + 67#64) .full [b192] ∗
       ptsTo (sretPtr + 68#64) .full ((leBytes32 (word32OfBytesLE (g176.take 4) 0)).take 3) ∗
       ptsTo (sretPtr + 71#64) .full (leBytes32 (word32OfBytesLE (g176.drop 3) 0)) ∗
       ptsTo (sretPtr + 75#64) .full (leBytes64 (word64OfBytesLE g16 0)) ∗
       ptsTo (sretPtr + 83#64) .full [BitVec.truncate 8 b15] ∗
       ptsTo (sretPtr + 84#64) .full (leBytes32 (BitVec.truncate 32 v0))) ⊢
      ∃ₛ tail52 : List (BitVec 8), ⌜tail52.length = 52⌝ ∗ ptsTo (sretPtr + 0x24#64) .full tail52 := by
    obtain ⟨tail52, htail52, hEq⟩ := pack_sret_tail52 sretPtr
      (leBytes32 (word32OfBytesLE g28 0)) (leBytes16 (word16OfBytesLE g200 0)) [b202]
      (leBytes64 (word64OfBytesLE g32 0)) (leBytes64 (word64OfBytesLE g40 0))
      (leBytes64 (word64OfBytesLE g184 0)) [b192]
      ((leBytes32 (word32OfBytesLE (g176.take 4) 0)).take 3)
      (leBytes32 (word32OfBytesLE (g176.drop 3) 0)) (leBytes64 (word64OfBytesLE g16 0))
      [BitVec.truncate 8 b15] (leBytes32 (BitVec.truncate 32 v0))
      (AtomSep.Pure.leBytes32_length _) (AtomSep.Pure.leBytes16_length _) rfl
      (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
      (AtomSep.Pure.leBytes64_length _) rfl (by simp) (AtomSep.Pure.leBytes32_length _)
      (AtomSep.Pure.leBytes64_length _) rfl (AtomSep.Pure.leBytes32_length _)
    rw [hEq]
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    exact pure_sepConj_intro_left htail52 Entails.rfl
  refine Entails.trans (by
    sep_rw [Entails.of_eq hs0_sp, Entails.of_eq hs32_sp, Entails.of_eq hlen_recomb, hpack_t52_ent]
    exact Entails.rfl) ?_
  refine Entails.trans (Q := (∃ₛ tail52 : List (BitVec 8), ⌜tail52.length = 52⌝ ∗ ptsTo (sretPtr + 0x24#64) .full tail52) ∗ _)
    (by sep_perm) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun tail52 => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun htail52 => ?_
  have hpack_ok :
      (ptsTo sretPtr .full (leBytes32 1#32) ∗
       ptsTo (sretPtr + 4#64) .full (leBytes32 (word32OfBytesLE g24 0)) ∗
       ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 k.seed.length)) ∗
       ptsTo (sretPtr + 16#64) .full (leBytes64 sBuf) ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 k.seed.length) ∗
       ptsTo sBuf .full k.seed ∗ m.Block sBuf k.seed.length ∗
       ptsTo (sretPtr + 32#64) .full (leBytes32 k.counter) ∗
       ptsTo (sretPtr + 0x24#64) .full tail52) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) := by
    dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn, RustVecU8Own, ptsToU32, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (word32OfBytesLE g24 0)))
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, AtomSep.Pure.leBytes32_length _, htail52⟩, emp_sepConj]
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ k.seed.length)
    refine Entails.trans ?_ (sepExists_intro _ sBuf)
    simp only [hkSeedNz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero,
      BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hsret24, Nat.le_refl _, hkSeed63, hsNe, hsBnd⟩ (by sep_cancel)
  refine Entails.trans
    (Q := ((|==> postK []) ∗ (|==> (ptsToUninit (ab 0 + 48#64) 80 ∗ ptsToUninit (ab 0 + 216#64) 120))) ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE g16 0)) ∗
      ptsTo (ab 0 + 24#64) .full (leBytes32 (word32OfBytesLE g24 0)) ∗
      ptsTo (ab 0 + 28#64) .full (leBytes32 (word32OfBytesLE g28 0)) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE g32 0)) ∗
      ptsTo (ab 0 + 40#64) .full (leBytes64 (word64OfBytesLE g40 0)) ∗
      ptsToUninit (ab 0 + 128#64) 48 ∗
      ptsTo (ab 0 + 176#64) .full (g176.take 3) ∗
      ptsTo (ab 0 + 179#64) .full (leBytes32 (word32OfBytesLE (g176.drop 3) 0)) ∗
      ptsToUninit (ab 0 + 183#64) 1 ∗ ptsTo (ab 0 + 184#64) .full (leBytes64 (word64OfBytesLE g184 0)) ∗
      ptsTo (ab 0 + 192#64) .full [b192] ∗ ptsToUninit (ab 0 + 193#64) 7 ∗
      ptsTo (ab 0 + 200#64) .full (leBytes16 (word16OfBytesLE g200 0)) ∗
      ptsTo (ab 0 + 202#64) .full [b202] ∗ ptsToUninit (ab 0 + 203#64) 5 ∗
      ptsTo (ab 0 + 208#64) .full (leBytes64 (BitVec.ofNat 64 k.seed.length)))
    ?_ (Entails.trans (sepConj_mono_left _ (bupd_sepConj _ _))
      (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _)))))
  · sep_rw [hpack_ok]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left _ (sepConj_mono hret hfg_ab))
  · have hfg176 : (ptsTo (ab 0 + 176#64) .full (g176.take 3) ∗
        ptsTo (ab 0 + 179#64) .full (leBytes32 (word32OfBytesLE (g176.drop 3) 0))) ⊢
        |==> ptsToUninit (ab 0 + 176#64) 7 := by
      rw [← hg176_34]; exact hg176 ▸ ptsTo_uninit_of_full (ab 0 + 176#64) g176
    have hfg192 : ptsTo (ab 0 + 192#64) .full [b192] ⊢ |==> ptsToUninit (ab 0 + 192#64) 1 :=
      ptsTo_uninit_of_full (ab 0 + 192#64) [b192]
    have hfg202 : ptsTo (ab 0 + 202#64) .full [b202] ⊢ |==> ptsToUninit (ab 0 + 202#64) 1 :=
      ptsTo_uninit_of_full (ab 0 + 202#64) [b202]
    refine Entails.trans
      (Q := (|==> (ptsToUninit (ab 0 + 176#64) 7 ∗ ptsToUninit (ab 0 + 192#64) 1 ∗ ptsToUninit (ab 0 + 202#64) 1)) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono_left _ (bupd_pair hfg176 (bupd_pair hfg192 hfg202))))
      (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))))
    prog_reclaim

private theorem b20_clone_to_b14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (theirEkPtr sretPtr mkBufPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (k : MessageKeyGenerator)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (postK : List Val → SepProp) (R_ab R : SepProp)
    (hab0_bd : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret88 : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hkSeedNz : k.seed.length ≠ 0) (hkSeed63 : k.seed.length < 2 ^ 63)
    (hkSeedMax : k.seed.length ≤ MAX_MALLOC_REQ)
    (hmkPhys : mkCost mallocPhysCost (ProtoMessageKeyData.ofGenerator k) ≤ physAvail)
    (hmkSlots : mkCost mallocSlotsCost (ProtoMessageKeyData.ofGenerator k) ≤ slotsAvail)
    (hfg_ab : R_ab ⊢ |==> ptsToUninit (ab 0 + 56#64) 56)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗
        ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) ∗
        m.Heap (physAvail - mkCost mallocPhysCost (ProtoMessageKeyData.ofGenerator k))
          (slotsAvail - mkCost mallocSlotsCost (ProtoMessageKeyData.ofGenerator k)) ∗
        R ⊢ |==> postK []) :
    (ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) ∗
      ptsToUninit sretPtr 0x58 ∗
      ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 80 ∗
      ptsToUninit (ab 0 + 208#64) 104 ∗ ptsToUninit (ab 0 + 312#64) 24 ∗
      m.Heap physAvail slotsAvail ∗ R_ab ∗ R) ⊢
    (b20BlkCtx m theirEkPtr dqEk theirEk ab (b20Post (ab := ab) postK)).wpBlk 6
      [.int .w64 mkBufPtr, .int .w64 sretPtr, .int .w64 (ab 0 + 208#64), .int .w64 (ab 0 + 336#64)] := by
  dsimp only [MidBlockCtx.wpBlk, b20BlkCtx]
  set pmk := ProtoMessageKeyData.ofGenerator k
  prog_enter
  prog_steps_block
  prog_ext_call! (b20Ext_calls_clone m theirEkPtr dqEk theirEk (ab 0 + 208#64) mkBufPtr pmk physAvail slotsAvail) => _clRet
  · exact ⟨rfl, rfl, by bv_omega,
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hkSeedMax⟩, hmkPhys, hmkSlots⟩
  refine Entails.trans (Q := ProtoMessageKeyTightOwn m.Block (ab 0 + 208#64) pmk ∗ _) (by sep_perm) ?_
  unfold ProtoMessageKeyTightOwn
  dsimp only [pmk, ProtoMessageKeyData.ofGenerator]
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun clPad => ?_
  rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_hclBd, hclPadLen⟩ => ?_
  refine Entails.trans (by
    sep_rw [b20_unpack_tight_nil m.Block (ab 0 + 208#64),
      b20_unpack_tight_nil m.Block (ab 0 + 208#64 + 24#64),
      b20_unpack_tight_nil m.Block (ab 0 + 208#64 + 48#64),
      b20_unpack_tight_nz m.Block (ab 0 + 208#64 + 72#64) k.seed hkSeedNz]
    exact Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sBuf => ?_
  rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hsNe, hsBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  set wCap := BitVec.ofNat 64 k.seed.length
  have hpair_s := ptsToU64_pair_eq (ab 0 + 280#64) wCap sBuf
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_s
  rw [← leBytes128_pair64 wCap sBuf] at hpair_s
  refine Entails.trans (by sep_rw [Entails.of_eq hpair_s]; exact Entails.rfl) ?_
  prog_steps_block
  rw [ofNat64_beq_zero_false hkSeedNz (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hq_sp, hq_11, hq_ptr⟩ := b20_split_q16_3shift wCap sBuf
  have hab112_sp :
      ptsTo (ab 0 + 112#64) .full
        (leBytes128 (word128OfBytesLE (leBytes64 wCap ++ leBytes64 sBuf) 0)) =
      (ptsTo (ab 0 + 112#64) .full (leBytes16 (wCap.truncate 16)) ∗
       ptsTo (ab 0 + 114#64) .full [wCap.extractLsb' 16 8] ∗
       ptsTo (ab 0 + 115#64) .full (leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) ∗
       ptsTo (ab 0 + 123#64) .full (leBytes32 ((sBuf >>> 24).truncate 32)) ∗
       ptsTo (ab 0 + 127#64) .full [sBuf.extractLsb' 56 8]) := by
    rw [leBytes128_pair64, hq_sp]
    have a1 := ptsTo_append (addr := ab 0 + 112#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8] ++
        leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40)) ++
        leBytes32 ((sBuf >>> 24).truncate 32))
      (bs2 := [sBuf.extractLsb' 56 8]) (by simp)
    have a2 := ptsTo_append (addr := ab 0 + 112#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8] ++
        leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40)))
      (bs2 := leBytes32 ((sBuf >>> 24).truncate 32)) (by simp)
    have a3 := ptsTo_append (addr := ab 0 + 112#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8])
      (bs2 := leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) (by simp)
    have a4 := ptsTo_append (addr := ab 0 + 112#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16))
      (bs2 := [wCap.extractLsb' 16 8]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes64_length,
      AtomSep.Pure.leBytes32_length, List.length_singleton, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3 a4
    rw [a1, a2, a3, a4]; sep_perm
  have hab208_sp :
      (ptsToU64 (ab 0 + 208#64) .full 0#64 ∗ ptsToU64 (ab 0 + 216#64) .full 1#64) =
      (ptsTo (ab 0 + 208#64) .full (leBytes16 0#16) ∗
       ptsTo (ab 0 + 210#64) .full [0#8] ∗
       ptsTo (ab 0 + 211#64) .full (leBytes64 (1#64 <<< 40)) ∗
       ptsTo (ab 0 + 219#64) .full [0#8, 0#8, 0#8, 0#8, 0#8]) := by
    dsimp only [ptsToU64]
    have hjoin := (ptsTo_append (addr := ab 0 + 208#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by simp)).symm
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    rw [hjoin]
    have hbs : leBytes64 0#64 ++ leBytes64 1#64 =
        leBytes16 0#16 ++ [0#8] ++ leBytes64 (1#64 <<< 40) ++ [0#8, 0#8, 0#8, 0#8, 0#8] := by
      decide +kernel
    conv_lhs => rw [hbs]
    repeat (rw [ptsTo_append (by decide +kernel)])
    have hl1 : (leBytes16 0#16).length = 2 := by decide +kernel
    have hl2 : (leBytes16 0#16 ++ [0#8]).length = 3 := by decide +kernel
    have hl3 : (leBytes16 0#16 ++ [0#8] ++ leBytes64 (1#64 <<< 40)).length = 11 := by
      decide +kernel
    rw [hl1, hl2, hl3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  simp only [Val.encodeLE]
  refine Entails.trans (by sep_rw [Entails.of_eq hab112_sp, Entails.of_eq hab208_sp]; exact Entails.rfl) ?_
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  simp only [Val.encodeLE]
  have hab208_recomb :
      (ptsTo (ab 0 + 208#64) .full (leBytes16 (wCap.truncate 16)) ∗
       ptsTo (ab 0 + 210#64) .full [wCap.extractLsb' 16 8] ∗
       ptsTo (ab 0 + 211#64) .full (leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40)))) =
      (ptsTo (ab 0 + 208#64) .full (leBytes64 wCap) ∗
       ptsTo (ab 0 + 216#64) .full ((leBytes64 sBuf).take 3)) := by
    have a1 := ptsTo_append (addr := ab 0 + 208#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16)) (bs2 := [wCap.extractLsb' 16 8]) (by simp)
    have a2 := ptsTo_append (addr := ab 0 + 208#64) (dq := .full)
      (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8])
      (bs2 := leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) (by simp)
    have a3 := ptsTo_append (addr := ab 0 + 208#64) (dq := .full)
      (bs1 := leBytes64 wCap) (bs2 := (leBytes64 sBuf).take 3) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes64_length,
      List.length_singleton, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3
    rw [← sepConj_assoc, ← a1, ← a2, hq_11, a3]
  refine Entails.trans (by sep_rw [Entails.of_eq hab208_recomb]; exact Entails.rfl) ?_
  have hfg_b14 :
      (ptsTo (ab 0 + 48#64) .full (leBytes64 1#64) ∗ R_ab ∗
       ptsTo (ab 0 + 112#64) .full (leBytes16 (wCap.truncate 16)) ∗
       ptsTo (ab 0 + 114#64) .full [wCap.extractLsb' 16 8] ∗
       ptsTo (ab 0 + 115#64) .full (leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) ∗
       ptsTo (ab 0 + 123#64) .full (leBytes32 ((sBuf >>> 24).truncate 32)) ∗
       ptsTo (ab 0 + 127#64) .full [sBuf.extractLsb' 56 8] ∗
       ptsTo (ab 0 + 216#64) .full ((leBytes64 sBuf).take 3) ∗
       ptsTo (ab 0 + 219#64) .full [0#8, 0#8, 0#8, 0#8, 0#8] ∗
       ptsToU64 (ab 0 + 224#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 232#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 240#64) .full 1#64 ∗
       ptsToU64 (ab 0 + 248#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 256#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 264#64) .full 1#64 ∗
       ptsToU64 (ab 0 + 272#64) .full 0#64 ∗
       ptsTo (ab 0 + 280#64) .full (leBytes128 (word128OfBytesLE (leBytes64 wCap ++ leBytes64 sBuf) 0)) ∗
       ptsToU64 (ab 0 + 296#64) .full wCap ∗
       ptsToU32 (ab 0 + 304#64) .full k.counter ∗
       ptsTo (ab 0 + 308#64) .full clPad ∗
       ptsToUninit (ab 0 + 312#64) 24) ⊢
      |==> (ptsToUninit (ab 0 + 48#64) 80 ∗ ptsToUninit (ab 0 + 216#64) 120) := by
    have fg : ∀ (q : BitVec 64) (bs : List (BitVec 8)) (n : Nat), bs.length = n →
        ptsTo q .full bs ⊢ |==> ptsToUninit q n := fun q bs n h => h ▸ ptsTo_uninit_of_full q bs
    have f48 := fg (ab 0 + 48#64) (leBytes64 1#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f112 := fg (ab 0 + 112#64) (leBytes16 (wCap.truncate 16)) 2 (AtomSep.Pure.leBytes16_length _)
    have f114 := fg (ab 0 + 114#64) [wCap.extractLsb' 16 8] 1 rfl
    have f115 := fg (ab 0 + 115#64) (leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) 8 (AtomSep.Pure.leBytes64_length _)
    have f123 := fg (ab 0 + 123#64) (leBytes32 ((sBuf >>> 24).truncate 32)) 4 (AtomSep.Pure.leBytes32_length _)
    have f127 := fg (ab 0 + 127#64) [sBuf.extractLsb' 56 8] 1 rfl
    have f216 := fg (ab 0 + 216#64) ((leBytes64 sBuf).take 3) 3 (by simp)
    have f219 := fg (ab 0 + 219#64) [0#8, 0#8, 0#8, 0#8, 0#8] 5 rfl
    have f224 := fg (ab 0 + 224#64) (leBytes64 0#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f232 := fg (ab 0 + 232#64) (leBytes64 0#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f240 := fg (ab 0 + 240#64) (leBytes64 1#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f248 := fg (ab 0 + 248#64) (leBytes64 0#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f256 := fg (ab 0 + 256#64) (leBytes64 0#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f264 := fg (ab 0 + 264#64) (leBytes64 1#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f272 := fg (ab 0 + 272#64) (leBytes64 0#64) 8 (AtomSep.Pure.leBytes64_length _)
    have f280 := fg (ab 0 + 280#64) (leBytes128 (word128OfBytesLE (leBytes64 wCap ++ leBytes64 sBuf) 0)) 16 (AtomSep.Pure.leBytes128_length _)
    have f296 := fg (ab 0 + 296#64) (leBytes64 wCap) 8 (AtomSep.Pure.leBytes64_length _)
    have f304 := fg (ab 0 + 304#64) (leBytes32 k.counter) 4 (AtomSep.Pure.leBytes32_length _)
    have f308 := fg (ab 0 + 308#64) clPad 4 hclPadLen
    refine Entails.trans (bupd_pair f48 (bupd_pair hfg_ab (bupd_pair f112 (bupd_pair f114
      (bupd_pair f115 (bupd_pair f123 (bupd_pair f127 (bupd_pair f216 (bupd_pair f219
      (bupd_pair f224 (bupd_pair f232 (bupd_pair f240 (bupd_pair f248 (bupd_pair f256
      (bupd_pair f264 (bupd_pair f272 (bupd_pair f280 (bupd_pair f296 (bupd_pair f304
      (bupd_pair f308 (bupd_intro _))))))))))))))))))))) (bupd_mono ?_)
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun _ _ _ h => ptsToUninit_add h
    have h80 : ptsToUninit (ab 0 + 48#64) 80 =
        (ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 56 ∗
         ptsToUninit (ab 0 + 112#64) 2 ∗ ptsToUninit (ab 0 + 114#64) 1 ∗
         ptsToUninit (ab 0 + 115#64) 8 ∗ ptsToUninit (ab 0 + 123#64) 4 ∗
         ptsToUninit (ab 0 + 127#64) 1) := by
      rw [show (80 : Nat) = 8 + (56 + (2 + (1 + (8 + (4 + 1))))) from rfl]
      repeat (rw [sp _ _ _ (by decide +kernel)])
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h120 : ptsToUninit (ab 0 + 216#64) 120 =
        (ptsToUninit (ab 0 + 216#64) 3 ∗ ptsToUninit (ab 0 + 219#64) 5 ∗
         ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 8 ∗
         ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 248#64) 8 ∗
         ptsToUninit (ab 0 + 256#64) 8 ∗ ptsToUninit (ab 0 + 264#64) 8 ∗
         ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 16 ∗
         ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 304#64) 4 ∗
         ptsToUninit (ab 0 + 308#64) 4 ∗ ptsToUninit (ab 0 + 312#64) 24) := by
      rw [show (120 : Nat) = 3 + (5 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (16 + (8 + (4 + (4 + 24)))))))))))) from rfl]
      repeat (rw [sp _ _ _ (by decide +kernel)])
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h80, h120]; sep_perm
  refine Entails.trans (by sep_perm)
    (b20_sret_tail_b14 m theirEkPtr sretPtr sBuf dqEk theirEk
      (BitVec.zeroExtend 64 (BitVec.truncate 16 wCap))
      ((wCap >>> 24) ||| (sBuf <<< 40))
      (BitVec.zeroExtend 64 ((sBuf >>> 24).truncate 32))
      (BitVec.zeroExtend 64 (sBuf.extractLsb' 56 8))
      k ab postK _
      (ProtoMessageKeyOwn m.Block mkBufPtr .full pmk ∗
        m.Heap (physAvail - mkCost mallocPhysCost pmk) (slotsAvail - mkCost mallocSlotsCost pmk) ∗ R)
      hq_ptr hkSeedNz hkSeed63 hsNe hsBnd hab0_bd hsretAl hsret88 hfg_b14
      (Entails.trans (by sep_perm) hret))

/-! ## 4. Main `Natural/Bug20` `consume_message_key` Theorem (`0-sorry`) -/

private theorem b20_ule_false_of_lt32 {a b : BitVec 32} (hlt : a < b) :
    b.ule a = false := by
  rw [BitVec.lt_def] at hlt
  cases h : b.ule a with
  | false => rfl
  | true =>
    have hle := BitVec.ule_iff_le.mp h
    rw [BitVec.le_def] at hle
    omega

private theorem b20_ule_false_of_lt64 {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = false := by
  cases h : (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) with
  | false => rfl
  | true =>
    have hle := BitVec.ule_iff_le.mp h
    rw [BitVec.le_def, ofNat64_toNat hb, ofNat64_toNat (by omega)] at hle
    omega

theorem bug20_consume_message_key_lt_head_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
    (dqEk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (idx : Nat) (rc : ReceiverChain) (k : MessageKeyGenerator)
    (rest : List MessageKeyGenerator)
    (hcounterLt : counter < ck.index)
    (hidx : rs.receiverChains.findIdx?
      (fun c => c.senderRatchetKey == theirEk) = some idx)
    (hrc : rs.receiverChains[idx]? = some rc)
    (hmks : rc.messageKeys = k :: rest)
    (hkCtr : k.counter = counter)
    (hkSeedNz : k.seed.length ≠ 0)
    (hkSeedMax : k.seed.length ≤ MAX_MALLOC_REQ)
    (hphysNeed : mallocPhysCost k.seed.length ≤ physNeed)
    (hslotsNeed : mallocSlotsCost k.seed.length ≤ slotsNeed)
    (hstackNeed : 432 + Nat.max 384 (112 + m.mallocStackNeed) ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ConsumeMkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ConsumeMkAtom.id off = none)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk))
    (hclone : ∀ dstPtr srcPtr dq mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa
          m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ConsumeMkAtom.id) ctx
      (ratchetConsumeMessageKeySpecOf (bug20ConsumeMkEval F) m.Heap m.Block
        sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr
        rs theirEk ck counter msgType addrStr physAvail slotsAvail
        physNeed slotsNeed stackNeed) := by
  have hkSeed63 : k.seed.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hkSeedMax max_malloc_req_lt_pow63
  have hidxLt : idx < rs.receiverChains.length := findIdx_lt_length hidx
  set stackRem := stackNeed - 432
  have hst_bounds : 384 ≤ stackRem ∧ 112 + m.mallocStackNeed ≤ stackRem ∧ 432 + stackRem ≤ stackNeed := by
    dsimp only [stackRem]
    simp only [Nat.max_def] at hstackNeed
    split at hstackNeed <;> omega
  have hst_find : 384 ≤ stackRem := hst_bounds.1
  have hst_clone : 112 + m.mallocStackNeed ≤ stackRem := hst_bounds.2.1
  have hst_le : 432 + stackRem ≤ stackNeed := hst_bounds.2.2
  have hLinked := b20_prog_linked m theirEkPtr dqEk theirEk stackRem hst_find hst_clone
    hcode hnoVen hfind hclone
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
    let (res, rs') := bug20ConsumeMkEval F theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn m.Block rsPtr .full rs' ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗
      ptsTo addrStrPtr dqAddr addrStr ∗
      m.Heap pa sa
  refine abiCallOk_of_wpProgCall_sret_first (sym := 99) (ccId := 0) (cc := bug20ConsumeMk_cc)
    (nArgs := 7) (tp := 0#64) hLinked rfl
    (by change 432 + stackRem ≤ stackNeed; exact hst_le) preFn postFn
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
    refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
      hsretAl, hsret88, haddr63, haddrBd, hphys, hslots⟩ => ?_
    rcases hx8.symm with rfl; rcases hx0.symm with rfl; rcases hx1.symm with rfl
    rcases hx2.symm with rfl; rcases hx5.symm with rfl; rcases hx6 with rfl
    refine Entails.trans (Q := ChainKeyAt ckPtr .full ck ∗ _) (by sep_perm) ?_
    unfold ChainKeyAt; rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hckBd => ?_
    dsimp only [b20Prog]
    prog_inline
    intro ab _
    dsimp only [b20MidFn]
    prog_alloca_split (ab 0) into [48, 8, 20, 4, 8, 8, 4, 4, 8, 16, 80, 104, 24]
    prog_enter
    prog_steps_block
    refine Entails.trans (Q := ⌜(ab 0).toNat + 336 ≤ 2 ^ 64⌝ ∗ _) (by dsimp only; sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun hab0_bd => ?_
    rw [hw3, b20_ule_false_of_lt32 hcounterLt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (Q := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
    unfold RatchetStateOwn; rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun rsPad => ?_
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hrsBd, hrsPad⟩ => ?_
    refine Entails.trans (Q := VecProtoChainOwn m.Block rsPtr .full
      (rs.receiverChains.map .ofReceiverChain) ∗ _) (by sep_perm) ?_
    unfold VecProtoChainOwn
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun rcCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun rcBufPtr => ?_
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hrcVecBd, hrcLenLe, hrcCap63, hrc104_63,
      hrcBufNe, hrcBufAl, hrcBufBd⟩ => ?_
    have hrcLenMap : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length =
        rs.receiverChains.length := List.length_map _
    rw [hrcLenMap] at hrcLenLe
    have hrcCapNe0 : rcCap ≠ 0 := by omega
    simp only [hrcCapNe0, ↓reduceIte, hrcLenMap]
    prog_enter
    prog_steps_block
    prog_ext_call! (b20Ext_calls_find m theirEkPtr dqEk theirEk rcBufPtr rs.receiverChains) => (foundTag, foundIdx)
    · exact ⟨rfl, rfl, rfl, by omega, Or.inr (by omega)⟩
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hfindRet => ?_
    rw [hidx] at hfindRet
    rcases hfindRet with ⟨rfl, rfl⟩
    prog_steps_block
    prog_enter
    prog_steps_block
    rw [b20_ule_false_of_lt64 hidxLt (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmapIdx : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
        some (ProtoChainData.ofReceiverChain rc) := by
      rw [List.getElem?_map, hrc]; rfl
    refine Entails.trans (by
      sep_rw [Entails.of_eq (protoChainSliceOwn_split m.Block .full
        (rs.receiverChains.map .ofReceiverChain) rcBufPtr idx
        (ProtoChainData.ofReceiverChain rc) hmapIdx)]
      exact Entails.rfl) ?_
    set chPtr := rcBufPtr + BitVec.ofNat 64 (104 * idx)
    have hchAddr : rcBufPtr + BitVec.ofNat 64 idx * 104#64 = chPtr := by
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    refine Entails.trans (Q := ProtoChainOwn m.Block chPtr .full
      (ProtoChainData.ofReceiverChain rc) ∗ _) (by sep_perm) ?_
    unfold ProtoChainOwn; rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hchBd => ?_
    refine Entails.trans (Q := VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
      (ProtoChainData.ofReceiverChain rc).messageKeys ∗ _) (by sep_perm) ?_
    unfold VecProtoMessageKeyOwn
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun mkCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun mkBufPtr => ?_
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hmkVecBd, hmkLenLe, hmkCap63, hmk104_63,
      hmkBufNe, hmkBufAl, hmkBufBd⟩ => ?_
    have hmkList : (ProtoChainData.ofReceiverChain rc).messageKeys =
        ProtoMessageKeyData.ofGenerator k :: (rest.map ProtoMessageKeyData.ofGenerator) := by
      simp [ProtoChainData.ofReceiverChain, hmks]
    have hmkLen : (ProtoChainData.ofReceiverChain rc).messageKeys.length =
        rest.length + 1 := by rw [hmkList]; simp
    have hmkCapNe0 : mkCap ≠ 0 := by omega
    simp only [hmkCapNe0, ↓reduceIte, hmkLen]
    rw [hmkList]
    rw [show ProtoMessageKeySliceOwn m.Block mkBufPtr .full
        (ProtoMessageKeyData.ofGenerator k :: rest.map ProtoMessageKeyData.ofGenerator) =
      (ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) ∗
        ProtoMessageKeySliceOwn m.Block (mkBufPtr + 104#64) .full
          (rest.map ProtoMessageKeyData.ofGenerator)) from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [← hchAddr]
    prog_enter
    prog_steps_block
    rw [hchAddr]
    prog_enter
    prog_steps_block
    have hremNz : (BitVec.ofNat 64 (rest.length + 1) * 104#64 == 0#64) = false := by
      rw [show BitVec.ofNat 64 (rest.length + 1) * 104#64 =
          BitVec.ofNat 64 (104 * (rest.length + 1)) by bv_omega]
      exact ofNat64_beq_zero_false (by omega) (by omega)
    rw [hremNz]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (Q := ProtoMessageKeyOwn m.Block mkBufPtr .full
      (ProtoMessageKeyData.ofGenerator k) ∗ _) (by sep_perm) ?_
    unfold ProtoMessageKeyOwn; rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun mkPad => ?_
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hmkOwnBd, hmkPadLen⟩ => ?_
    prog_enter
    prog_steps_block
    rw [show (ProtoMessageKeyData.ofGenerator k).index = k.counter from rfl, hkCtr, hw3]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hrepackMk :
        (RustVecU8Own m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k).cipherKey ∗
          RustVecU8Own m.Block (mkBufPtr + 24#64) .full (ProtoMessageKeyData.ofGenerator k).macKey ∗
          RustVecU8Own m.Block (mkBufPtr + 48#64) .full (ProtoMessageKeyData.ofGenerator k).iv ∗
          RustVecU8Own m.Block (mkBufPtr + 72#64) .full (ProtoMessageKeyData.ofGenerator k).seed ∗
          ptsToU32 (mkBufPtr + 96#64) .full counter ∗ ptsTo (mkBufPtr + 100#64) .full mkPad) ⊢
        ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) := by
      unfold ProtoMessageKeyOwn
      refine Entails.trans ?_ (sepExists_intro _ mkPad)
      rw [← hkCtr]
      exact pure_sepConj_intro_left ⟨hmkOwnBd, hmkPadLen⟩ Entails.rfl
    refine Entails.trans (sepConj_mono_left _ hrepackMk) ?_
    set pmk := ProtoMessageKeyData.ofGenerator k
    have hmkC : ∀ f, mkCost f pmk = f k.seed.length := fun f => by
      unfold mkCost vecU8Cost pmk ProtoMessageKeyData.ofGenerator; dsimp only
      simp only [List.length_nil, ↓reduceIte, hkSeedNz]; omega
    have hmkPhys : mkCost mallocPhysCost pmk ≤ physAvail := by rw [hmkC]; omega
    have hmkSlots : mkCost mallocSlotsCost pmk ≤ slotsAvail := by rw [hmkC]; omega
    let R_ab :=
      ptsToUninit (ab 0 + 56#64) 20 ∗
      ptsTo (ab 0 + 76#64) .full (Val.encodeLE .w32 (.int .w32 counter)) ∗
      ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (.int .w64 addrStrPtr)) ∗
      ptsTo (ab 0 + 88#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 addrStr.length))) ∗
      ptsToUninit (ab 0 + 96#64) 4 ∗
      ptsTo (ab 0 + 100#64) .full (Val.encodeLE .w32 (.int .w32 ck.index)) ∗
      ptsToUninit (ab 0 + 104#64) 8
    have hfg_ab : R_ab ⊢ |==> ptsToUninit (ab 0 + 56#64) 56 := by
      dsimp only [R_ab, Val.encodeLE]
      have f76 : ptsTo (ab 0 + 76#64) .full (leBytes32 counter) ⊢ |==> ptsToUninit (ab 0 + 76#64) 4 :=
        ptsTo_uninit_of_full (ab 0 + 76#64) (leBytes32 counter)
      have f80 : ptsTo (ab 0 + 80#64) .full (leBytes64 addrStrPtr) ⊢ |==> ptsToUninit (ab 0 + 80#64) 8 :=
        ptsTo_uninit_of_full (ab 0 + 80#64) (leBytes64 addrStrPtr)
      have f88 : ptsTo (ab 0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 addrStr.length)) ⊢ |==> ptsToUninit (ab 0 + 88#64) 8 :=
        ptsTo_uninit_of_full (ab 0 + 88#64) (leBytes64 (BitVec.ofNat 64 addrStr.length))
      have f100 : ptsTo (ab 0 + 100#64) .full (leBytes32 ck.index) ⊢ |==> ptsToUninit (ab 0 + 100#64) 4 :=
        ptsTo_uninit_of_full (ab 0 + 100#64) (leBytes32 ck.index)
      refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair f76 (bupd_pair f80
        (bupd_pair f88 (bupd_pair (bupd_intro _) (bupd_pair f100 (bupd_intro _))))))) (bupd_mono ?_)
      have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
          ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
        fun _ _ _ h => ptsToUninit_add h
      rw [show (56 : Nat) = 20 + (4 + (8 + (8 + (4 + (4 + 8))))) from rfl]
      repeat (rw [sp _ _ _ (by decide +kernel)])
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
    let Rmk :=
      ptsToU64 (chPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (chPtr + 56#64) .full mkBufPtr ∗
      ptsToU64 (chPtr + 64#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ProtoMessageKeySliceOwn m.Block (mkBufPtr + 104#64) .full
        (rest.map ProtoMessageKeyData.ofGenerator) ∗
      ptsToUninit (mkBufPtr + BitVec.ofNat 64 (104 * (rest.length + 1)))
        (104 * (mkCap - (rest.length + 1))) ∗ m.Block mkBufPtr (104 * mkCap)
    let Rch :=
      RustVecU8Own m.Block chPtr .full (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
      RustVecU8Own m.Block (chPtr + 24#64) .full (ProtoChainData.ofReceiverChain rc).senderRatchetKeyPrivate ∗
      OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full (ProtoChainData.ofReceiverChain rc).chainKey
    let Rsl :=
      ProtoChainSliceOwn m.Block rcBufPtr .full
        ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
      ProtoChainSliceOwn m.Block (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
        ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1))
    let Rrs :=
      ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
      ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
      ptsToUninit (rcBufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length))
        (104 * (rcCap - rs.receiverChains.length)) ∗ m.Block rcBufPtr (104 * rcCap) ∗
      OptSenderChainAt (rsPtr + 24#64) .full rs.senderChain ∗
      ptsTo (rsPtr + 128#64) .full (keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 160#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 168#64) .full rs.previousCounter ∗
      ptsTo (rsPtr + 172#64) .full rsPad ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsTo ckPtr .full (keyToBytes32 ck.key) ∗
      ptsToU32 (ckPtr + 32#64) .full ck.index ∗
      ptsTo addrStrPtr dqAddr addrStr
    let postK : List Val → SepProp := fun rets =>
      matchGprList 0 rets fun _ =>
        postFn sretPtr [rsPtr, theirEkPtr, ckPtr, x3, x4, addrStrPtr, BitVec.ofNat 64 addrStr.length]
    refine Entails.trans (by dsimp only [R_ab, Rmk, Rch, Rsl, Rrs, pmk]; sep_cancel)
      (b20_clone_to_b14 m theirEkPtr sretPtr mkBufPtr dqEk theirEk k physAvail slotsAvail ab postK
        R_ab (Rmk ∗ Rch ∗ Rsl ∗ Rrs) hab0_bd hsretAl hsret88 hkSeedNz hkSeed63 hkSeedMax
        hmkPhys hmkSlots hfg_ab ?_)
    have hrepackVecMk : (Rmk ∗ ProtoMessageKeyOwn m.Block mkBufPtr .full pmk) ⊢
        VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
          (ProtoChainData.ofReceiverChain rc).messageKeys := by
      unfold VecProtoMessageKeyOwn; dsimp only [Rmk, pmk]
      refine Entails.trans ?_ (sepExists_intro _ mkCap)
      refine Entails.trans ?_ (sepExists_intro _ mkBufPtr)
      refine pure_sepConj_intro_left
        ⟨hmkVecBd, hmkLenLe, hmkCap63, hmk104_63, hmkBufNe, hmkBufAl, hmkBufBd⟩ ?_
      simp only [hmkCapNe0, ↓reduceIte, hmkLen, BitVec.add_assoc, BitVec.reduceAdd]
      rw [hmkList]
      change _ ⊢ ptsToU64 (chPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (chPtr + 56#64) .full mkBufPtr ∗
        ptsToU64 (chPtr + 64#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
        (ProtoMessageKeyOwn m.Block mkBufPtr .full pmk ∗
          ProtoMessageKeySliceOwn m.Block (mkBufPtr + 104#64) .full
            (rest.map ProtoMessageKeyData.ofGenerator)) ∗
        ptsToUninit (mkBufPtr + BitVec.ofNat 64 (104 * (rest.length + 1)))
          (104 * (mkCap - (rest.length + 1))) ∗ m.Block mkBufPtr (104 * mkCap)
      sep_perm
    have hrepackCh :
        (Rch ∗ VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
          (ProtoChainData.ofReceiverChain rc).messageKeys) ⊢
        ProtoChainOwn m.Block chPtr .full (ProtoChainData.ofReceiverChain rc) := by
      unfold ProtoChainOwn; dsimp only [Rch]; refine pure_sepConj_intro_left hchBd ?_; sep_perm
    have hrepackSl : (Rsl ∗ ProtoChainOwn m.Block chPtr .full (ProtoChainData.ofReceiverChain rc)) ⊢
        ProtoChainSliceOwn m.Block rcBufPtr .full (rs.receiverChains.map .ofReceiverChain) := by
      dsimp only [Rsl]
      rw [protoChainSliceOwn_split m.Block .full (rs.receiverChains.map .ofReceiverChain)
        rcBufPtr idx (ProtoChainData.ofReceiverChain rc) hmapIdx]
      sep_perm
    have hrepackRs := pack_ratchetState_full m.Block rsPtr rs rsPad rcCap rcBufPtr
      hrsBd hrsPad hrcVecBd hrcLenLe hrcCap63 hrc104_63 hrcBufNe hrcBufAl hrcBufBd
    simp only [hrcCapNe0, ↓reduceIte] at hrepackRs
    have hpa_ge : physAvail - physNeed ≤ physAvail - mkCost mallocPhysCost pmk := by rw [hmkC]; omega
    have hsa_ge : slotsAvail - slotsNeed ≤ slotsAvail - mkCost mallocSlotsCost pmk := by rw [hmkC]; omega
    have heval : bug20ConsumeMkEval F theirEk ck counter msgType rs = (.ok k, rs) := by
      unfold bug20ConsumeMkEval
      simp only [hcounterLt, ↓reduceIte, hidx, hrc, hmks, List.find?, hkCtr, beq_self_eq_true]
    refine Entails.trans (Q := (|==> ptsToUninit ckPtr 36) ∗ _)
      (Entails.trans (by dsimp only [Rrs]; sep_perm) (sepConj_mono_left _ (demote_chainKeyAt ckPtr ck)))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    dsimp only [postK, matchGprList, postFn]
    rw [heval]; dsimp only [Except.map]
    refine Entails.trans ?_ (sepExists_intro _ (physAvail - mkCost mallocPhysCost pmk))
    refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mkCost mallocSlotsCost pmk))
    refine pure_sepConj_intro_left ⟨hpa_ge, hsa_ge⟩ ?_
    sep_rw [hrepackVecMk, hrepackCh, hrepackSl, hrepackRs]; sep_cancel
  · simp at hLen

end BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk
