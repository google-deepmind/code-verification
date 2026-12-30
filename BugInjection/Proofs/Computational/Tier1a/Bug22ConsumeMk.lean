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
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.BugV5Bug22ConsumeMkDecomp
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `Natural/Bug22` `RatchetState::consume_message_key` Proof (`Bug22ConsumeMk`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`RatchetState::consume_message_key` (`bug22ConsumeMkAtom`) under `Natural/Bug22`
when `counter = ck.index` and `theirEk` is present in `rs.receiverChains`, via
ProofLib V5 (`GeneratedLean.VDec.BugV5Bug22ConsumeMkDecomp`).

The bug fails to advance the receiver `ChainKey` after deriving message keys,
writing the unchanged `ck` back into `receiverChains[idx].chainKey`. Zero
`Protocol*Ctx` or `ProtocolPlacementCore` dependencies.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp
  emp_sepConj ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  ptsToUninit_zero ptsTo_append ptsTo_uninit_of_full pure_sepConj_intro_left
  sepConj_assoc sepConj_mono sepConj_mono_left sepExists_intro bupd_frame_r
  bupd_mono bupd_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId SymId Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_sret_first bupd_pair
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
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
  MessageKeyGenVal MessageKeyGenValOwn
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ConsumeMessageKeyResultOwn findIdx_lt_length findReceiverChainIndexSpec
  protoChainSliceOwn_split
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  pack_ratchetState_full protoChainSliceOwn_set ratchetConsumeMkPhysNeed
  ratchetConsumeMkSlotsNeed ratchetConsumeMkStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (slt_one_eq_true_iff)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (bug22ConsumeMkAtom)
open GeneratedLean.VDec.BugV5Bug22ConsumeMkDecomp (
  bug22ConsumeMk_cc bug22ConsumeMk_ccTable bug22ConsumeMk_hints
  bug22ConsumeMk_l2 bug22ConsumeMk_lowerSoundWith
)

/-- Parameterized `RatchetState::consume_message_key` `AbiSpec` over any
evaluator `eval`. -/
@[expose] def ratchetConsumeMessageKeySpecOf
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
@[expose] def bug22ConsumeMkEval (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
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

/-! ## 1. Private Separation-Logic & Byte-Splitting Helpers -/

private theorem pack_rustVecU8_tight32 (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 32#64 ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 32#64 ∗
      ptsTo bufPtr .full bs ∗ block bufPtr 32) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 32)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [hlen]
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, by decide +kernel, hne, hbd⟩ ?_
  simp only [show (32 : Nat) ≠ 0 by decide +kernel, ↓reduceIte, Nat.sub_self,
    ptsToUninit_zero, emp_sepConj]
  sep_perm

private theorem demote_chainKeyAt (p : BitVec 64) (ck : ChainKey) :
    (ptsTo p .full (keyToBytes32 ck.key) ∗ ptsToU32 (p + 32#64) .full ck.index) ⊢
      |==> ptsToUninit p 36 := by
  have h1 : ptsTo p .full (keyToBytes32 ck.key) ⊢ |==> ptsToUninit p 32 :=
    (show (keyToBytes32 ck.key).length = 32 by simp [keyToBytes32]) ▸ ptsTo_uninit_of_full p _
  have h2 : ptsToU32 (p + 32#64) .full ck.index ⊢ |==> ptsToUninit (p + 32#64) 4 :=
    ptsTo_uninit_of_full (p + 32#64) (leBytes32 ck.index)
  refine Entails.trans (bupd_pair h1 h2) (bupd_mono ?_)
  rw [show (36 : Nat) = 32 + 4 from rfl, ptsToUninit_add (by decide +kernel)]
  exact Entails.rfl

private theorem ptsTo_split_at (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le hk]

private theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h32 : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.take_of_length_le (by simp [h32])]
  have h3 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16)
    (bs2 := bs.drop 16) (by simp [h32])
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at h3
  rw [h1, h2, ← h3]

private theorem split28_to_8_8_8_4 (p : BitVec 64) (bs : List (BitVec 8)) (h28 : bs.length = 28) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16) ∗
       ptsToU32 (p + 24#64) .full (word32OfBytesLE bs 24)) := by
  unfold ptsToU64 ptsToU32
  have h0 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp
  have h1 : leBytes64 (word64OfBytesLE bs 8) = (bs.drop 8).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  have h2 : leBytes64 (word64OfBytesLE bs 16) = (bs.drop 16).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  have h3 : leBytes32 (word32OfBytesLE bs 24) = bs.drop 24 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      List.take_of_length_le (by simp [h28])]
  rw [h0, h1, h2, h3]
  have s1 := ptsTo_split_at p .full bs 8 (by omega) (by omega)
  have s2 := ptsTo_split_at (p + 8#64) .full (bs.drop 8) 8 (by simp [h28]) (by simp [h28])
  have s3 := ptsTo_split_at (p + 16#64) .full (bs.drop 16) 8 (by simp [h28]) (by simp [h28])
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at s1 s2 s3
  rw [s1, s2, s3]

private theorem pack28_none (p : BitVec 64) (oldTail : List (BitVec 8)) (h24 : oldTail.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full oldTail) =
      (ptsTo p .full (leBytes64 vecNoneNicheWord ++ oldTail.take 20) ∗
       ptsTo (p + 28#64) .full (oldTail.drop 20)) := by
  have hsp := ptsTo_split_at (p + 8#64) .full oldTail 20 (by omega) (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
  rw [hsp, ← sepConj_assoc]
  have ha := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := oldTail.take 20) (by simp [h24])
  simp only [AtomSep.Pure.leBytes64_length] at ha
  dsimp only [ptsToU64]
  rw [ha]

private theorem pack28_some (p : BitVec 64) (w0 w1 w2 : BitVec 64) (w3 : BitVec 32) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
     ptsToU64 (p + 16#64) .full w2 ∗ ptsToU32 (p + 24#64) .full w3) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes32 w3) := by
  dsimp only [ptsToU64, ptsToU32]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1) (by simp)
  have h2 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2) (by simp)
  have h3 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) (bs2 := leBytes32 w3) (by simp)
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, Nat.reduceAdd] at h1 h2 h3
  rw [← sepConj_assoc, ← sepConj_assoc, ← h1, ← h2, ← h3]

private theorem bupd_reclaim_vec_buf (p : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit p cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hle]
  exact Entails.rfl

private theorem rustVecU8Own_full_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr .full bs =
      (∃ₛ cap buf,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full buf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else
          ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block buf cap)) := by
  unfold RustVecU8Own; simp only [↓reduceIte]

private theorem ule_ofNat64_gt {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = false := by
  cases h : (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) with
  | false => rfl
  | true =>
    exfalso
    have hle : (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 a).toNat := BitVec.ule_iff_le.mp h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hle
    omega

/-! ## 2. ProofLib V5 `MidProg`, External Callee Environment, & Linking -/

private def b22SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  | 15 => pl.symAddr rustNoAllocShimSym
  | 16 => pl.symAddr rustAllocSym
  | 22 => pl.atomAddr rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
  | 24 => pl.symAddr rustDeallocSym
  | 99 => pl.atomAddr bug22ConsumeMkAtom.id
  | s =>
    match bug22ConsumeMk_hints.callees.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match bug22ConsumeMk_hints.syms.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
        match bug22ConsumeMk_hints.dataRefs.find? (·.sym == s) with
        | some d => pl.resolveTarget d.target d.addend
        | none => 0#64

private def b22StackOf (stackRem : Nat) : SymId → Nat
  | 99 => 480 + stackRem
  | _ => stackRem

private def b22MidFn : MidFn :=
  { cc := 0
    fn := bug22ConsumeMk_l2
    abPred := FrameChunksAbLayout bug22ConsumeMk_hints.frameSize bug22ConsumeMk_hints.chunks }

private def b22Prog : MidProg :=
  MidProg.add MidProg.empty 99 b22MidFn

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

private def hmacPre (heap : Nat → Nat → SepProp) (pa sa : Nat)
    (sretPtr keyPtr dataPtr : BitVec 64) (key data : List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4] =>
      ⌜x0 = sretPtr ∧ x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧
        x3 = dataPtr ∧ x4 = BitVec.ofNat 64 data.length ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
        keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60 ∧
        dataPtr.toNat + data.length ≤ 2 ^ 64 ∧ data.length < 2 ^ 59⌝ ∗
      ptsToUninit sretPtr 32 ∗ ptsTo keyPtr .full key ∗ ptsTo dataPtr .full data ∗ heap pa sa
  | _ => ⌜False⌝

private def hmacPost (F : ShaCompress) (heap : Nat → Nat → SepProp) (pa sa : Nat)
    (sretPtr keyPtr dataPtr : BitVec 64) (key data : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ptsTo sretPtr .full (hmacWith F key data) ∗ ptsTo keyPtr .full key ∗
    ptsTo dataPtr .full data ∗ heap pa sa

private def b22Ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (b22SymAddr pl) bug22ConsumeMk_ccTable
    |>.withCall 15 3 (mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp)))
    |>.withCallFam 16 2 (fun (x : Nat × Nat) =>
      mkV4GprSpec 2 2 1 (rdlAllocPre m.Heap x.1 x.2) (rdlAllocPost m.Heap m.Block x.1 x.2)))
    |>.withCallFam 24 6 (fun (x : BitVec 64 × Nat × Nat × Nat) =>
      mkV4GprSpec 6 3 0 (deallocPre m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2)
        (deallocPost m.Heap x.2.2.1 x.2.2.2)))
    |>.withCallFam 22 4 (fun (x : Nat × Nat × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8)) =>
      mkV4GprSpec 4 5 0 (hmacPre m.Heap x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
        (hmacPost F m.Heap x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)))
    |>.withCallFam 0 1 (fun (x : BitVec 64 × List ReceiverChain) =>
      mkV4GprSpec 1 3 2 (findRecvPre m.Block theirEkPtr dqEk theirEk x.1 x.2)
        (findRecvPost m.Block theirEkPtr dqEk theirEk x.1 x.2))

private theorem b22Ext_calls_find {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (bufPtr : BitVec 64) (rcs : List ReceiverChain) :
    (b22Ext F m theirEkPtr dqEk theirEk).calls 0 1
      (mkV4GprSpec 1 3 2 (findRecvPre m.Block theirEkPtr dqEk theirEk bufPtr rcs)
        (findRecvPost m.Block theirEkPtr dqEk theirEk bufPtr rcs)) :=
  Arm64EnvCtx.withCallFam_self _ 0 1 _ (bufPtr, rcs)

private theorem b22Ext_calls_hmac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (pa sa : Nat)
    (sretPtr keyPtr dataPtr : BitVec 64) (key data : List (BitVec 8)) :
    (b22Ext F m theirEkPtr dqEk theirEk).calls 22 4
      (mkV4GprSpec 4 5 0 (hmacPre m.Heap pa sa sretPtr keyPtr dataPtr key data)
        (hmacPost F m.Heap pa sa sretPtr keyPtr dataPtr key data)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 22 4 _
    (pa, sa, sretPtr, keyPtr, dataPtr, key, data))

private theorem b22Ext_calls_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (ptr : BitVec 64) (req pa sa : Nat) :
    (b22Ext F m theirEkPtr dqEk theirEk).calls 24 6
      (mkV4GprSpec 6 3 0 (deallocPre m.Heap m.Block ptr req pa sa) (deallocPost m.Heap pa sa)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 24 6 _ (ptr, req, pa, sa)))

private theorem b22Ext_calls_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (pa sa : Nat) :
    (b22Ext F m theirEkPtr dqEk theirEk).calls 16 2
      (mkV4GprSpec 2 2 1 (rdlAllocPre m.Heap pa sa) (rdlAllocPost m.Heap m.Block pa sa)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 16 2 _ (pa, sa))))

private theorem b22Ext_calls_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) :
    (b22Ext F m theirEkPtr dqEk theirEk).calls 15 3
      (mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inl ⟨rfl, rfl, rfl⟩))))

private theorem b22_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (stackRem : Nat)
    (hst_alloc : m.mallocStackNeed ≤ stackRem) (hst_free : m.freeStackNeed ≤ stackRem)
    (hst_hmac : 5120 ≤ stackRem)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hhmac : ∀ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit
        (pl.atomAddr
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData key data)) :
    Arm64ExtSound onExit ctx (b22Ext F m theirEkPtr dqEk theirEk) (b22StackOf stackRem) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (b22SymAddr pl) bug22ConsumeMk_ccTable) (b22StackOf stackRem) .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 15) (ccId := 3) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    h0 rfl (Nat.zero_le _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Nat × Nat) (sym := 16) (ccId := 2)
    (nArgs := 2) (nRets := 1)
    (abiSpec := fun x => rdlAllocSpec m.Heap m.Block x.1 x.2 m.mallocStackNeed)
    (preFn := fun x => rdlAllocPre m.Heap x.1 x.2)
    (postFn := fun x => rdlAllocPost m.Heap m.Block x.1 x.2)
    h1 rfl (fun _ => hst_alloc) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => halloc x.1 x.2)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × Nat × Nat × Nat)
    (sym := 24) (ccId := 6) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x => freeBlockNoRefundSpec m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2 m.freeStackNeed)
    (preFn := fun x => deallocPre m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2)
    (postFn := fun x => deallocPost m.Heap x.2.2.1 x.2.2.2)
    h2 rfl (fun _ => hst_free) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hdealloc x.1 x.2.1 x.2.2.1 x.2.2.2)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := Nat × Nat × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8))
    (sym := 22) (ccId := 4) (nArgs := 5) (nRets := 0)
    (abiSpec := fun x => hmacSha256Spec F (m.Heap x.1 x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      .full .full x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (preFn := fun x => hmacPre m.Heap x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (postFn := fun x => hmacPost F m.Heap x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    h3 rfl (fun _ => hst_hmac) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hhmac x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 .full .full x.2.2.2.2.2.1 x.2.2.2.2.2.2)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × List ReceiverChain)
    (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 2)
    (abiSpec := fun x => findReceiverChainIndexSpec m.Block x.1 theirEkPtr .full dqEk x.2 theirEk)
    (preFn := fun x => findRecvPre m.Block theirEkPtr dqEk theirEk x.1 x.2)
    (postFn := fun x => findRecvPost m.Block theirEkPtr dqEk theirEk x.1 x.2)
    h4 rfl (fun _ => by change 384 ≤ stackRem; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hfind x.1 theirEkPtr .full dqEk x.2 theirEk)

private theorem b22_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl) (theirEkPtr : BitVec 64)
    (dqEk : Dfrac) (theirEk : PublicKey) (stackRem : Nat)
    (hst_alloc : m.mallocStackNeed ≤ stackRem) (hst_free : m.freeStackNeed ≤ stackRem)
    (hst_hmac : 5120 ≤ stackRem)
    (hcode : ctx ⊢ CodeAtomLoaded bug22ConsumeMkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug22ConsumeMkAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hhmac : ∀ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit
        (pl.atomAddr
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData key data)) :
    Arm64ProgLinked onExit ctx b22Prog (b22Ext F m theirEkPtr dqEk theirEk)
      (b22StackOf stackRem) .sysv := by
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded bug22ConsumeMkAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hnoVen)
  have hExt := b22_ext_sound F m theirEkPtr dqEk theirEk stackRem
    hst_alloc hst_free hst_hmac halloc hdealloc hshim hfind hhmac
  refine (arm64ProgLinked_empty hExt).add (sym := 99) (mf := b22MidFn) (cc := bug22ConsumeMk_cc) rfl ?_
  intro envCtx hSym _ _ hEnv
  refine bug22ConsumeMk_lowerSoundWith onExit pl ctx envCtx stackRem
    (fun d => b22StackOf stackRem d.sym) hcode hven ?_ ?_ ?_ ?_
  · intro d hd
    simp only [bug22ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.le_refl _
  · intro desc calleeCc sig spec hmem hCc hSig hCall
    have hTarget : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
        pl.resolveTarget desc.target desc.addend = b22SymAddr pl desc.sym := by
      simp only [bug22ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, rfl, ?_⟩ <;>
        first
        | rfl
        | (simp [b22SymAddr, LinkPlacement.resolveTarget, BitVec.add_zero])
    refine ⟨hTarget.2.1, ?_⟩
    rw [hTarget.2.2]
    rw [hTarget.1] at hSig
    exact hEnv desc.sym desc.ccId calleeCc sig spec hCc hSig hCall
  · intro desc hmem
    rw [hSym]
    simp only [bug22ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro desc hmem
    rw [hSym]
    simp only [bug22ConsumeMk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (BitVec.add_zero _).trans rfl

/-! ## 3. Main `Natural/Bug22` `consume_message_key` Theorem (`0-sorry`) -/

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
  have hrc : rs.receiverChains[idx]? = some (rs.receiverChains[idx]'hidxLt) :=
    List.getElem?_eq_getElem hidxLt
  set rc := rs.receiverChains[idx]'hidxLt
  set stackRem := ratchetConsumeMkStackNeed m panicStack - 480
  have hst_bounds : m.mallocStackNeed ≤ stackRem ∧ m.freeStackNeed ≤ stackRem ∧
      5120 ≤ stackRem ∧ 480 + stackRem = ratchetConsumeMkStackNeed m panicStack := by
    dsimp only [stackRem]; unfold ratchetConsumeMkStackNeed; simp only [Nat.max_def]
    repeat (split <;> try omega)
  have hLinked := b22_prog_linked F m theirEkPtr dqEk theirEk stackRem
    hst_bounds.1 hst_bounds.2.1 hst_bounds.2.2.1 hcode hnoVen halloc hdealloc hshim hfind hhmac
  let physNeed := ratchetConsumeMkPhysNeed rs ck ck.index
  let slotsNeed := ratchetConsumeMkSlotsNeed rs ck ck.index
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    match xs with
    | [x0, x1, x2, x3, x4, x5, x6] =>
      ⌜x8 = sretPtr ∧ x0 = rsPtr ∧ x1 = theirEkPtr ∧ x2 = ckPtr ∧
        x3.truncate 32 = ck.index ∧ x4.truncate 8 = messageTypeByte msgType ∧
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
    let (res, rs') := bug22ConsumeMkEval F theirEk ck ck.index msgType rs
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn m.Block rsPtr .full rs' ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗
      ptsTo addrStrPtr dqAddr addrStr ∗
      m.Heap pa sa
  refine abiCallOk_of_wpProgCall_sret_first (sym := 99) (ccId := 0) (cc := bug22ConsumeMk_cc)
    (nArgs := 7) (tp := 0#64) hLinked rfl
    (by change 480 + stackRem ≤ ratchetConsumeMkStackNeed m panicStack; omega) preFn postFn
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
    dsimp only [b22Prog]
    prog_inline
    intro ab _
    dsimp only [b22MidFn]
    prog_alloca_split (ab 0) into [124, 4, 8, 8, 4, 4, 8, 1, 95, 32, 96]
    prog_enter
    prog_steps_block
    refine Entails.trans (Q := ⌜(ab 0).toNat + 384 ≤ 2 ^ 64⌝ ∗ _) (by dsimp only; sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun hab0_bd => ?_
    rw [hw3]
    rw [show ck.index.ule ck.index = true from BitVec.ule_iff_le.mpr (BitVec.le_refl _)]
    simp only [↓reduceIte, BitVec.sub_self, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
    refine Entails.trans (Q := RatchetStateOwn m.Block rsPtr .full rs ∗ _) (by sep_perm) ?_
    unfold RatchetStateOwn; rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun rsPad => ?_
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hrsBd, hrsPad⟩ => ?_
    prog_enter
    prog_steps_block
    rw [show (0#64 : BitVec 64).ule (BitVec.ofNat 64 rs.maxForwardJumps) = true from
      BitVec.ule_iff_le.mpr (Nat.zero_le _)]
    simp only [↓reduceIte]
    prog_enter
    prog_steps_block
    prog_enter
    prog_steps_block
    have hneedP : 2 * mallocPhysCost 32 ≤ physNeed := by
      dsimp only [physNeed]; unfold ratchetConsumeMkPhysNeed
      simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
        BitVec.toNat_zero, Nat.not_lt_zero]; omega
    have hneedS : 2 * mallocSlotsCost 32 ≤ slotsNeed := by
      dsimp only [slotsNeed]; unfold ratchetConsumeMkSlotsNeed
      simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
        BitVec.toNat_zero, Nat.not_lt_zero]; omega
    have hphys2 : 2 * mallocPhysCost 32 ≤ physAvail := by omega
    have hslots2 : 2 * mallocSlotsCost 32 ≤ slotsAvail := by omega
    rw [show ck.index.ule ck.index = true from BitVec.ule_iff_le.mpr (BitVec.le_refl _)]
    simp only [↓reduceIte]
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
    prog_enter
    prog_steps_block
    prog_ext_call! (b22Ext_calls_find F m theirEkPtr dqEk theirEk rcBufPtr rs.receiverChains) => (foundTag, foundIdx)
    · exact ⟨rfl, rfl, rfl, by omega, Or.inr (by omega)⟩
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hfindRet => ?_
    rw [hidx] at hfindRet
    rcases hfindRet with ⟨rfl, rfl⟩
    prog_steps_block
    prog_enter
    prog_steps_block
    prog_ext_call! (b22Ext_calls_shim F m theirEkPtr dqEk theirEk) => _
    prog_steps_block
    prog_ext_call! (b22Ext_calls_alloc F m theirEkPtr dqEk theirEk physAvail slotsAvail) => newCkBufPtr
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by change mallocPhysCost 32 ≤ physAvail; omega,
        by change mallocSlotsCost 32 ≤ slotsAvail; omega⟩
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hnewCkNe, _, _, hnewCkBd⟩ => ?_
    rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hnewCkBd ⊢
    prog_steps_block
    have hnewCkNe_eq : (newCkBufPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hnewCkNe
    rw [hnewCkNe_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    prog_alloca_split newCkBufPtr into [16, 16]
    rw [ptsTo_split32_2Q ckPtr .full (keyToBytes32 ck.key) hck32]
    prog_enter
    prog_steps_block
    rw [ule_ofNat64_gt hidxLt (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hck_rejoin : (ptsToU128 ckPtr .full (word128OfBytesLE (keyToBytes32 ck.key) 0) ∗
        ptsToU128 (ckPtr + 16#64) .full (word128OfBytesLE (keyToBytes32 ck.key) 16)) =
        ptsTo ckPtr .full (keyToBytes32 ck.key) :=
      (ptsTo_split32_2Q ckPtr .full (keyToBytes32 ck.key) hck32).symm
    have hnewCk_rejoin : (ptsTo newCkBufPtr .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
        ptsTo (newCkBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16))) =
        ptsTo newCkBufPtr .full (keyToBytes32 ck.key) :=
      (ptsTo_split32_2Q newCkBufPtr .full (keyToBytes32 ck.key) hck32).symm
    have hmapIdx : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
        some (ProtoChainData.ofReceiverChain rc) := by
      rw [List.getElem?_map, hrc]; rfl
    refine Entails.trans (by
      sep_rw [Entails.of_eq hck_rejoin, Entails.of_eq hnewCk_rejoin,
        Entails.of_eq (protoChainSliceOwn_split m.Block .full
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
    have hcont : ∀ (old28 ckPad : List (BitVec 8)), old28.length = 28 → ckPad.length = 4 →
        (ptsTo (chPtr + 72#64) .full old28 ∗ ptsTo (chPtr + 100#64) .full ckPad ∗
          RustVecU8Own m.Block chPtr .full (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
          RustVecU8Own m.Block (chPtr + 24#64) .full
            (ProtoChainData.ofReceiverChain rc).senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
            (ProtoChainData.ofReceiverChain rc).messageKeys ∗
          ProtoChainSliceOwn m.Block rcBufPtr .full
            ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
          ProtoChainSliceOwn m.Block (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
            ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1)) ∗
          ptsTo newCkBufPtr .full (keyToBytes32 ck.key) ∗
          ptsTo ckPtr .full (keyToBytes32 ck.key) ∗
          m.Block newCkBufPtr 32 ∗
          m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗
          ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
          ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
          ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
          ptsToUninit (rcBufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length))
            (104 * (rcCap - rs.receiverChains.length)) ∗
          m.Block rcBufPtr (104 * rcCap) ∗
          ptsTo (ab 0 + 152#64) .full (leBytes64 0#64) ∗
          OptSenderChainAt (rsPtr + 24#64) .full rs.senderChain ∗
          ptsTo (rsPtr + 128#64) .full (keyToBytes32 rs.rootKey) ∗
          ptsToU64 (rsPtr + 160#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
          ptsToU32 (rsPtr + 168#64) .full rs.previousCounter ∗
          ptsTo (rsPtr + 172#64) .full rsPad ∗
          ptsTo (ab 0 + 148#64) .full (leBytes32 ck.index) ∗
          ptsTo (ab 0 + 136#64) .full (leBytes64 (BitVec.ofNat 64 addrStr.length)) ∗
          ptsTo (ab 0 + 128#64) .full (leBytes64 addrStrPtr) ∗
          ptsTo (ab 0 + 124#64) .full (leBytes32 ck.index) ∗
          ptsToU32 (ckPtr + 32#64) .full ck.index ∗
          ptsToUninit sretPtr 88 ∗
          ptsTo addrStrPtr dqAddr addrStr ∗
          ptsToUninit (ab 0) 124 ∗
          ptsToUninit (ab 0 + 144#64) 4 ∗
          ptsToUninit (ab 0 + 160#64) 1 ∗
          ptsToUninit (ab 0 + 161#64) 95 ∗
          ptsToUninit (ab 0 + 256#64) 32 ∗
          ptsToUninit (ab 0 + 288#64) 96) ⊢
        ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased b22Prog
            (b22Ext F m theirEkPtr dqEk theirEk) { } fun o _ => onExit o)
          .erased (b22Ext F m theirEkPtr dqEk theirEk) { } bug22ConsumeMk_l2 ab
          (fun rets =>
            |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep bug22ConsumeMk_l2.allocas ab ∗
              matchGprList 0 rets fun _ =>
                postFn sretPtr [rsPtr, theirEkPtr, ckPtr, x3, x4, addrStrPtr,
                  BitVec.ofNat 64 addrStr.length]))
          (fun rets =>
            |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep bug22ConsumeMk_l2.allocas ab ∗
              matchGprList 0 rets fun _ =>
                postFn sretPtr [rsPtr, theirEkPtr, ckPtr, x3, x4, addrStrPtr,
                  BitVec.ofNat 64 addrStr.length]))
          (fun o _ => onExit o) 49
          [.int .w64 chPtr, .int .w64 newCkBufPtr, .int .w64 sretPtr,
           .int .w64 (ab 0 + 256#64), .int .w64 (ck.index.zeroExtend 64),
           .int .w64 (ab 0 + 384#64), .int .w64 ckPtr, .int .w64 (BitVec.ofNat 64 idx)] := by
      intro old28 ckPad hold28 hckPad
      rw [split28_to_8_8_8_4 (chPtr + 72#64) old28 hold28]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter
      prog_steps_block
      have hmsgSeed : ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w8 (.int .w8 1#8)) =
          ptsTo (ab 0 + 160#64) .full [messageKeySeed] := rfl
      rw [hmsgSeed]
      prog_ext_call! (b22Ext_calls_hmac F m theirEkPtr dqEk theirEk
        (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
        (ab 0 + 256#64) ckPtr (ab 0 + 160#64) (keyToBytes32 ck.key) [messageKeySeed]) => _
      · exact ⟨rfl, rfl, by rw [hck32], rfl, rfl, by bv_omega,
          by rw [hck32]; omega, by rw [hck32]; decide +kernel,
          by change (ab 0 + 160#64).toNat + 1 ≤ 2 ^ 64; bv_omega, by decide +kernel⟩
      prog_steps_block
      prog_alloca_split sretPtr into [4, 4, 8, 8, 8, 4, 52]
      prog_materialize (sretPtr + 4#64)
      intro sPad4 hsPad4
      prog_materialize (sretPtr + 36#64)
      intro sTail52 hsTail52
      prog_ext_call! (b22Ext_calls_shim F m theirEkPtr dqEk theirEk) => _
      prog_steps_block
      refine Entails.trans
        (Q := m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) ∗ _)
        (by sep_perm) ?_
      have hpa1 : mallocPhysCost (32#64).toNat ≤ physAvail - mallocPhysCost 32 := by
        change mallocPhysCost 32 ≤ physAvail - mallocPhysCost 32; omega
      have hsa1 : mallocSlotsCost (32#64).toNat ≤ slotsAvail - mallocSlotsCost 32 := by
        change mallocSlotsCost 32 ≤ slotsAvail - mallocSlotsCost 32; omega
      prog_ext_call (b22Ext_calls_alloc F m theirEkPtr dqEk theirEk
        (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
      · dsimp only [mkV4GprSpec, matchGprList, rdlAllocPre]
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by decide +kernel, by decide +kernel, by decide +kernel,
           by decide +kernel, hpa1, hsa1⟩ Entails.rfl)
      intro rets
      dsimp only [mkV4GprSpec, matchGprList, rdlAllocPost]
      rcases rets with _ | ⟨r0, _ | _⟩
      · exact AtomSep.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w seedBufPtr =>
          cases w with
          | w64 =>
            dsimp only [matchGprList, rdlAllocPost]
            rw [sepConj_assoc]
            refine AtomSep.pure_sepConj_elim_left fun ⟨hseedNe, _, _, hseedBd⟩ => ?_
            rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hseedBd ⊢
            prog_steps_block
            rw [beq_eq_false_iff_ne.mpr hseedNe]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hhm32 : (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]).length = 32 :=
              hmacWith_length F (keyToBytes32 ck.key) [messageKeySeed]
            prog_alloca_split seedBufPtr into [16, 16]
            rw [ptsTo_split32_2Q (ab 0 + 256#64) .full
              (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32]
            prog_enter
            prog_steps_block
            prog_enter
            prog_steps_block
            have hhm_rejoin :
                (ptsToU128 (ab 0 + 256#64) .full
                  (word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) 0) ∗
                ptsToU128 (ab 0 + 256#64 + 16#64) .full
                  (word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) 16)) =
                ptsTo (ab 0 + 256#64) .full (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) :=
              (ptsTo_split32_2Q (ab 0 + 256#64) .full
                (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32).symm
            have hseed_rejoin :
                (ptsTo seedBufPtr .full
                  (leBytes128 (word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) 0)) ∗
                ptsTo (seedBufPtr + 16#64) .full
                  (leBytes128 (word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) 16))) =
                ptsTo seedBufPtr .full (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) :=
              (ptsTo_split32_2Q seedBufPtr .full
                (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32).symm
            simp only [Val.encodeLE]
            let rc' : ReceiverChain := { rc with chainKey := some ck }
            set rs' : RatchetState := { rs with receiverChains := rs.receiverChains.set idx rc' }
            have hnewOptCk :
                (ptsTo (chPtr + 72#64) .full (leBytes64 32#64) ∗
                  ptsTo (chPtr + 80#64) .full (leBytes64 newCkBufPtr) ∗
                  ptsTo (chPtr + 88#64) .full (leBytes64 32#64) ∗
                  ptsTo newCkBufPtr .full (keyToBytes32 ck.key) ∗ m.Block newCkBufPtr 32 ∗
                  ptsTo (chPtr + 96#64) .full (leBytes32 ck.index) ∗
                  ptsTo (chPtr + 100#64) .full ckPad) ⊢
                OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
                  (ProtoChainData.ofReceiverChain rc').chainKey := by
              unfold OptProtoChainKeyOwn ProtoChainData.ofReceiverChain; dsimp only [rc']
              refine Entails.trans ?_ (sepExists_intro _ ckPad)
              refine pure_sepConj_intro_left ⟨by dsimp only [chPtr]; bv_omega, hckPad⟩ ?_
              have hv := pack_rustVecU8_tight32 m.Block (chPtr + 72#64) newCkBufPtr
                (keyToBytes32 ck.key) hck32 (by dsimp only [chPtr]; bv_omega) hnewCkNe hnewCkBd
              simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hv ⊢
              sep_rw [hv]; sep_perm
            have hchOwn' :
                (RustVecU8Own m.Block chPtr .full (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
                  RustVecU8Own m.Block (chPtr + 24#64) .full
                    (ProtoChainData.ofReceiverChain rc).senderRatchetKeyPrivate ∗
                  VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
                    (ProtoChainData.ofReceiverChain rc).messageKeys ∗
                  OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
                    (ProtoChainData.ofReceiverChain rc').chainKey) ⊢
                ProtoChainOwn m.Block chPtr .full (ProtoChainData.ofReceiverChain rc') := by
              unfold ProtoChainOwn; exact pure_sepConj_intro_left hchBd Entails.rfl
            have hslice' :
                (ProtoChainSliceOwn m.Block rcBufPtr .full
                    ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
                  ProtoChainOwn m.Block chPtr .full (ProtoChainData.ofReceiverChain rc') ∗
                  ProtoChainSliceOwn m.Block (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
                    ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1))) =
                ProtoChainSliceOwn m.Block rcBufPtr .full
                  (rs'.receiverChains.map .ofReceiverChain) := by
              rw [show rs'.receiverChains.map ProtoChainData.ofReceiverChain =
                  (rs.receiverChains.map ProtoChainData.ofReceiverChain).set idx
                    (ProtoChainData.ofReceiverChain rc') by dsimp only [rs']; rw [List.map_set]]
              simpa only [chPtr, sepConj_assoc] using
                protoChainSliceOwn_set m.Block .full (rs.receiverChains.map .ofReceiverChain)
                  rcBufPtr idx (ProtoChainData.ofReceiverChain rc') (by simp [hidxLt])
            have hrsLen' : rs'.receiverChains.length = rs.receiverChains.length := by
              dsimp only [rs']; simp
            have hpk := pack_ratchetState_full m.Block rsPtr rs' rsPad rcCap rcBufPtr
              hrsBd hrsPad hrcVecBd (by rw [hrsLen']; exact hrcLenLe) hrcCap63 hrc104_63
              hrcBufNe hrcBufAl hrcBufBd
            simp only [hrcCapNe0, ↓reduceIte, hrsLen'] at hpk
            have hresOwn :
                (ptsTo sretPtr .full (leBytes32 1#32) ∗ ptsTo (sretPtr + 4#64) .full sPad4 ∗
                  ptsTo (sretPtr + 8#64) .full (leBytes64 32#64) ∗
                  ptsTo (sretPtr + 16#64) .full (leBytes64 seedBufPtr) ∗
                  ptsTo (sretPtr + 24#64) .full (leBytes64 32#64) ∗
                  ptsTo seedBufPtr .full (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) ∗
                  m.Block seedBufPtr 32 ∗ ptsTo (sretPtr + 32#64) .full (leBytes32 ck.index) ∗
                  ptsTo (sretPtr + 36#64) .full sTail52) ⊢
                ConsumeMessageKeyResultOwn m.Block sretPtr .full
                  (.ok (MessageKeyGenVal.seed (ck.messageKeys F))) := by
              dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
              refine Entails.trans ?_ (sepExists_intro _ sPad4)
              refine Entails.trans ?_ (sepExists_intro _ sTail52)
              refine pure_sepConj_intro_left ⟨hsretAl, hsret88, hsPad4, hsTail52⟩ ?_
              have hv := pack_rustVecU8_tight32 m.Block (sretPtr + 8#64) seedBufPtr
                (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32
                (by bv_omega) hseedNe hseedBd
              simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU32] at hv ⊢
              sep_rw [hv]; sep_perm
            have heval : bug22ConsumeMkEval F theirEk ck ck.index msgType rs =
                (.ok (ck.messageKeys F), rs') := by
              unfold bug22ConsumeMkEval; simp only [↓reduceIte, hidx, hrc]; rfl
            have hpost_k :
                (ConsumeMessageKeyResultOwn m.Block sretPtr .full
                    (.ok (MessageKeyGenVal.seed (ck.messageKeys F))) ∗
                  RatchetStateOwn m.Block rsPtr .full rs' ∗
                  PublicKeyAt theirEkPtr dqEk theirEk ∗
                  ptsTo ckPtr .full (keyToBytes32 ck.key) ∗
                  ptsToU32 (ckPtr + 32#64) .full ck.index ∗
                  ptsTo addrStrPtr dqAddr addrStr ∗
                  m.Heap (physAvail - mallocPhysCost 32 - mallocPhysCost 32)
                    (slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 32)) ⊢
                |==> matchGprList 0 [] fun _ =>
                  postFn sretPtr [rsPtr, theirEkPtr, ckPtr, x3, x4, addrStrPtr,
                    BitVec.ofNat 64 addrStr.length] := by
              refine Entails.trans (Q := (|==> ptsToUninit ckPtr 36) ∗ _)
                (Entails.trans (by sep_perm) (sepConj_mono_left _ (demote_chainKeyAt ckPtr ck)))
                (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
              dsimp only [matchGprList, postFn]
              rw [heval]; dsimp only [Except.map]
              refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 32 - mallocPhysCost 32))
              refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 32))
              exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
            have hab0_reclaim :
                (ptsToUninit (ab 0) 124 ∗
                  ptsTo (ab 0 + 124#64) .full (leBytes32 ck.index) ∗
                  ptsTo (ab 0 + 128#64) .full (leBytes64 addrStrPtr) ∗
                  ptsTo (ab 0 + 136#64) .full (leBytes64 (BitVec.ofNat 64 addrStr.length)) ∗
                  ptsToUninit (ab 0 + 144#64) 4 ∗
                  ptsTo (ab 0 + 148#64) .full (leBytes32 ck.index) ∗
                  ptsTo (ab 0 + 152#64) .full (leBytes64 0#64) ∗
                  ptsTo (ab 0 + 160#64) .full [messageKeySeed] ∗
                  ptsToUninit (ab 0 + 161#64) 95 ∗
                  ptsTo (ab 0 + 256#64) .full (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) ∗
                  ptsToUninit (ab 0 + 288#64) 96) ⊢
                |==> ptsToUninit (ab 0) 384 := by
              have f1 := ptsTo_uninit_of_full (ab 0 + 124#64) (leBytes32 ck.index)
              have f2 := ptsTo_uninit_of_full (ab 0 + 128#64) (leBytes64 addrStrPtr)
              have f3 := ptsTo_uninit_of_full (ab 0 + 136#64) (leBytes64 (BitVec.ofNat 64 addrStr.length))
              have f4 := ptsTo_uninit_of_full (ab 0 + 148#64) (leBytes32 ck.index)
              have f5 := ptsTo_uninit_of_full (ab 0 + 152#64) (leBytes64 0#64)
              have f6 := ptsTo_uninit_of_full (ab 0 + 160#64) [messageKeySeed]
              have f7 : ptsTo (ab 0 + 256#64) .full
                  (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) ⊢ |==> ptsToUninit (ab 0 + 256#64) 32 :=
                hhm32 ▸ ptsTo_uninit_of_full (ab 0 + 256#64) _
              refine Entails.trans (bupd_pair (AtomSep.bupd_intro _)
                (bupd_pair f1 (bupd_pair f2 (bupd_pair f3 (bupd_pair (AtomSep.bupd_intro _)
                  (bupd_pair f4 (bupd_pair f5 (bupd_pair f6 (bupd_pair (AtomSep.bupd_intro _)
                    (bupd_pair f7 (AtomSep.bupd_intro _))))))))))) (bupd_mono ?_)
              rw [show (384 : Nat) = 124 + (4 + (8 + (8 + (4 + (4 + (8 + (1 + (95 + (32 + 96))))))))) from rfl]
              repeat rw [ptsToUninit_add (by decide +kernel)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_singleton,
                AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length]
              exact Entails.rfl
            refine Entails.trans (Q :=
                (|==> ptsToUninit (ab 0) 384) ∗
                (|==> matchGprList 0 [] fun _ =>
                  postFn sretPtr [rsPtr, theirEkPtr, ckPtr, x3, x4, addrStrPtr,
                    BitVec.ofNat 64 addrStr.length])) ?_
              (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
            · sep_rw [Entails.of_eq hhm_rejoin, Entails.of_eq hseed_rejoin,
                hnewOptCk, hchOwn', Entails.of_eq hslice', hpk, hresOwn]
              refine Entails.trans (by sep_perm) (sepConj_mono hab0_reclaim hpost_k)
            · exact sepConj_mono_left _
                (pure_sepConj_intro_left hab0_bd
                  (by change ptsToUninit (ab 0) 384 ⊢ ptsToUninit (ab 0) 384 ∗ emp; sep_cancel))
          | _ => exact AtomSep.pure_sepConj_elim_left False.elim
        | _ => exact AtomSep.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w _ => cases w <;> exact AtomSep.pure_sepConj_elim_left False.elim
        | _ => exact AtomSep.pure_sepConj_elim_left False.elim
    cases hckOld : (ProtoChainData.ofReceiverChain rc).chainKey with
    | none =>
      refine Entails.trans (Q := OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full none ∗ _) (by sep_perm) ?_
      unfold OptProtoChainKeyOwn
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun oldTail => ?_
      rw [sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_hOldBd, hOldLen⟩ => ?_
      prog_enter
      prog_steps_block
      rw [show vecNoneNicheWord.slt 1#64 = true by decide +kernel, hchAddr]
      simp only [↓reduceIte]
      have hp := pack28_none (chPtr + 72#64) oldTail hOldLen
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
      refine Entails.trans (by sep_rw [Entails.of_eq hp]; sep_cancel)
        (hcont (leBytes64 vecNoneNicheWord ++ oldTail.take 20) (oldTail.drop 20)
          (by simp [hOldLen]) (by simp [hOldLen]))
    | some oldCk =>
      refine Entails.trans (Q := OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full (some oldCk) ∗ _)
        (by sep_perm) ?_
      unfold OptProtoChainKeyOwn
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun oldPad => ?_
      rw [sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_hOldBd, hOldPad⟩ => ?_
      refine Entails.trans (Q := RustVecU8Own m.Block (chPtr + 72#64) .full oldCk.key ∗ _)
        (by sep_perm) ?_
      rw [rustVecU8Own_full_open m.Block (chPtr + 72#64) oldCk.key]
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun oldCap => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun oldBufPtr => ?_
      rw [sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_hOldV, hOldLe, hOldCap63, hOldNe, _hOldBufBd⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter
      prog_steps_block
      rw [hchAddr]
      by_cases hcap0 : oldCap = 0
      · subst hcap0
        rw [show (BitVec.ofNat 64 0).slt 1#64 = true by decide +kernel]
        simp only [↓reduceIte]
        have hp := pack28_some (chPtr + 72#64) (BitVec.ofNat 64 0) oldBufPtr
          (BitVec.ofNat 64 oldCk.key.length) oldCk.index
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
        refine Entails.trans (by sep_rw [Entails.of_eq hp]; sep_cancel)
          (hcont _ oldPad (by simp) hOldPad)
      · simp only [hcap0, ↓reduceIte]
        have hsltF : (BitVec.ofNat 64 oldCap).slt 1#64 = false := by
          cases h : (BitVec.ofNat 64 oldCap).slt 1#64 with
          | false => rfl
          | true => exact absurd ((slt_one_eq_true_iff hOldCap63).mp h) hcap0
        rw [hsltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter
        prog_steps_block
        refine Entails.trans (Q := (|==> ptsToUninit oldBufPtr oldCap) ∗ _)
          (Entails.trans (by sep_perm) (sepConj_mono_left _
            (bupd_reclaim_vec_buf oldBufPtr oldCk.key oldCap hOldLe (by omega))))
          (Entails.trans (bupd_frame_r _ _)
            (Entails.trans (bupd_mono ?_)
              (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch b22Prog
                (b22Ext F m theirEkPtr dqEk theirEk) {} ab (fun o _ => onExit o)
                24 6 _ _ _ _).elim_bupd))
        prog_ext_call! (b22Ext_calls_dealloc F m theirEkPtr dqEk theirEk oldBufPtr oldCap
          (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) => _
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
          ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD]
        have hp := pack28_some (chPtr + 72#64) (BitVec.ofNat 64 oldCap) oldBufPtr
          (BitVec.ofNat 64 oldCk.key.length) oldCk.index
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
        refine Entails.trans (by sep_rw [Entails.of_eq hp]; sep_cancel)
          (hcont _ oldPad (by simp) hOldPad)
  · simp at hLen

end BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
