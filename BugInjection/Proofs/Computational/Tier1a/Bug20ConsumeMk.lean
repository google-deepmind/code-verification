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
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
public import BugInjection.Proofs.Computational.Tier1a.Bug20Clone
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `Natural/Bug20` `RatchetState::consume_message_key` Proof (`Bug20ConsumeMk`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`RatchetState::consume_message_key` (`bug20ConsumeMkAtom`) under `Natural/Bug20`
when `counter < ck.index`, `theirEk` is present in `rs.receiverChains`, and the
first stored skipped message key matches `counter` with non-empty `seed`.

The bug clones the stored skipped `MessageKey` via `bug20MkCloneAtom` without
removing it from `receiverChains[idx].messageKeys`, leaving `rs` unchanged and
allowing message-key replay. Zero `Protocol*Ctx` or `ProtocolPlacementCore`
dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp bupd_frame_r bupd_mono emp emp_sepConj ptsTo ptsToU128
  ptsToU16 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_intro_left sepConj_mono_left
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.LibsignalSession (
  ChainKey MessageKeyGenerator MessageType PublicKey RatchetState ReceiverChain
  ShaCompress SignalProtocolError
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt OptProtoChainKeyOwn OptSenderChainAt ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn PublicKeyAt RatchetStateOwn RustVecU8Own
  VecProtoChainOwn VecProtoMessageKeyOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ClonedVecParts max_malloc_req_lt_pow63 pure_eq_emp
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (mkCost vecU8Cost)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ConsumeMessageKeyResultOwn FindIdxRetRegs findIdx_lt_length
  findReceiverChainIndexSpec protoChainSliceOwn_split
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (pack_ratchetState_full)
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
open BugInjection.Proofs.Computational.Tier1a.Bug20Clone (
  ProtoMessageKeyTightOwn RustVecU8TightOwn bug20MkCloneSpec
)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk (
  ratchetConsumeMessageKeySpecOf
)

/-! ## 1. Pure Mutated Evaluator & Local Bit/Byte Helpers -/

/-- Pure evaluator for `Natural/Bug20`'s mutated `consume_message_key`: on
`counter < ck.index` it returns the matching skipped key without removing it
from `receiverChains[idx].messageKeys`. -/
def bug20ConsumeMkEval (F : ShaCompress)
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

private theorem bupd_pair {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (AtomSep.sepConj_mono h1 h2) (AtomSep.bupd_sepConj C D)

private theorem b20_leBytes64_or_u32_shl32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    ext i hi'
    have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 :=
      by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  }

private theorem b20_reassemble_seed_len_bytes (wLen : BitVec 64) :
    let x11 := (wLen <<< 40) >>> 40
    let x23 := wLen >>> 24
    leBytes16 (BitVec.truncate 16 x11) ++
      [BitVec.truncate 8 (BitVec.truncate 32 x11 >>> 16)] ++
      leBytes32 (BitVec.truncate 32 x23) ++
      [BitVec.truncate 8 (x23 >>> 32)] = leBytes64 wLen := by
  dsimp only; unfold leBytes64 leBytes32 leBytes16
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    ext i hi
    have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 :=
      by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  }

private theorem b20_split_q16_3shift (wCap wPtr : BitVec 64) :
    let b01 := leBytes16 (wCap.truncate 16)
    let b2 := wCap.extractLsb' 16 8
    let x22 := (wCap >>> 24) ||| (wPtr <<< 40)
    let w23 := (wPtr >>> 24).truncate 32
    let b15 := wPtr.extractLsb' 56 8
    leBytes64 wCap ++ leBytes64 wPtr =
      b01 ++ [b2] ++ leBytes64 x22 ++ leBytes32 w23 ++ [b15] ∧
    b01 ++ [b2] ++ leBytes64 x22 = leBytes64 wCap ++ (leBytes64 wPtr).take 3 ∧
    (x22 >>> 40) ||| ((w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)) <<< 24)
      = wPtr := by
  have hb : ∀ (a b : BitVec 8), (∀ i (hi : i < 8), a[i] = b[i]) → a = b :=
    fun _ _ h => BitVec.eq_of_getElem_eq h
  refine ⟨?_, ?_, ?_⟩
  · unfold leBytes64 leBytes32 leBytes16
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true,
      true_and]
    repeat' apply And.intro
    all_goals {
      apply hb; intro i hi
      have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    }
  · unfold leBytes64 leBytes16
    simp only [List.take, List.cons_append, List.nil_append, List.cons.injEq,
      and_true, true_and]
    repeat' apply And.intro
    all_goals {
      apply hb; intro i hi
      have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    }
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hge : wCap.getLsbD (24 + (40 + i)) = false :=
      BitVec.getLsbD_of_ge wCap _ (by omega)
    by_cases h1 : i < 24
    · simp [hge, h1, show 40 + i < 64 by omega, hi]
    · by_cases h2 : i < 56
      · simp [hge, h1, show ¬ (40 + i < 64) by omega, show i - 24 < 32 by omega,
          show i - 24 < 64 by omega, show 24 + (i - 24) = i by omega, hi]
      · simp [hge, h1, show ¬ (40 + i < 64) by omega,
          show ¬ (i - 24 < 32) by omega, show 32 ≤ i - 24 by omega,
          show i - 24 - 32 < 8 by omega, show 56 + (i - 24 - 32) = i by omega,
          hi]

private theorem b20_sret_split_found (p : BitVec 64) :
    ptsToUninit p 0x58 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 0x8#64) 16 ∗
        ptsToUninit (p + 0x18#64) 2 ∗ ptsToUninit (p + 0x1a#64) 1 ∗
        ptsToUninit (p + 0x1b#64) 4 ∗ ptsToUninit (p + 0x1f#64) 1 ∗
        ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 2 ∗
        ptsToUninit (p + 0x2a#64) 1 ∗ ptsToUninit (p + 0x2b#64) 8 ∗
        ptsToUninit (p + 0x33#64) 8 ∗ ptsToUninit (p + 0x3b#64) 8 ∗
        ptsToUninit (p + 0x43#64) 1 ∗ ptsToUninit (p + 0x44#64) 4 ∗
        ptsToUninit (p + 0x48#64) 3 ∗ ptsToUninit (p + 0x4b#64) 8 ∗
        ptsToUninit (p + 0x53#64) 1 ∗ ptsToUninit (p + 0x54#64) 4) := by
  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) =
        (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun q a b h => ptsToUninit_add h
  rw [show (0x58 : Nat) = 8 + (16 + (2 + (1 + (4 + (1 + (8 + (2 + (1 +
    (8 + (8 + (8 + (1 + (4 + (3 + (8 + (1 + 4)))))))))))))))) from rfl]
  repeat (rw [sp _ _ _ (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem b20_ptsToU128_eq_pair64 (p : BitVec 64) (lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      ptsToU128 p .full
        (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) := by
  unfold ptsToU128 ptsToU64
  have hl : leBytes128 (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) =
      leBytes64 lo ++ leBytes64 hi := by
    unfold leBytes128 leBytes64
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    repeat' apply And.intro
    all_goals {
      ext i hi'
      have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    }
  rw [hl, ptsTo_append (by simp)]
  simp [AtomSep.Pure.leBytes64_length]

private theorem b20_q16_to_3shift (p : BitVec 64) (wCap wPtr : BitVec 64) :
    ptsToU128 p .full (wCap.zeroExtend 128 ||| (wPtr.zeroExtend 128 <<< 64)) =
      (ptsToU16 p .full (wCap.truncate 16) ∗
        ptsToU8 (p + 2#64) .full (wCap.extractLsb' 16 8) ∗
        ptsToU64 (p + 3#64) .full ((wCap >>> 24) ||| (wPtr <<< 40)) ∗
        ptsToU32 (p + 11#64) .full ((wPtr >>> 24).truncate 32) ∗
        ptsToU8 (p + 15#64) .full (wPtr.extractLsb' 56 8)) := by
  rw [← b20_ptsToU128_eq_pair64]
  dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
  have h0 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 wCap)
    (bs2 := leBytes64 wPtr) (by simp)
  simp only [AtomSep.Pure.leBytes64_length] at h0
  rw [← h0, (b20_split_q16_3shift wCap wPtr).1]
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes16 (wCap.truncate 16))
    (bs2 := [wCap.extractLsb' 16 8]) (by simp)
  have h2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8])
    (bs2 := leBytes64 ((wCap >>> 24) ||| (wPtr <<< 40))) (by simp)
  have h3 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8] ++
      leBytes64 ((wCap >>> 24) ||| (wPtr <<< 40)))
    (bs2 := leBytes32 ((wPtr >>> 24).truncate 32)) (by simp)
  have h4 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8] ++
      leBytes64 ((wCap >>> 24) ||| (wPtr <<< 40)) ++
      leBytes32 ((wPtr >>> 24).truncate 32))
    (bs2 := [wPtr.extractLsb' 56 8]) (by simp)
  simp only [List.length_append, AtomSep.Pure.leBytes16_length,
    List.length_singleton, AtomSep.Pure.leBytes64_length,
    AtomSep.Pure.leBytes32_length, Nat.reduceAdd] at h1 h2 h3 h4
  rw [h4, h3, h2, h1]; sep_perm

private theorem b20_3shift_to_wCap_tail3 (p : BitVec 64)
    (wCap wPtr : BitVec 64) :
    (ptsToU16 p .full (wCap.truncate 16) ∗
      ptsToU8 (p + 2#64) .full (wCap.extractLsb' 16 8) ∗
      ptsToU64 (p + 3#64) .full ((wCap >>> 24) ||| (wPtr <<< 40))) =
      (ptsToU64 p .full wCap ∗
        ptsTo (p + 8#64) .full ((leBytes64 wPtr).take 3)) := by
  dsimp only [ptsToU64, ptsToU16, ptsToU8]
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes16 (wCap.truncate 16))
    (bs2 := [wCap.extractLsb' 16 8]) (by simp)
  have h2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes16 (wCap.truncate 16) ++ [wCap.extractLsb' 16 8])
    (bs2 := leBytes64 ((wCap >>> 24) ||| (wPtr <<< 40))) (by simp)
  have h3 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 wCap) (bs2 := (leBytes64 wPtr).take 3) (by simp)
  simp only [List.length_append, AtomSep.Pure.leBytes16_length,
    List.length_singleton, AtomSep.Pure.leBytes64_length, Nat.reduceAdd] at h1 h2 h3
  rw [← h3, ← (b20_split_q16_3shift wCap wPtr).2.1, h2, h1]; sep_perm

private theorem b20_unpack_tight_nil (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) :
    RustVecU8TightOwn block p [] ⊢
      ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗
        ptsToU64 (p + 16#64) .full 0#64 := by
  unfold RustVecU8TightOwn ClonedVecParts
  refine AtomSep.sepExists_elim fun b => AtomSep.pure_sepConj_elim_left fun ⟨_, hb⟩ => ?_
  have hb1 : b = 1#64 := hb rfl
  subst hb1
  simp only [List.length_nil, ↓reduceIte]
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl)))) ?_
  simp only [AtomSep.sepConj_emp]; exact Entails.rfl

private theorem b20_unpack_tight_gen (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (k : MessageKeyGenerator) (hkSeedNz : k.seed.length ≠ 0) :
    ProtoMessageKeyTightOwn block ptr (ProtoMessageKeyData.ofGenerator k) ⊢
      ∃ₛ (clPad : List (BitVec 8)) (sBuf : BitVec 64),
        ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ clPad.length = 4 ∧
          sBuf ≠ 0#64 ∧ sBuf.toNat + k.seed.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗
        ptsToU64 (ptr + 16#64) .full 0#64 ∗
        ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 (ptr + 32#64) .full 1#64 ∗
        ptsToU64 (ptr + 40#64) .full 0#64 ∗
        ptsToU64 (ptr + 48#64) .full 0#64 ∗ ptsToU64 (ptr + 56#64) .full 1#64 ∗
        ptsToU64 (ptr + 64#64) .full 0#64 ∗
        ptsToU64 (ptr + 72#64) .full (BitVec.ofNat 64 k.seed.length) ∗
        ptsToU64 (ptr + 80#64) .full sBuf ∗
        ptsToU64 (ptr + 88#64) .full (BitVec.ofNat 64 k.seed.length) ∗
        ptsTo sBuf .full k.seed ∗ block sBuf k.seed.length ∗
        ptsToU32 (ptr + 96#64) .full k.counter ∗
        ptsTo (ptr + 100#64) .full clPad := by
  unfold ProtoMessageKeyTightOwn ProtoMessageKeyData.ofGenerator
  dsimp only
  refine AtomSep.sepExists_elim fun clPad =>
    AtomSep.pure_sepConj_elim_left fun ⟨hbd, hpl⟩ => ?_
  have h1 := b20_unpack_tight_nil block ptr
  have h2 := b20_unpack_tight_nil block (ptr + 24#64)
  have h3 := b20_unpack_tight_nil block (ptr + 48#64)
  have h4 : RustVecU8TightOwn block (ptr + 72#64) k.seed ⊢
      ∃ₛ sBuf : BitVec 64,
        ⌜sBuf ≠ 0#64 ∧ sBuf.toNat + k.seed.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ptr + 72#64) .full (BitVec.ofNat 64 k.seed.length) ∗
        ptsToU64 (ptr + 80#64) .full sBuf ∗
        ptsToU64 (ptr + 88#64) .full (BitVec.ofNat 64 k.seed.length) ∗
        ptsTo sBuf .full k.seed ∗ block sBuf k.seed.length := by
    unfold RustVecU8TightOwn ClonedVecParts
    refine AtomSep.sepExists_elim fun sBuf =>
      AtomSep.pure_sepConj_elim_left fun _ => ?_
    simp only [hkSeedNz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _
        (AtomSep.pure_sepConj_elim_left fun ⟨_, hne, hsb⟩ =>
          pure_sepConj_intro_left
            (φ := sBuf ≠ 0#64 ∧ sBuf.toNat + k.seed.length ≤ 2 ^ 64)
            ⟨hne, hsb⟩ Entails.rfl)))) ?_
    refine Entails.trans ?_ (sepExists_intro _ sBuf)
    sep_perm
  have hcomb :
      (RustVecU8TightOwn block ptr [] ∗
        RustVecU8TightOwn block (ptr + 24#64) [] ∗
        RustVecU8TightOwn block (ptr + 48#64) [] ∗
        RustVecU8TightOwn block (ptr + 72#64) k.seed ∗
        ptsToU32 (ptr + 96#64) .full k.counter ∗
        ptsTo (ptr + 100#64) .full clPad) ⊢
      (∃ₛ sBuf : BitVec 64,
        ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ clPad.length = 4 ∧
          sBuf ≠ 0#64 ∧ sBuf.toNat + k.seed.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗
        ptsToU64 (ptr + 16#64) .full 0#64 ∗
        ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 (ptr + 32#64) .full 1#64 ∗
        ptsToU64 (ptr + 40#64) .full 0#64 ∗
        ptsToU64 (ptr + 48#64) .full 0#64 ∗ ptsToU64 (ptr + 56#64) .full 1#64 ∗
        ptsToU64 (ptr + 64#64) .full 0#64 ∗
        ptsToU64 (ptr + 72#64) .full (BitVec.ofNat 64 k.seed.length) ∗
        ptsToU64 (ptr + 80#64) .full sBuf ∗
        ptsToU64 (ptr + 88#64) .full (BitVec.ofNat 64 k.seed.length) ∗
        ptsTo sBuf .full k.seed ∗ block sBuf k.seed.length ∗
        ptsToU32 (ptr + 96#64) .full k.counter ∗
        ptsTo (ptr + 100#64) .full clPad) := by
    refine Entails.trans (AtomSep.sepConj_mono h1 (AtomSep.sepConj_mono h2
      (AtomSep.sepConj_mono h3 (AtomSep.sepConj_mono_left _ h4)))) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans
      (by sep_perm : _ ⊢
        (∃ₛ sBuf : BitVec 64,
          ⌜sBuf ≠ 0#64 ∧ sBuf.toNat + k.seed.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ptr + 72#64) .full (BitVec.ofNat 64 k.seed.length) ∗
          ptsToU64 (ptr + 80#64) .full sBuf ∗
          ptsToU64 (ptr + 88#64) .full (BitVec.ofNat 64 k.seed.length) ∗
          ptsTo sBuf .full k.seed ∗ block sBuf k.seed.length) ∗
        (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗
          ptsToU64 (ptr + 16#64) .full 0#64 ∗
          ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 (ptr + 32#64) .full 1#64 ∗
          ptsToU64 (ptr + 40#64) .full 0#64 ∗
          ptsToU64 (ptr + 48#64) .full 0#64 ∗ ptsToU64 (ptr + 56#64) .full 1#64 ∗
          ptsToU64 (ptr + 64#64) .full 0#64 ∗
          ptsToU32 (ptr + 96#64) .full k.counter ∗
          ptsTo (ptr + 100#64) .full clPad)) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun sBuf => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hne, hsb⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ sBuf)
    exact pure_sepConj_intro_left ⟨hbd, hpl, hne, hsb⟩ (by sep_perm)
  exact Entails.trans hcomb
    (sepExists_intro (fun clPad => ∃ₛ sBuf : BitVec 64,
      ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ clPad.length = 4 ∧
        sBuf ≠ 0#64 ∧ sBuf.toNat + k.seed.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗
      ptsToU64 (ptr + 16#64) .full 0#64 ∗
      ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 (ptr + 32#64) .full 1#64 ∗
      ptsToU64 (ptr + 40#64) .full 0#64 ∗
      ptsToU64 (ptr + 48#64) .full 0#64 ∗ ptsToU64 (ptr + 56#64) .full 1#64 ∗
      ptsToU64 (ptr + 64#64) .full 0#64 ∗
      ptsToU64 (ptr + 72#64) .full (BitVec.ofNat 64 k.seed.length) ∗
      ptsToU64 (ptr + 80#64) .full sBuf ∗
      ptsToU64 (ptr + 88#64) .full (BitVec.ofNat 64 k.seed.length) ∗
      ptsTo sBuf .full k.seed ∗ block sBuf k.seed.length ∗
      ptsToU32 (ptr + 96#64) .full k.counter ∗
      ptsTo (ptr + 100#64) .full clPad) clPad)

private theorem b20_ofNat64_ne_zero {n : Nat} (h0 : n ≠ 0)
    (h63 : n < 2 ^ 63) : (BitVec.ofNat 64 n == 0#64) = false := by
  have hne : BitVec.ofNat 64 n ≠ 0#64 := by
    intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact h0 ht
  simp [hne]

/-! ## 2. Callee Table & ABI Bridge -/

private def b20Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl bug20ConsumeMkMachCFG.symSigs [
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False,
    fun spec => ∃ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      spec = VDec.Lift.abiCallSpec 3 2
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk),
    fun _ => False, fun _ => False,
    fun spec => ∃ dstPtr srcPtr dq mk pa sa,
      spec = VDec.Lift.abiCallSpec 2 1
        (bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa
          m.mallocStackNeed),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False
  ]

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine VDec.IR.IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem b20_packArgsAux_len :
    ∀ (n : Nat) (r : MachineRegs) (i : Nat) (vs : List VDec.IR.Val) (rb : MachineRegs),
      VDec.Lift.packArgsAux r i n vs = some rb → vs.length = n
  | 0, _, _, [], _, _ => rfl
  | 0, _, _, _ :: _, _, h => by simp [VDec.Lift.packArgsAux] at h
  | n + 1, _, _, [], _, h => by simp [VDec.Lift.packArgsAux] at h
  | n + 1, _, _, v :: vs, _, h => by
    cases v <;> simp only [VDec.Lift.packArgsAux] at h
    · cases h
    · exact congrArg Nat.succ (b20_packArgsAux_len n _ _ vs _ h)
    · cases h
    · cases h

private theorem b20_irFnOkAllocaBounds_abiSret7
    {callees : VDec.IR.CalleeEnv} {spec : AbiSpec}
    (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6,
      VDec.IR.AllocaBaseBoundsOk bug20ConsumeMkIR.allocas ab →
      VDec.IR.IRReaches bug20ConsumeMkIR callees ab
        (fun rv =>
          VDec.Lift.abiCallPostSret spec
            [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5,
             .i64 a6] 0 rv ∗
          VDec.IR.allocasUninit ab bug20ConsumeMkIR.allocas 0)
        0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5,
           .i64 a6]
        (spec.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3,
                    x4 := a4, x5 := a5, x6 := a6 } ∗
          VDec.IR.allocasUninit ab bug20ConsumeMkIR.allocas 0)
        (tailPost := VDec.Lift.abiCallPostSret spec
          [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5,
           .i64 a6] 0)) :
    VDec.IR.IRFnOkAllocaBounds bug20ConsumeMkIR callees
      (VDec.Lift.abiCallSpecSret 7 0 spec) := by
  intro ab args hab
  cases hpack : VDec.Lift.packArgsSret 7 args with
  | none =>
    dsimp only [VDec.Lift.abiCallSpecSret, VDec.Lift.abiCallPreSret]; rw [hpack]
    exact VDec.IR.IRReaches.pure_left False.elim
  | some rb =>
    rcases args with _ | ⟨v8, rest⟩
    · simp [VDec.Lift.packArgsSret] at hpack
    · cases v8 <;> try (simp [VDec.Lift.packArgsSret] at hpack)
      have hlen : rest.length = 7 := b20_packArgsAux_len 7 _ 0 rest rb hpack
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

private theorem b20_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (mcs : Nat)
    (hmcs : Nat.max 384 (112 + m.mallocStackNeed) ≤ mcs)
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
    VDec.Lift.CalleeAbiEnv onExit bug20ConsumeMkAtom pl ctx mcs
      bug20ConsumeMkMachCFG.symSigs (b20Callees m)
      bug20ConsumeMkMachCFG.sretSyms := by
  refine VDec.Lift.calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 5 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨bufPtr, theirEkPtr, dqRs, dqEk, rcs, theirEk, hs⟩ =>
          ⟨findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
            theirEk, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
            by dsimp [findReceiverChainIndexSpec]; exact Nat.le_trans (Nat.le_max_left _ _) hmcs,
            hfind bufPtr theirEkPtr dqRs dqEk rcs theirEk⟩
  | 8 =>
      cases h
      exact VDec.Lift.calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨dstPtr, srcPtr, dq, mk, pa, sa, hs⟩ =>
          ⟨bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa
            m.mallocStackNeed, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
            by dsimp [bug20MkCloneSpec]; exact Nat.le_trans (Nat.le_max_right _ _) hmcs,
            hclone dstPtr srcPtr dq mk pa sa⟩
  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
      cases h; exact VDec.Lift.calleeEntryOk_data
  | _ + 30 => cases h

/-! ## 3. Shared Tail `B14 → B15 → B16 → B60` -/

set_option maxHeartbeats 600000 in
private theorem b20_sret_tail_b14 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr sBuf : BitVec 64) (k : MessageKeyGenerator) (sCap : Nat)
    (v7 v8 : BitVec 64) (tail3 : List (BitVec 8))
    (ab : VDec.IR.AllocaId → BitVec 64)
    (post tailPost : List VDec.IR.Val → SepProp) (R : SepProp)
    (htail3 : tail3.length = 3)
    (hsCap_ne0 : sCap ≠ 0) (hsLe : k.seed.length ≤ sCap)
    (hs63 : sCap < 2 ^ 63) (hsNe : sBuf ≠ 0#64)
    (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗
        ptsToUninit (ab 0) 332 ∗ R ⊢ post []) :
    let wCap := BitVec.ofNat 64 sCap
    let wLen := BitVec.ofNat 64 k.seed.length
    let x22 := (wCap >>> 24) ||| (sBuf <<< 40)
    let w23 := (sBuf >>> 24).truncate 32
    let b15 := sBuf.extractLsb' 56 8
    VDec.IR.IRReaches bug20ConsumeMkIR (b20Callees m) ab post 14
      [.i64 (wLen <<< 40), .i64 (x22 >>> 40),
       .i64 (w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)),
       .i64 1#64, .i64 sretPtr, .i64 (wLen >>> 24),
       .i64 (k.counter.zeroExtend 64), .i64 v7, .i64 v8]
      (ptsToUninit sretPtr 0x58 ∗
        ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 32 ∗
        ptsToUninit (ab 0 + 44#64) 128 ∗ ptsToUninit (ab 0 + 172#64) 32 ∗
        ptsToU64 (ab 0 + 204#64) .full wCap ∗
        ptsTo (ab 0 + 212#64) .full tail3 ∗
        ptsToUninit (ab 0 + 215#64) 117 ∗
        ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length)
          (sCap - k.seed.length) ∗
        m.Block sBuf sCap ∗ R) tailPost := by
  intro wCap wLen x22 w23 b15
  have hsp32 : ptsToUninit (ab 0 + 12#64) 32 =
      (ptsToUninit (ab 0 + 12#64) 8 ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
        ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 36#64) 8) := by
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) =
          (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun q a b h => ptsToUninit_add h
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl]
    repeat (rw [sp _ _ _ (by decide)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp172 : ptsToUninit (ab 0 + 172#64) 32 =
      (ptsToUninit (ab 0 + 172#64) 7 ∗ ptsToUninit (ab 0 + 179#64) 1 ∗
        ptsToUninit (ab 0 + 180#64) 8 ∗ ptsToUninit (ab 0 + 188#64) 1 ∗
        ptsToUninit (ab 0 + 189#64) 7 ∗ ptsToUninit (ab 0 + 196#64) 2 ∗
        ptsToUninit (ab 0 + 198#64) 1 ∗ ptsToUninit (ab 0 + 199#64) 5) := by
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) =
          (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun q a b h => ptsToUninit_add h
    rw [show (32 : Nat) = 7 + (1 + (8 + (1 + (7 + (2 + (1 + 5)))))) from rfl]
    repeat (rw [sp _ _ _ (by decide)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine VDec.IR.IRReaches.conseq
    (by rw [hsp32, hsp172, b20_sret_split_found sretPtr]; exact Entails.rfl) ?_
  ir_materialize_uninit (ab 0 + 12#64) g12 hg12
  ir_materialize_uninit (ab 0 + 20#64) g20 hg20
  ir_materialize_uninit (ab 0 + 28#64) g28 hg28
  ir_materialize_uninit (ab 0 + 36#64) g36 hg36
  ir_materialize_uninit (ab 0 + 172#64) g172 hg172
  ir_materialize_uninit (ab 0 + 180#64) g180 hg180
  ir_materialize_uninit (ab 0 + 188#64) g188 hg188
  ir_materialize_uninit (ab 0 + 196#64) g196 hg196
  ir_materialize_uninit (ab 0 + 198#64) g198 hg198
  have h12 : ptsTo (ab 0 + 12#64) .full g12 =
      ptsToU64 (ab 0 + 12#64) .full (word64OfBytesLE g12 0) := by
    unfold ptsToU64; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have h20 : ptsTo (ab 0 + 20#64) .full g20 =
      ptsToU64 (ab 0 + 20#64) .full (word64OfBytesLE g20 0) := by
    unfold ptsToU64; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have h28 : ptsTo (ab 0 + 28#64) .full g28 =
      ptsToU64 (ab 0 + 28#64) .full (word64OfBytesLE g28 0) := by
    unfold ptsToU64; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have h36 : ptsTo (ab 0 + 36#64) .full g36 =
      ptsToU64 (ab 0 + 36#64) .full (word64OfBytesLE g36 0) := by
    unfold ptsToU64; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  ir_sep_rw [h12, h20, h28, h36]
  ir_blk bug20ConsumeMk_ir_14
  ir_branch_bv heq2
  · exfalso; revert heq2; decide
  have hg172_sp1 : ptsTo (ab 0 + 172#64) .full g172 =
      (ptsTo (ab 0 + 172#64) .full (g172.take 4) ∗
        ptsTo (ab 0 + 176#64) .full (g172.drop 4)) := by
    have ha := ptsTo_append (addr := ab 0 + 172#64) (dq := .full)
      (bs1 := g172.take 4) (bs2 := g172.drop 4) (by simp [hg172])
    simp only [List.take_append_drop, List.length_take, hg172,
      show min 4 7 = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at ha
    exact ha
  have hg172_sp2 : ptsTo (ab 0 + 172#64) .full g172 =
      (ptsTo (ab 0 + 172#64) .full (g172.take 3) ∗
        ptsTo (ab 0 + 175#64) .full (g172.drop 3)) := by
    have ha := ptsTo_append (addr := ab 0 + 172#64) (dq := .full)
      (bs1 := g172.take 3) (bs2 := g172.drop 3) (by simp [hg172])
    simp only [List.take_append_drop, List.length_take, hg172,
      show min 3 7 = 3 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at ha
    exact ha
  have hsbuf_eq :
      (x22 >>> 40) |||
        ((w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)) <<< 24) = sBuf :=
    (b20_split_q16_3shift wCap sBuf).2.2
  ir_sep_rw [hg172_sp1]
  refine VDec.IR.IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, bug20ConsumeMk_ir_15]
  ir_steps
  have hg172_resplit :
      (ptsTo (ab 0 + 172#64) .full (g172.take 4) ∗
        ptsTo (ab 0 + 176#64) .full (g172.drop 4)) ⊢
      (ptsTo (ab 0 + 172#64) .full (g172.take 3) ∗
        ptsTo (ab 0 + 175#64) .full (g172.drop 3)) :=
    Entails.of_eq (hg172_sp1.symm.trans hg172_sp2)
  ir_sep_apply hg172_resplit
  ir_steps
  ir_blk bug20ConsumeMk_ir_16
  have hfg_ab :
      (ptsToUninit (ab 0) 12 ∗
        ptsTo (ab 0 + 12#64) .full g12 ∗ ptsTo (ab 0 + 20#64) .full g20 ∗
        ptsTo (ab 0 + 28#64) .full g28 ∗ ptsTo (ab 0 + 36#64) .full g36 ∗
        ptsToUninit (ab 0 + 44#64) 128 ∗
        ptsTo (ab 0 + 172#64) .full (g172.take 3) ∗
        ptsTo (ab 0 + 175#64) .full (g172.drop 3) ∗
        ptsToUninit (ab 0 + 179#64) 1 ∗ ptsTo (ab 0 + 180#64) .full g180 ∗
        ptsTo (ab 0 + 188#64) .full g188 ∗ ptsToUninit (ab 0 + 189#64) 7 ∗
        ptsTo (ab 0 + 196#64) .full g196 ∗ ptsTo (ab 0 + 198#64) .full g198 ∗
        ptsToUninit (ab 0 + 199#64) 5 ∗
        ptsToU64 (ab 0 + 204#64) .full wCap ∗
        ptsTo (ab 0 + 212#64) .full tail3 ∗
        ptsToUninit (ab 0 + 215#64) 117) ⊢
      |==> ptsToUninit (ab 0) 332 := by
    have fg := fun (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
        (hl : bs.length = n) =>
      (hl ▸ ptsTo_uninit_of_full p bs : ptsTo p .full bs ⊢ |==> ptsToUninit p n)
    have h172f :
        (ptsTo (ab 0 + 172#64) .full (g172.take 3) ∗
          ptsTo (ab 0 + 175#64) .full (g172.drop 3)) ⊢
        |==> ptsToUninit (ab 0 + 172#64) 7 := by
      rw [← hg172_sp2]; exact fg _ g172 7 hg172
    have hall := bupd_pair (fg (ab 0 + 12#64) g12 8 hg12)
      (bupd_pair (fg (ab 0 + 20#64) g20 8 hg20)
      (bupd_pair (fg (ab 0 + 28#64) g28 8 hg28)
      (bupd_pair (fg (ab 0 + 36#64) g36 8 hg36)
      (bupd_pair h172f
      (bupd_pair (fg (ab 0 + 180#64) g180 8 hg180)
      (bupd_pair (fg (ab 0 + 188#64) g188 1 hg188)
      (bupd_pair (fg (ab 0 + 196#64) g196 2 hg196)
      (bupd_pair (fg (ab 0 + 198#64) g198 1 hg198)
      (bupd_pair (fg (ab 0 + 204#64) (leBytes64 wCap) 8 (by simp))
        (fg (ab 0 + 212#64) tail3 3 htail3))))))))))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hall)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit q (a + b) =
          (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      fun q a b h => ptsToUninit_add h
    conv => rhs; rw [show (332 : Nat) = 12 + (32 + (128 + (32 + (8 + (3 + 117))))) from rfl]
    repeat (conv => rhs; rw [sp _ _ _ (by decide)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hsp32, hsp172]; sep_perm
  ir_sep_rw [← h12, ← h20, ← h28, ← h36]
  ir_sep_apply hfg_ab
  ir_blk bug20ConsumeMk_ir_60
  refine Entails.trans ?_ hret
  have hlen8 :
      (ptsToU16 (sretPtr + 0x18#64) .full
          (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ∗
        ptsToU8 (sretPtr + 0x1a#64) .full
          (BitVec.truncate 8
            (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)) ∗
        ptsToU32 (sretPtr + 0x1b#64) .full (BitVec.truncate 32 (wLen >>> 24)) ∗
        ptsToU8 (sretPtr + 0x1f#64) .full
          (BitVec.truncate 8 ((wLen >>> 24) >>> 32))) =
      ptsToU64 (sretPtr + 0x18#64) .full wLen := by
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    rw [← b20_reassemble_seed_len_bytes wLen]
    have h1 := ptsTo_append (addr := sretPtr + 0x18#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)))
      (bs2 := [BitVec.truncate 8
        (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)]) (by simp)
    have h2 := ptsTo_append (addr := sretPtr + 0x18#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
        [BitVec.truncate 8
          (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)])
      (bs2 := leBytes32 (BitVec.truncate 32 (wLen >>> 24))) (by simp)
    have h3 := ptsTo_append (addr := sretPtr + 0x18#64) (dq := .full)
      (bs1 := leBytes16 (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ++
        [BitVec.truncate 8
          (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)] ++
        leBytes32 (BitVec.truncate 32 (wLen >>> 24)))
      (bs2 := [BitVec.truncate 8 ((wLen >>> 24) >>> 32)]) (by simp)
    simp only [List.length_append, AtomSep.Pure.leBytes16_length,
      List.length_singleton, AtomSep.Pure.leBytes32_length, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    rw [h3, h2, h1]; sep_perm
  have h0_sp : ∀ (a b : BitVec 32) (p : BitVec 64),
      ptsToU64 p .full (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
        (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
    intro a b p; dsimp only [ptsToU64, ptsToU32]
    rw [b20_leBytes64_or_u32_shl32]
    have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 a)
      (bs2 := leBytes32 b) (by simp)
    simpa only [AtomSep.Pure.leBytes32_length] using ha
  have hctr32 : (k.counter.zeroExtend 64).truncate 32 = k.counter := by bv_omega
  have hsvec :
      (ptsToU64 (sretPtr + 0x8#64) .full wCap ∗
        ptsToU64 ((sretPtr + 0x8#64) + 8#64) .full sBuf ∗
        ptsToU64 (sretPtr + 0x18#64) .full wLen ∗
        ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length)
          (sCap - k.seed.length) ∗ m.Block sBuf sCap) ⊢
      RustVecU8Own m.Block (sretPtr + 8#64) .full k.seed := by
    dsimp only [RustVecU8Own, wCap, wLen]
    refine Entails.trans ?_ (sepExists_intro _ sCap)
    refine Entails.trans ?_ (sepExists_intro _ sBuf)
    simp only [hsCap_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hsLe, hs63, hsNe, hsBnd⟩, emp_sepConj]
    sep_perm
  have htail52 : ∀ (b24 : BitVec 32) (b28 : BitVec 16) (b2a : BitVec 8)
      (b2b b33 b3b : BitVec 64) (b43 : BitVec 8) (b44 : List (BitVec 8))
      (b47 : BitVec 32) (b4b : BitVec 64) (b53 : BitVec 8) (b54 : BitVec 32),
      b44.length = 3 →
      ∃ tail52 : List (BitVec 8), tail52.length = 52 ∧
      (ptsToU32 (sretPtr + 0x24#64) .full b24 ∗
        ptsToU16 (sretPtr + 0x28#64) .full b28 ∗
        ptsToU8 (sretPtr + 0x2a#64) .full b2a ∗
        ptsToU64 (sretPtr + 0x2b#64) .full b2b ∗
        ptsToU64 (sretPtr + 0x33#64) .full b33 ∗
        ptsToU64 (sretPtr + 0x3b#64) .full b3b ∗
        ptsToU8 (sretPtr + 0x43#64) .full b43 ∗
        ptsTo (sretPtr + 0x44#64) .full b44 ∗
        ptsToU32 (sretPtr + 0x47#64) .full b47 ∗
        ptsToU64 (sretPtr + 0x4b#64) .full b4b ∗
        ptsToU8 (sretPtr + 0x53#64) .full b53 ∗
        ptsToU32 (sretPtr + 0x54#64) .full b54) =
      ptsTo (sretPtr + 0x24#64) .full tail52 := by
    intro b24 b28 b2a b2b b33 b3b b43 b44 b47 b4b b53 b54 hb44
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    refine ⟨leBytes32 b24 ++ (leBytes16 b28 ++ ([b2a] ++ (leBytes64 b2b ++
      (leBytes64 b33 ++ (leBytes64 b3b ++ ([b43] ++ (b44 ++ (leBytes32 b47 ++
        (leBytes64 b4b ++ ([b53] ++ leBytes32 b54)))))))))),
      by simp [hb44], ?_⟩
    have m_ap : ∀ (p q : BitVec 64) (a b : List (BitVec 8)),
        q = p + BitVec.ofNat 64 a.length → a.length + b.length ≤ 2 ^ 64 →
        (ptsTo p .full a ∗ ptsTo q .full b) = ptsTo p .full (a ++ b) := by
      intro p q a b hq hle; subst hq; exact (ptsTo_append hle).symm
    rw [m_ap (sretPtr + 0x53#64) (sretPtr + 0x54#64) _ _
          (by simp [BitVec.add_assoc]) (by simp),
        m_ap (sretPtr + 0x4b#64) (sretPtr + 0x53#64) _ _
          (by simp [BitVec.add_assoc]) (by simp),
        m_ap (sretPtr + 0x47#64) (sretPtr + 0x4b#64) _ _
          (by simp [BitVec.add_assoc]) (by simp),
        m_ap (sretPtr + 0x44#64) (sretPtr + 0x47#64) _ _
          (by simp [hb44, BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x43#64) (sretPtr + 0x44#64) _ _
          (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x3b#64) (sretPtr + 0x43#64) _ _
          (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x33#64) (sretPtr + 0x3b#64) _ _
          (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x2b#64) (sretPtr + 0x33#64) _ _
          (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x2a#64) (sretPtr + 0x2b#64) _ _
          (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x28#64) (sretPtr + 0x2a#64) _ _
          (by simp [BitVec.add_assoc]) (by simp [hb44]),
        m_ap (sretPtr + 0x24#64) (sretPtr + 0x28#64) _ _
          (by simp [BitVec.add_assoc]) (by simp [hb44])]
  simp only [show (40 % 64 : Nat) = 40 from rfl,
    show BitVec.truncate 32 (OfNat.ofNat 1 : BitVec 64) = 1#32 from rfl,
    hsbuf_eq, hctr32]
  rw [h0_sp 1#32, h0_sp k.counter]
  rw [show (sretPtr + OfNat.ofNat 32) + 4#64 = sretPtr + 0x24#64 by bv_omega]
  obtain ⟨tail52, ht52, htail_eq⟩ := htail52
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (word64OfBytesLE g20 0 >>> 32 |>.truncate 32)))
    (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE g196 0)))
    (BitVec.truncate 8 (BitVec.zeroExtend 32 (g198.headD 0#8)))
    (word64OfBytesLE g28 0) (word64OfBytesLE g36 0) (word64OfBytesLE g180 0)
    (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (g188.headD 0#8))))
    ((leBytes32 (word32OfBytesLE (g172.take 4) 0)).take 3)
    (word32OfBytesLE (g172.drop 3) 0)
    (word64OfBytesLE g12 0)
    (BitVec.truncate 8 v7)
    (BitVec.truncate 32 v8) (by simp)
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
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, by simp, ht52⟩, emp_sepConj]
    sep_perm
  have hlen8_e : _ ⊢ ptsToU64 (sretPtr + 0x18#64) .full wLen :=
    Entails.of_eq hlen8
  have htail_e : _ ⊢ ptsTo (sretPtr + 0x24#64) .full tail52 :=
    Entails.of_eq htail_eq
  sep_rw [hlen8_e, hsvec, htail_e, hpack_ok]
  sep_cancel

/-! ## 4. Main `Natural/Bug20` `consume_message_key` Theorem (`0-sorry`) -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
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
  set mcs := stackNeed - 432
  have hmcs_eq : stackNeed = 432 + mcs := by dsimp only [mcs]; omega
  have hmcs_ge : Nat.max 384 (112 + m.mallocStackNeed) ≤ mcs := by
    dsimp only [mcs]; omega
  have hspec_only : VDec.Lift.OnlyArgsRetsSret 7 0
      (ratchetConsumeMessageKeySpecOf (bug20ConsumeMkEval F) m.Heap m.Block
        sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr
        rs theirEk ck counter msgType addrStr physAvail slotsAvail
        physNeed slotsNeed stackNeed) :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    bug20ConsumeMkAtom bug20ConsumeMkMachCFG bug20ConsumeMkHints
    bug20ConsumeMkIR (b20Callees m) _ 7 0 mcs
    hcode bug20ConsumeMk_decompiled bug20ConsumeMk_all64 rfl rfl rfl
    (hstack := hmcs_eq) hspec_only
    (b20_callees_ok m mcs hmcs_ge hnoVen hfind hclone) ?_
    (hnonnull :=
      VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero
        _ _ (by decide))
  refine b20_irFnOkAllocaBounds_abiSret7 ?_
  intro ab sret a0 a1 a2 a3 a4 a5 a6 hab
  have hab0_bd : (ab 0).toNat + 332 ≤ 2 ^ 64 := by
    have h := (hab 0 332 (by simp [bug20ConsumeMkIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  rw [show VDec.IR.allocasUninit ab bug20ConsumeMkIR.allocas 0 =
    ptsToUninit (ab 0) 332 ∗ emp from rfl]
  dsimp only [ratchetConsumeMessageKeySpecOf]
  ir_pure_left ⟨hsret, ha0, ha1, ha2, ha3, ha4, ha5, ha6, hsretAl, hsret88,
    haddr63, haddrBd, hphys, hslots⟩
  subst sret a0 a1 a2 a5 a6
  -- Unpack ChainKeyAt ckPtr .full ck
  ir_sep_rw [show ChainKeyAt ckPtr .full ck =
    (⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
      ptsTo ckPtr .full (CryptoGames.HMAC.keyToBytes32 ck.key) ∗
      ptsToU32 (ckPtr + 32#64) .full ck.index) from rfl]
  ir_pure_left hckBd
  -- Unpack RatchetStateOwn rsPtr .full rs
  ir_sep_rw [show RatchetStateOwn m.Block rsPtr .full rs =
    (∃ₛ rsPad : List (BitVec 8),
      ⌜rsPtr.toNat + 176 ≤ 2 ^ 64 ∧ rsPad.length = 4⌝ ∗
      VecProtoChainOwn m.Block rsPtr .full
        (rs.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
      ptsTo (rsPtr + 0x80#64) .full
        (CryptoGames.HMAC.keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
      ptsTo (rsPtr + 0xac#64) .full rsPad) from rfl]
  ir_exists rsPad; ir_pure_left ⟨hrsBd, hrsPad⟩
  ir_sep_rw [show VecProtoChainOwn m.Block rsPtr .full
      (rs.receiverChains.map .ofReceiverChain) =
    (∃ₛ rcCap : Nat, ∃ₛ rcBufPtr : BitVec 64,
      ⌜rsPtr.toNat + 24 ≤ 2 ^ 64 ∧
        (rs.receiverChains.map ProtoChainData.ofReceiverChain).length ≤ rcCap ∧
        rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
        rcBufPtr ≠ 0#64 ∧ rcBufPtr.toNat % 8 = 0 ∧
        rcBufPtr.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
      ptsToU64 (rsPtr + 16#64) .full
        (BitVec.ofNat 64
          (rs.receiverChains.map ProtoChainData.ofReceiverChain).length) ∗
      (if rcCap = 0 then emp else
        ProtoChainSliceOwn m.Block rcBufPtr .full
          (rs.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit
          (rcBufPtr + BitVec.ofNat 64
            (104 * (rs.receiverChains.map
              ProtoChainData.ofReceiverChain).length))
          (104 * (rcCap - (rs.receiverChains.map
            ProtoChainData.ofReceiverChain).length)) ∗
        m.Block rcBufPtr (104 * rcCap))) by simp [VecProtoChainOwn]]
  ir_exists rcCap; ir_exists rcBufPtr
  ir_pure_left ⟨hrcVecBd, hrcLenLe, hrcCap63, hrc104_63, hrcBufNe, hrcBufAl,
    hrcBufBd⟩
  have hrcLenMap : (rs.receiverChains.map
      ProtoChainData.ofReceiverChain).length = rs.receiverChains.length :=
    List.length_map _
  rw [hrcLenMap] at hrcLenLe
  have hrcCapNe0 : rcCap ≠ 0 := by omega
  simp only [hrcCapNe0, ↓reduceIte, hrcLenMap]
  -- Split ab 0 (332B):
  -- [0..12, 12..44, 44..52, 52..72, 72..76, 76..92, 92..96, 96..100, 100..108,
  --  108..124, 124..172, 172..204, 204..308, 308..332]
  ir_alloca_split (ab 0), [12, 32, 8, 20, 4, 16, 4, 4, 8, 16, 48, 32, 104, 24]
  -- B0: counter < ck.index → CS false → B1
  ir_blk bug20ConsumeMk_ir_0
  rw [ha3]
  have hcs0 : (AtomSep.subPState counter ck.index).c = false := by
    rw [VDec.IR.subPState_c_eq_decide]
    have hlt : counter.toNat < ck.index.toNat := BitVec.lt_def.mp hcounterLt
    simp [show ¬ (ck.index.toNat ≤ counter.toNat) by omega]
  ir_branch hb0
  · exfalso; rw [hcs0] at hb0; cases hb0
  · -- B1: call find_receiver_chain_index → (1, idx) → B2
    ir_blk bug20ConsumeMk_ir_1
    ir_call (findReceiverChainIndexSpec m.Block rcBufPtr theirEkPtr .full dqEk
      rs.receiverChains theirEk) with foundTag foundIdx
    swap
    · exact ⟨rfl, rfl, rfl, by omega, Or.inr (by omega)⟩
    ir_pure_left hfindRet
    rw [hidx] at hfindRet
    dsimp only [FindIdxRetRegs] at hfindRet
    obtain ⟨hft, hfi⟩ := hfindRet
    subst hft hfi
    ir_steps
    ir_undef u22; ir_undef u23; ir_undef u24
    ir_steps
    ir_branch hnotFound
    · exfalso; revert hnotFound; decide
    · -- B2: idx < len → CS false → B3
      ir_blk bug20ConsumeMk_ir_2
      have hcs2 : (AtomSep.subPState (BitVec.ofNat 64 idx)
          (BitVec.ofNat 64 rs.receiverChains.length)).c = false := by
        rw [VDec.IR.subPState_c_eq_decide, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        simp [show ¬ (rs.receiverChains.length ≤ idx) by omega]
      ir_branch hoob2
      · exfalso; rw [hcs2] at hoob2; cases hoob2
      · -- Split ProtoChainSliceOwn at idx and unpack rc.messageKeys
        have hmapIdx :
            (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
            some (ProtoChainData.ofReceiverChain rc) := by
          rw [List.getElem?_map, hrc]; rfl
        ir_sep_rw [protoChainSliceOwn_split m.Block .full
          (rs.receiverChains.map .ofReceiverChain) rcBufPtr idx
          (ProtoChainData.ofReceiverChain rc) hmapIdx]
        set chPtr := rcBufPtr + BitVec.ofNat 64 (104 * idx)
        have hchAddr :
            BitVec.ofNat 64 idx * 0x68#64 + rcBufPtr = chPtr := by
          dsimp only [chPtr]; bv_omega
        ir_sep_rw [show ProtoChainOwn m.Block chPtr .full
            (ProtoChainData.ofReceiverChain rc) =
          (⌜chPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
            RustVecU8Own m.Block chPtr .full
              (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
            RustVecU8Own m.Block (chPtr + 24#64) .full
              (ProtoChainData.ofReceiverChain rc).senderRatchetKeyPrivate ∗
            VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
              (ProtoChainData.ofReceiverChain rc).messageKeys ∗
            OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
              (ProtoChainData.ofReceiverChain rc).chainKey) from rfl]
        ir_pure_left hchBd
        ir_sep_rw [show VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
            (ProtoChainData.ofReceiverChain rc).messageKeys =
          (∃ₛ mkCap : Nat, ∃ₛ mkBufPtr : BitVec 64,
            ⌜(chPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧
              (ProtoChainData.ofReceiverChain rc).messageKeys.length ≤ mkCap ∧
              mkCap < 2 ^ 63 ∧ 104 * mkCap < 2 ^ 63 ∧
              mkBufPtr ≠ 0#64 ∧ mkBufPtr.toNat % 8 = 0 ∧
              mkBufPtr.toNat + 104 * mkCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (chPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
            ptsToU64 (chPtr + 48#64 + 8#64) .full mkBufPtr ∗
            ptsToU64 (chPtr + 48#64 + 16#64) .full
              (BitVec.ofNat 64
                (ProtoChainData.ofReceiverChain rc).messageKeys.length) ∗
            (if mkCap = 0 then emp else
              ProtoMessageKeySliceOwn m.Block mkBufPtr .full
                (ProtoChainData.ofReceiverChain rc).messageKeys ∗
              ptsToUninit
                (mkBufPtr + BitVec.ofNat 64
                  (104 * (ProtoChainData.ofReceiverChain
                    rc).messageKeys.length))
                (104 * (mkCap - (ProtoChainData.ofReceiverChain
                  rc).messageKeys.length)) ∗
              m.Block mkBufPtr (104 * mkCap))) by simp [VecProtoMessageKeyOwn]]
        ir_exists mkCap; ir_exists mkBufPtr
        ir_pure_left ⟨hmkVecBd, hmkLenLe, hmkCap63, hmk104_63, hmkBufNe,
          hmkBufAl, hmkBufBd⟩
        have hmkList : (ProtoChainData.ofReceiverChain rc).messageKeys =
            ProtoMessageKeyData.ofGenerator k ::
              (rest.map ProtoMessageKeyData.ofGenerator) := by
          simp [ProtoChainData.ofReceiverChain, hmks]
        have hmkLen : (ProtoChainData.ofReceiverChain rc).messageKeys.length =
            rest.length + 1 := by
          rw [hmkList]; simp
        have hmkCapNe0 : mkCap ≠ 0 := by omega
        simp only [hmkCapNe0, ↓reduceIte]
        rw [hmkList]
        ir_sep_rw [show ProtoMessageKeySliceOwn m.Block mkBufPtr .full
            (ProtoMessageKeyData.ofGenerator k ::
              rest.map ProtoMessageKeyData.ofGenerator) =
          (ProtoMessageKeyOwn m.Block mkBufPtr .full
              (ProtoMessageKeyData.ofGenerator k) ∗
            ProtoMessageKeySliceOwn m.Block (mkBufPtr + 104#64) .full
              (rest.map ProtoMessageKeyData.ofGenerator)) from rfl]
        -- B3: compute chPtr + 0x38, load (mkBufPtr, mkLen), jump B4
        rw [show chPtr + (48 : BitVec 64) + (8 : BitVec 64) =
            chPtr + 0x38#64 by bv_omega,
          show chPtr + (48 : BitVec 64) + (16 : BitVec 64) =
            (chPtr + 0x38#64) + 8#64 by bv_omega]
        ir_blk bug20ConsumeMk_ir_3
        have hchAddr' : rcBufPtr + BitVec.ofNat 64 idx *
            BitVec.zeroExtend 64 104#32 = chPtr := by
          rw [show BitVec.zeroExtend 64 104#32 = 104#64 from rfl,
            BitVec.add_comm, hchAddr]
        rw [hchAddr']
        ir_steps
        -- B4: remBytes = mkLen * 104 ≠ 0 → B5
        ir_blk bug20ConsumeMk_ir_4
        have hremNz :
            (BitVec.ofNat 64 (rest.length + 1) * 0x68#64 == 0#64) = false := by
          rw [show BitVec.ofNat 64 (rest.length + 1) * 0x68#64 =
              BitVec.ofNat 64 (104 * (rest.length + 1)) by bv_omega]
          exact b20_ofNat64_ne_zero (by omega) (by omega)
        ir_branch hrem0
        · exfalso
          simp only [List.length_cons, List.length_map,
            show BitVec.zeroExtend 64 104#32 = 0x68#64 from rfl] at hrem0
          rw [hremNz] at hrem0; cases hrem0
        · -- B5: read k.counter at mkBufPtr + 96; k.counter = counter → B6
          ir_sep_rw [show ProtoMessageKeyOwn m.Block mkBufPtr .full
              (ProtoMessageKeyData.ofGenerator k) =
            (∃ₛ mkPad : List (BitVec 8),
              ⌜mkBufPtr.toNat + 104 ≤ 2 ^ 64 ∧ mkPad.length = 4⌝ ∗
              RustVecU8Own m.Block mkBufPtr .full [] ∗
              RustVecU8Own m.Block (mkBufPtr + 24#64) .full [] ∗
              RustVecU8Own m.Block (mkBufPtr + 48#64) .full [] ∗
              RustVecU8Own m.Block (mkBufPtr + 72#64) .full k.seed ∗
              ptsToU32 (mkBufPtr + 96#64) .full k.counter ∗
              ptsTo (mkBufPtr + 100#64) .full mkPad) from rfl]
          ir_exists mkPad; ir_pure_left ⟨hmkOwnBd, hmkPadLen⟩
          have hcur0 : (mkBufPtr - 0x68#64) + 0x68#64 = mkBufPtr := by bv_omega
          ir_blk bug20ConsumeMk_ir_5
          try rw [hcur0]
          ir_branch hne5
          · exfalso
            rw [show BitVec.truncate 32 (BitVec.zeroExtend 64
                  (BitVec.truncate 32 a3)) = counter by
                rw [← ha3]; bv_omega,
              hkCtr, beq_self_eq_true] at hne5
            cases hne5
          · -- Repack ProtoMessageKeyOwn at mkBufPtr before calling bug20MkClone
            have hrepackMk :
                (RustVecU8Own m.Block mkBufPtr .full [] ∗
                  RustVecU8Own m.Block (mkBufPtr + 24#64) .full [] ∗
                  RustVecU8Own m.Block (mkBufPtr + 48#64) .full [] ∗
                  RustVecU8Own m.Block (mkBufPtr + 72#64) .full k.seed ∗
                  ptsToU32 (mkBufPtr + 96#64) .full k.counter ∗
                  ptsTo (mkBufPtr + 100#64) .full mkPad) ⊢
                ProtoMessageKeyOwn m.Block mkBufPtr .full
                  (ProtoMessageKeyData.ofGenerator k) := by
              unfold ProtoMessageKeyOwn ProtoMessageKeyData.ofGenerator
              dsimp only
              refine Entails.trans ?_ (sepExists_intro _ mkPad)
              exact pure_sepConj_intro_left ⟨hmkOwnBd, hmkPadLen⟩ Entails.rfl
            ir_sep_apply hrepackMk
            -- B6: call bug20MkCloneSpec to ab 0 + 204
            have hmkPhys : mkCost mallocPhysCost
                (ProtoMessageKeyData.ofGenerator k) ≤ physAvail := by
              unfold mkCost vecU8Cost ProtoMessageKeyData.ofGenerator
              dsimp only
              simp only [List.length_nil, ↓reduceIte, hkSeedNz]
              omega
            have hmkSlots : mkCost mallocSlotsCost
                (ProtoMessageKeyData.ofGenerator k) ≤ slotsAvail := by
              unfold mkCost vecU8Cost ProtoMessageKeyData.ofGenerator
              dsimp only
              simp only [List.length_nil, ↓reduceIte, hkSeedNz]
              omega
            ir_blk bug20ConsumeMk_ir_6
            ir_call (bug20MkCloneSpec m.Heap m.Block m.Block (ab 0 + 204#64)
              mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) physAvail
              slotsAvail m.mallocStackNeed) with _clRet
            swap
            · exact ⟨rfl, rfl, by bv_omega,
                ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hkSeedMax⟩,
                hmkPhys, hmkSlots⟩
            -- Unpack ProtoMessageKeyTightOwn at ab 0 + 204
            ir_sep_apply (b20_unpack_tight_gen m.Block (ab 0 + 204#64) k
              hkSeedNz)
            ir_exists clPad; ir_exists sBuf
            ir_pure_left ⟨_hclBd, hclPadLen, hsNe, hsBnd⟩
            set wCap := BitVec.ofNat 64 k.seed.length
            have hpairQ :
                (ptsToU64 (ab 0 + 204#64 + 72#64) .full wCap ∗
                  ptsToU64 (ab 0 + 204#64 + 80#64) .full sBuf) =
                ptsToU128 (ab 0 + 204#64 + 0x48#64) .full
                  (wCap.zeroExtend 128 ||| (sBuf.zeroExtend 128 <<< 64)) := by
              rw [show ab 0 + 204#64 + 72#64 = ab 0 + 204#64 + 0x48#64 by
                  bv_omega,
                show ab 0 + 204#64 + 80#64 =
                  (ab 0 + 204#64 + 0x48#64) + 8#64 by bv_omega]
              exact b20_ptsToU128_eq_pair64 _ wCap sBuf
            ir_sep_rw [hpairQ]
            have h300 : (ab 0 + 332#64) + 0xffffffffffffffe0#64 =
                ab 0 + 204#64 + 96#64 := by bv_omega
            ir_steps
            ir_branch hsLen0
            · exfalso
              rw [b20_ofNat64_ne_zero hkSeedNz hkSeed63] at hsLen0
              cases hsLen0
            · -- Demote cloned 104B stack copy at ab 0 + 204..308 back to uninit,
              -- and split 16B at ab 0 + 108..124 via b20_q16_to_3shift
              have hdemoteCl :
                  (ptsToU64 (ab 0 + 204#64) .full 0#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 8#64) .full 1#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 16#64) .full 0#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 24#64) .full 0#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 32#64) .full 1#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 40#64) .full 0#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 48#64) .full 0#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 56#64) .full 1#64 ∗
                    ptsToU64 (ab 0 + 204#64 + 64#64) .full 0#64 ∗
                    ptsToU128 (ab 0 + 204#64 + 0x48#64) .full
                      (wCap.zeroExtend 128 ||| (sBuf.zeroExtend 128 <<< 64)) ∗
                    ptsToU64 (ab 0 + 204#64 + 88#64) .full wCap ∗
                    ptsToU32 (ab 0 + 204#64 + 96#64) .full k.counter ∗
                    ptsTo (ab 0 + 204#64 + 100#64) .full clPad) ⊢
                  |==> (ptsToUninit (ab 0 + 204#64) 2 ∗
                    ptsToUninit (ab 0 + 206#64) 1 ∗
                    ptsToUninit (ab 0 + 207#64) 8 ∗
                    ptsToUninit (ab 0 + 215#64) 93) := by
                have fg := fun (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
                    (hl : bs.length = n) =>
                  (hl ▸ ptsTo_uninit_of_full p bs :
                    ptsTo p .full bs ⊢ |==> ptsToUninit p n)
                refine Entails.trans (bupd_pair
                  (fg (ab 0 + 204#64) (leBytes64 0#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 8#64) (leBytes64 1#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 16#64) (leBytes64 0#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 24#64) (leBytes64 0#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 32#64) (leBytes64 1#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 40#64) (leBytes64 0#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 48#64) (leBytes64 0#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 56#64) (leBytes64 1#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 64#64) (leBytes64 0#64) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 0x48#64)
                    (leBytes128 (wCap.zeroExtend 128 |||
                      (sBuf.zeroExtend 128 <<< 64))) 16 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 88#64) (leBytes64 wCap) 8 (by simp))
                  (bupd_pair (fg (ab 0 + 204#64 + 96#64) (leBytes32 k.counter) 4
                      (by simp))
                    (fg (ab 0 + 204#64 + 100#64) clPad 4 hclPadLen)))))))))))))
                  (bupd_mono ?_)
                have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
                    ptsToUninit q (a + b) =
                      (ptsToUninit q a ∗
                        ptsToUninit (q + BitVec.ofNat 64 a) b) :=
                  fun q a b h => ptsToUninit_add h
                have h104 : ptsToUninit (ab 0 + 204#64) 104 =
                    (ptsToUninit (ab 0 + 204#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 8#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 16#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 24#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 32#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 40#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 48#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 56#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 64#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 0x48#64) 16 ∗
                      ptsToUninit (ab 0 + 204#64 + 88#64) 8 ∗
                      ptsToUninit (ab 0 + 204#64 + 96#64) 4 ∗
                      ptsToUninit (ab 0 + 204#64 + 100#64) 4) := by
                  rw [show (104 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 +
                    (8 + (8 + (16 + (8 + (4 + 4))))))))))) from rfl]
                  repeat (rw [sp _ _ _ (by decide)])
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                have h104b : ptsToUninit (ab 0 + 204#64) 104 =
                    (ptsToUninit (ab 0 + 204#64) 2 ∗
                      ptsToUninit (ab 0 + 206#64) 1 ∗
                      ptsToUninit (ab 0 + 207#64) 8 ∗
                      ptsToUninit (ab 0 + 215#64) 93) := by
                  rw [show (104 : Nat) = 2 + (1 + (8 + 93)) from rfl]
                  repeat (rw [sp _ _ _ (by decide)])
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                rw [← h104b, h104]; exact Entails.rfl
              ir_sep_apply hdemoteCl
              ir_sep_rw [b20_q16_to_3shift (ab 0 + 108#64) wCap sBuf]
              -- B7: shift-extract q16 into ab 0 + 204..215, cCap=0 → B9
              ir_blk bug20ConsumeMk_ir_7
              ir_branch hcCap0
              swap; · exfalso; revert hcCap0; decide
              · -- Reassemble ab 0 + 204..215 to wCap + tail3, and demote
                -- ab 0 + 44..172 + ab 0 + 215..332
                have h3sh :
                    (ptsToU16 (ab 0 + 204#64) .full
                        (BitVec.truncate 16 (BitVec.zeroExtend 32
                          (wCap.truncate 16))) ∗
                      ptsToU8 (ab 0 + 206#64) .full
                        (BitVec.truncate 8 (BitVec.zeroExtend 32
                          (wCap.extractLsb' 16 8))) ∗
                      ptsToU64 (ab 0 + 207#64) .full
                        ((wCap >>> 24) ||| (sBuf <<< 40))) =
                    (ptsToU64 (ab 0 + 204#64) .full wCap ∗
                      ptsTo (ab 0 + 204#64 + 8#64) .full
                        ((leBytes64 sBuf).take 3)) := by
                  rw [show BitVec.truncate 16 (BitVec.zeroExtend 32
                        (wCap.truncate 16)) = wCap.truncate 16 by bv_omega,
                      show BitVec.truncate 8 (BitVec.zeroExtend 32
                        (wCap.extractLsb' 16 8)) = wCap.extractLsb' 16 8 by
                        bv_omega,
                      show ab 0 + 206#64 = ab 0 + 204#64 + 2#64 by bv_omega,
                      show ab 0 + 207#64 = ab 0 + 204#64 + 3#64 by bv_omega]
                  exact b20_3shift_to_wCap_tail3 (ab 0 + 204#64) wCap sBuf
                ir_sep_rw [h3sh]
                have hdemoteMid :
                    (ptsToU64 (ab 0 + 44#64) .full 1#64 ∗
                      ptsToUninit (ab 0 + 52#64) 20 ∗
                      ptsToU32 (ab 0 + 72#64) .full counter ∗
                      ptsToU64 (ab 0 + 76#64) .full addrStrPtr ∗
                      ptsToU64 (ab 0 + 84#64) .full
                        (BitVec.ofNat 64 addrStr.length) ∗
                      ptsToUninit (ab 0 + 92#64) 4 ∗
                      ptsToU32 (ab 0 + 96#64) .full ck.index ∗
                      ptsToUninit (ab 0 + 100#64) 8 ∗
                      ptsToU16 (ab 0 + 108#64) .full (wCap.truncate 16) ∗
                      ptsToU8 (ab 0 + 110#64) .full (wCap.extractLsb' 16 8) ∗
                      ptsToU64 (ab 0 + 111#64) .full
                        ((wCap >>> 24) ||| (sBuf <<< 40)) ∗
                      ptsToU32 (ab 0 + 119#64) .full
                        ((sBuf >>> 24).truncate 32) ∗
                      ptsToU8 (ab 0 + 123#64) .full (sBuf.extractLsb' 56 8) ∗
                      ptsToUninit (ab 0 + 124#64) 48) ⊢
                    |==> ptsToUninit (ab 0 + 44#64) 128 := by
                  have fg := fun (p : BitVec 64) (bs : List (BitVec 8))
                      (n : Nat) (hl : bs.length = n) =>
                    (hl ▸ ptsTo_uninit_of_full p bs :
                      ptsTo p .full bs ⊢ |==> ptsToUninit p n)
                  refine Entails.trans (by sep_perm)
                    (Entails.trans (sepConj_mono_left _
                      (bupd_pair
                        (fg (ab 0 + 44#64) (leBytes64 1#64) 8 (by simp))
                        (bupd_pair (fg (ab 0 + 72#64) (leBytes32 counter) 4 (by simp))
                        (bupd_pair (fg (ab 0 + 76#64) (leBytes64 addrStrPtr) 8 (by simp))
                        (bupd_pair (fg (ab 0 + 84#64) (leBytes64 (BitVec.ofNat 64 addrStr.length)) 8 (by simp))
                        (bupd_pair (fg (ab 0 + 96#64) (leBytes32 ck.index) 4 (by simp))
                        (bupd_pair (fg (ab 0 + 108#64) (leBytes16 (wCap.truncate 16)) 2 (by simp))
                        (bupd_pair (fg (ab 0 + 110#64) [wCap.extractLsb' 16 8] 1 (by simp))
                        (bupd_pair (fg (ab 0 + 111#64) (leBytes64 ((wCap >>> 24) ||| (sBuf <<< 40))) 8 (by simp))
                        (bupd_pair (fg (ab 0 + 119#64) (leBytes32 ((sBuf >>> 24).truncate 32)) 4 (by simp))
                          (fg (ab 0 + 123#64) [sBuf.extractLsb' 56 8] 1 (by simp))))))))))))
                      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                  have sp : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
                      ptsToUninit q (a + b) =
                        (ptsToUninit q a ∗
                          ptsToUninit (q + BitVec.ofNat 64 a) b) :=
                    fun q a b h => ptsToUninit_add h
                  conv => rhs
                          rw [show (128 : Nat) = 8 + (20 + (4 + (8 + (8 + (4 +
                            (4 + (8 + (2 + (1 + (8 + (4 + (1 + 48))))))))))))
                            from rfl]
                  repeat (conv => rhs; rw [sp _ _ _ (by decide)])
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                ir_sep_apply hdemoteMid
                have h215 :
                    (ptsToUninit (ab 0 + 215#64) 93 ∗
                      ptsToUninit (ab 0 + 308#64) 24) =
                    ptsToUninit (ab 0 + 215#64) 117 := by
                  rw [show (117 : Nat) = 93 + 24 from rfl,
                    ptsToUninit_add (by decide),
                    show (ab 0 + 215#64) + 93#64 = ab 0 + 308#64 by bv_omega]
                ir_sep_rw [h215]
                -- B9: mCap=0 → B11
                ir_blk bug20ConsumeMk_ir_9
                ir_branch hmCap0
                swap; · exfalso; revert hmCap0; decide
                · -- B11: iCap=0 → B14
                  ir_blk bug20ConsumeMk_ir_11
                  ir_branch hiCap0
                  swap; · exfalso; revert hiCap0; decide
                  · -- Demote ckPtr (32 + 4 = 36) and repack RatchetStateOwn rs
                    have hck32 : (CryptoGames.HMAC.keyToBytes32 ck.key).length =
                        32 := by simp [CryptoGames.HMAC.keyToBytes32]
                    ir_sep_apply (show (ptsTo ckPtr .full
                        (CryptoGames.HMAC.keyToBytes32 ck.key) ∗
                        ptsToU32 (ckPtr + 32#64) .full ck.index) ⊢
                        |==> ptsToUninit ckPtr 36 by
                      have h1 : ptsTo ckPtr .full
                          (CryptoGames.HMAC.keyToBytes32 ck.key) ⊢
                          |==> ptsToUninit ckPtr 32 := by
                        rw [show (32 : Nat) =
                          (CryptoGames.HMAC.keyToBytes32 ck.key).length from
                            hck32.symm]
                        exact ptsTo_uninit_of_full _ _
                      have h2 : ptsToU32 (ckPtr + 32#64) .full ck.index ⊢
                          |==> ptsToUninit (ckPtr + 32#64) 4 :=
                        ptsTo_uninit_of_full _ _
                      refine Entails.trans (bupd_pair h1 h2) (bupd_mono ?_)
                      rw [← ptsToUninit_add (by decide)]
                      exact Entails.rfl)
                    have hrepackVecMk :
                        (ptsToU64 (chPtr + 48#64) .full
                            (BitVec.ofNat 64 mkCap) ∗
                          ptsToU64 (chPtr + 0x38#64) .full mkBufPtr ∗
                          ptsToU64 ((chPtr + 0x38#64) + 8#64) .full
                            (BitVec.ofNat 64
                              (ProtoMessageKeyData.ofGenerator k ::
                                rest.map ProtoMessageKeyData.ofGenerator).length) ∗
                          ProtoMessageKeyOwn m.Block mkBufPtr .full
                            (ProtoMessageKeyData.ofGenerator k) ∗
                          ProtoMessageKeySliceOwn m.Block (mkBufPtr + 104#64)
                            .full (rest.map ProtoMessageKeyData.ofGenerator) ∗
                          ptsToUninit
                            (mkBufPtr + BitVec.ofNat 64
                              (104 *
                                (ProtoMessageKeyData.ofGenerator k ::
                                  rest.map ProtoMessageKeyData.ofGenerator).length))
                            (104 * (mkCap -
                              (ProtoMessageKeyData.ofGenerator k ::
                                rest.map ProtoMessageKeyData.ofGenerator).length)) ∗
                          m.Block mkBufPtr (104 * mkCap)) ⊢
                        VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
                          (ProtoChainData.ofReceiverChain rc).messageKeys := by
                      unfold VecProtoMessageKeyOwn
                      refine Entails.trans ?_ (sepExists_intro _ mkCap)
                      refine Entails.trans ?_ (sepExists_intro _ mkBufPtr)
                      refine pure_sepConj_intro_left
                        ⟨hmkVecBd, hmkLenLe, hmkCap63, hmk104_63, hmkBufNe,
                          hmkBufAl, hmkBufBd⟩ ?_
                      simp only [hmkCapNe0, ↓reduceIte]
                      rw [show chPtr + 48#64 + 8#64 = chPtr + 0x38#64 by
                          bv_omega,
                        show chPtr + 48#64 + 16#64 = (chPtr + 0x38#64) + 8#64
                          by bv_omega, hmkList]
                      dsimp only [ProtoMessageKeySliceOwn]
                      sep_perm
                    ir_sep_apply hrepackVecMk
                    have hrepackCh :
                        (RustVecU8Own m.Block chPtr .full
                            (ProtoChainData.ofReceiverChain
                              rc).senderRatchetKey ∗
                          RustVecU8Own m.Block (chPtr + 24#64) .full
                            (ProtoChainData.ofReceiverChain
                              rc).senderRatchetKeyPrivate ∗
                          VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
                            (ProtoChainData.ofReceiverChain rc).messageKeys ∗
                          OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
                            (ProtoChainData.ofReceiverChain rc).chainKey) ⊢
                        ProtoChainOwn m.Block chPtr .full
                          (ProtoChainData.ofReceiverChain rc) := by
                      unfold ProtoChainOwn
                      exact pure_sepConj_intro_left hchBd Entails.rfl
                    ir_sep_apply hrepackCh
                    have hrepackSlice :
                        (ProtoChainSliceOwn m.Block rcBufPtr .full
                            ((rs.receiverChains.map .ofReceiverChain).take idx)
                          ∗ ProtoChainOwn m.Block chPtr .full
                            (ProtoChainData.ofReceiverChain rc) ∗
                          ProtoChainSliceOwn m.Block
                            (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
                            ((rs.receiverChains.map .ofReceiverChain).drop
                              (idx + 1))) =
                        ProtoChainSliceOwn m.Block rcBufPtr .full
                          (rs.receiverChains.map .ofReceiverChain) :=
                      (protoChainSliceOwn_split m.Block .full
                        (rs.receiverChains.map .ofReceiverChain) rcBufPtr idx
                        (ProtoChainData.ofReceiverChain rc) hmapIdx).symm
                    ir_sep_rw [hrepackSlice]
                    have hrepackRs :
                        (ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
                          ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
                          ptsToU64 (rsPtr + 16#64) .full
                            (BitVec.ofNat 64 rs.receiverChains.length) ∗
                          ProtoChainSliceOwn m.Block rcBufPtr .full
                            (rs.receiverChains.map .ofReceiverChain) ∗
                          ptsToUninit
                            (rcBufPtr + BitVec.ofNat 64
                              (104 * rs.receiverChains.length))
                            (104 * (rcCap - rs.receiverChains.length)) ∗
                          m.Block rcBufPtr (104 * rcCap) ∗
                          OptSenderChainAt (rsPtr + 0x18#64) .full
                            rs.senderChain ∗
                          ptsTo (rsPtr + 0x80#64) .full
                            (CryptoGames.HMAC.keyToBytes32 rs.rootKey) ∗
                          ptsToU64 (rsPtr + 0xa0#64) .full
                            (BitVec.ofNat 64 rs.maxForwardJumps) ∗
                          ptsToU32 (rsPtr + 0xa8#64) .full
                            rs.previousCounter ∗
                          ptsTo (rsPtr + 0xac#64) .full rsPad) ⊢
                        RatchetStateOwn m.Block rsPtr .full rs := by
                      have hpk := pack_ratchetState_full m.Block rsPtr rs rsPad
                        rcCap rcBufPtr hrsBd hrsPad hrcVecBd hrcLenLe hrcCap63
                        hrc104_63 hrcBufNe hrcBufAl hrcBufBd
                      simp only [hrcCapNe0, ↓reduceIte] at hpk
                      exact Entails.trans (by sep_perm) hpk
                    ir_sep_apply hrepackRs
                    -- Hand off to shared B14 → B15 → B16 → B60 tail
                    have hpa_ge : physAvail - physNeed ≤
                        physAvail - mkCost mallocPhysCost
                          (ProtoMessageKeyData.ofGenerator k) := by
                      unfold mkCost vecU8Cost ProtoMessageKeyData.ofGenerator
                      dsimp only
                      simp only [List.length_nil, ↓reduceIte, hkSeedNz]
                      omega
                    have hsa_ge : slotsAvail - slotsNeed ≤
                        slotsAvail - mkCost mallocSlotsCost
                          (ProtoMessageKeyData.ofGenerator k) := by
                      unfold mkCost vecU8Cost ProtoMessageKeyData.ofGenerator
                      dsimp only
                      simp only [List.length_nil, ↓reduceIte, hkSeedNz]
                      omega
                    have heval : bug20ConsumeMkEval F theirEk ck counter msgType
                        rs = (.ok k, rs) := by
                      unfold bug20ConsumeMkEval
                      simp only [hcounterLt, ↓reduceIte, hidx, hrc, hmks,
                        List.find?, hkCtr, beq_self_eq_true]
                    refine VDec.IR.IRReaches.conseq (by
                      rw [show (0 : Nat) = k.seed.length - k.seed.length from
                        (Nat.sub_self _).symm]
                      refine Entails.trans (Entails.of_eq
                        (AtomSep.sepConj_emp _).symm) ?_
                      rw [show emp = ptsToUninit
                          (sBuf + BitVec.ofNat 64 k.seed.length)
                            (k.seed.length - k.seed.length) by
                        simp [AtomSep.ptsToUninit_zero]]
                      sep_cancel)
                      (b20_sret_tail_b14 m sretPtr sBuf k k.seed.length _ _
                        ((leBytes64 sBuf).take 3) ab _ _
                        (RatchetStateOwn m.Block rsPtr .full rs ∗
                          PublicKeyAt theirEkPtr dqEk theirEk ∗
                          ptsToUninit ckPtr 36 ∗
                          ptsTo addrStrPtr dqAddr addrStr ∗
                          m.Heap (physAvail - mkCost mallocPhysCost
                              (ProtoMessageKeyData.ofGenerator k))
                            (slotsAvail - mkCost mallocSlotsCost
                              (ProtoMessageKeyData.ofGenerator k)))
                        (by simp) hkSeedNz (Nat.le_refl _) hkSeed63 hsNe hsBnd
                        hsretAl hsret88 ?_)
                    dsimp only [VDec.Lift.abiCallPostSret,
                      VDec.Lift.regsOfArgsSret, VDec.IR.allocasUninit,
                      bug20ConsumeMkIR]
                    rw [heval]
                    refine Entails.trans ?_
                      (sepConj_mono_left _
                        (sepExists_intro _
                          (physAvail - mkCost mallocPhysCost
                            (ProtoMessageKeyData.ofGenerator k))))
                    refine Entails.trans ?_
                      (sepConj_mono_left _
                        (sepExists_intro _
                          (slotsAvail - mkCost mallocSlotsCost
                            (ProtoMessageKeyData.ofGenerator k))))
                    refine Entails.trans ?_
                      (sepConj_mono_left _
                        (pure_sepConj_intro_left ⟨hpa_ge, hsa_ge⟩ Entails.rfl))
                    sep_cancel

end BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk
