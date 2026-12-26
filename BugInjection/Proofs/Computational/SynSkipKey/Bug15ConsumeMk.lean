/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone
import ProofLib.Arm64.VDec.IR.Tactics
import ProofLib.Arm64.VDec.IR.Ergonomics
import ProofLib.Arm64.VDec.Lift.FnSound
import ProofLib.Arm64.VDec.Lift.AbiBridge
import BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMkDecomp

/-!
# `Bug15` `RatchetState::consume_message_key` Skipped-Key-Hit Contract (`SynSkipKey.Bug15ConsumeMk`)

Proves `bug15_consume_mk_hit_ok` for `Synthetic/Bug15`'s mutated
`RatchetState::consume_message_key` atom on the skipped-key-hit path (`counter < ck.index`,
`find_receiver_chain_index = some idx`, `rc.messageKeys = mk0 :: mksTail`, `mk0.counter = counter`),
showing it clones `mk0` via `Bug15MkClone` and leaves `RatchetStateOwn` unchanged.
Certified via the pruned 14-block `Bug15ConsumeMkDecomp` (`decide +kernel`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsToUninit_zero
  ptsTo_append ptsTo_uninit_of_full
  sepExists_intro sepConj_mono sepConj_mono_left sepConj_mono_right
  emp_sepConj sepConj_emp sepConj_assoc pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro bupd_frame_l bupd_frame_r bupd_mono bupd_sepConj
  length_leBytes16 length_leBytes32 length_leBytes64
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom)
open CryptoGames.LibsignalSession (
  PublicKey ChainKey MessageKeyGenerator MessageType RatchetState ReceiverChain
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  PublicKeyAt ChainKeyAt RatchetStateOwn messageTypeByte
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenValOwn)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ConsumeMessageKeyResultOwn findReceiverChainIndexSpec protoChainSliceOwn_split
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone (
  bug15MkCloneAtom bug15MkCloneStackNeed ProtoMessageKeySeedExactOwn
  bug15MkCloneSeedSpec bug15_mk_clone_seed_ok
)
open VDec.IR (IRReaches CalleeEnv)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi_atom
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 irFnOkWith_abiSret7
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMkDecomp (
  bug15ConsumeMkMachCFG bug15ConsumeMkHints bug15ConsumeMkIR
  bug15ConsumeMk_decompiled bug15ConsumeMk_all64
  bug15ConsumeMk_ir_0 bug15ConsumeMk_ir_1 bug15ConsumeMk_ir_2 bug15ConsumeMk_ir_3
  bug15ConsumeMk_ir_4 bug15ConsumeMk_ir_5 bug15ConsumeMk_ir_10 bug15ConsumeMk_ir_11
  bug15ConsumeMk_ir_13 bug15ConsumeMk_ir_15 bug15ConsumeMk_ir_17 bug15ConsumeMk_ir_18
  bug15ConsumeMk_ir_19 bug15ConsumeMk_ir_20
)

abbrev bug15ConsumeMkAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom

abbrev bug15FindRecvChainIdxAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId

/-- Stack budget for `bug15ConsumeMk` on the skipped-key-hit path (`432` B frame + callees). -/
@[expose] def bug15ConsumeMkStackNeed (mallocStackNeed : Nat) : Nat :=
  432 + max (bug15MkCloneStackNeed mallocStackNeed) 384

/-- AAPCS64 contract for Bug15's mutated `RatchetState::consume_message_key` on the
skipped-key-hit path: returns `Ok(Seed(mk0))` while leaving `rs` unchanged. -/
@[expose] def bug15ConsumeMkHitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (idx : Nat) (rc : ReceiverChain) (mk0 : MessageKeyGenerator) (mksTail : List MessageKeyGenerator)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      counter < ck.index ∧
      rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some idx ∧
      rs.receiverChains[idx]? = some rc ∧
      rc.messageKeys = mk0 :: mksTail ∧
      mk0.counter = counter ∧
      1 ≤ mk0.seed.length ∧ mk0.seed.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost mk0.seed.length ≤ physAvail ∧ mallocSlotsCost mk0.seed.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ConsumeMessageKeyResultOwn block sretPtr .full (.ok (.seed mk0)) ∗
    RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap (physAvail - mallocPhysCost mk0.seed.length) (slotsAvail - mallocSlotsCost mk0.seed.length)

#derive_abi_frames bug15ConsumeMkHitSpec

private def consumeMkCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqEk : Dfrac) (theirEkPtr : BitVec 64)
    (theirEk : PublicKey) : CalleeEnv :=
  calleeEnvOfList pl bug15ConsumeMkMachCFG.symSigs [
    -- [0] MessageKey::clone (2, 0)
    fun s => ∃ dstPtr srcPtr dq mk pa sa,
      s = abiCallSpec 2 0 (bug15MkCloneSeedSpec m.Heap m.Block dstPtr srcPtr dq mk pa sa
        (bug15MkCloneStackNeed m.mallocStackNeed)),
    -- [1] RatchetState::find_receiver_chain_index (3, 2)
    fun s => ∃ bufPtr rcs,
      s = abiCallSpec 3 2 (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk),
    -- [2..22] cold data / log symbols (unreachable on hit path)
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False
  ]

private theorem leBytes16_word16_eq (xs : List (BitVec 8)) (h : xs.length = 2) :
    leBytes16 (word16OfBytesLE xs 0) = xs := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  change [((b1 ++ b0) : BitVec 16).extractLsb' 0 8, ((b1 ++ b0) : BitVec 16).extractLsb' 8 8] = [b0, b1]
  congr 1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      Nat.zero_add, ↓reduceIte]
  · congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hge : ¬ (8 + i < 8) := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      hge, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem word64_of_8_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 =
      ((((b7 ++ b6) ++ b5) ++ b4) ++ (((b3 ++ b2) ++ b1) ++ b0)) := rfl

private theorem getLsbD_word64_of_8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (j : Nat) (hj : j < 64) :
    (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0).getLsbD j =
      if j < 8 then b0.getLsbD j
      else if j < 16 then b1.getLsbD (j - 8)
      else if j < 24 then b2.getLsbD (j - 16)
      else if j < 32 then b3.getLsbD (j - 24)
      else if j < 40 then b4.getLsbD (j - 32)
      else if j < 48 then b5.getLsbD (j - 40)
      else if j < 56 then b6.getLsbD (j - 48)
      else b7.getLsbD (j - 56) := by
  rw [word64_of_8_bytes]
  simp only [BitVec.getLsbD_append]
  split_ifs <;> first | rfl | omega

private theorem leBytes64_word64_eq (xs : List (BitVec 8)) (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  have ext : ∀ k (b : BitVec 8), k + 8 ≤ 64 →
      (∀ i < 8, (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0).getLsbD (k + i) = b.getLsbD i) →
      (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0).extractLsb' k 8 = b := by
    intro k b _ hk; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hk i hi]
  dsimp only [leBytes64]
  refine congrArg₂ List.cons (ext 0 b0 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; simp [hi]) ?_
  refine congrArg₂ List.cons (ext 8 b1 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)) ?_
  refine congrArg₂ List.cons (ext 16 b2 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)) ?_
  refine congrArg₂ List.cons (ext 24 b3 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)) ?_
  refine congrArg₂ List.cons (ext 32 b4 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)) ?_
  refine congrArg₂ List.cons (ext 40 b5 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)) ?_
  refine congrArg₂ List.cons (ext 48 b6 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)) ?_
  refine congrArg₂ List.cons (ext 56 b7 (by omega) fun i hi => by rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ _ (by omega)]; split_ifs <;> first | omega | (congr 1; omega)) rfl

private theorem word64_shuf_cap (cap ptr : BitVec 64) :
    let bs := leBytes64 cap ++ leBytes64 ptr
    let h16 := word16OfBytesLE (bs.take 2) 0
    let b8 := (bs.drop 2).take 1 |>.getD 0 0#8
    let w3 := word64OfBytesLE ((bs.drop 3).take 8) 0
    word64OfBytesLE ((leBytes16 h16 ++ [b8] ++ leBytes64 w3).take 8) 0 = cap := by
  dsimp only
  have hlen2 : ((leBytes64 cap ++ leBytes64 ptr).take 2).length = 2 := by simp
  have hlen8 : (((leBytes64 cap ++ leBytes64 ptr).drop 3).take 8).length = 8 := by simp
  rw [leBytes16_word16_eq _ hlen2, leBytes64_word64_eq _ hlen8]
  change word64OfBytesLE (leBytes64 cap) 0 = cap
  exact AtomSep.word64OfBytesLE_leBytes64 cap

private theorem getLsbD_word64_ge {x : BitVec 64} {k : Nat} (hk : 64 ≤ k) :
    x.getLsbD k = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem word64_shuf_ptr (cap ptr len : BitVec 64) :
    let bs := leBytes64 cap ++ leBytes64 ptr ++ leBytes64 len
    let w3 := word64OfBytesLE ((bs.drop 3).take 8) 0
    let w11 := word64OfBytesLE ((bs.drop 11).take 8) 0
    (w3 >>> 40) ||| (w11 <<< 24) = ptr := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    leBytes64, List.cons_append, List.nil_append, List.take, List.drop]
  by_cases h24 : i < 24
  · rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ (40 + i) (by omega)]
    simp only [h24, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    split_ifs <;> try omega
    all_goals
      simp only [BitVec.getLsbD_extractLsb']
      rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega
  · rw [getLsbD_word64_ge (k := 40 + i) (by omega)]
    simp only [hi, h24, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_or]
    rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ (i - 24) (by omega)]
    split_ifs <;> try omega
    all_goals
      simp only [BitVec.getLsbD_extractLsb']
      rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega

private theorem word64_shuf_len (cap ptr len : BitVec 64) :
    let bs := leBytes64 cap ++ leBytes64 ptr ++ leBytes64 len
    let w11 := word64OfBytesLE ((bs.drop 11).take 8) 0
    (w11 >>> 40) ||| ((len >>> 24) <<< 24) = len := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    leBytes64, List.cons_append, List.nil_append, List.take, List.drop]
  by_cases h24 : i < 24
  · rw [getLsbD_word64_of_8 _ _ _ _ _ _ _ _ (40 + i) (by omega)]
    simp only [h24, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    split_ifs <;> try omega
    all_goals
      simp only [BitVec.getLsbD_extractLsb']
      rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega
  · rw [getLsbD_word64_ge (k := 40 + i) (by omega)]
    simp only [hi, h24, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_or]
    congr 1; omega

private theorem ptsTo_split_at {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (k : Nat)
    (hk : k ≤ bs.length) (hbnd : bs.length < 2 ^ 64 := by omega) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have hdl : (bs.drop k).length = bs.length - k := List.length_drop
  have ha := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by omega)
  rw [List.take_append_drop, hlen] at ha
  exact ha

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact ptsTo_uninit_of_full p bs

private theorem bupd_pair {A B C D : SepProp} (ha : A ⊢ |==> C) (hb : B ⊢ |==> D) :
    A ∗ B ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono ha hb) (bupd_sepConj C D)

private theorem pack_exact_vec_seed (block : BitVec 64 → Nat → SepProp) (p buf : BitVec 64)
    (bs : List (BitVec 8)) (hp : p.toNat + 24 ≤ 2 ^ 64)
    (hlen63 : bs.length < 2 ^ 63) (hbuf_nz : buf ≠ 0#64) (hbuf_bnd : buf.toNat + bs.length ≤ 2 ^ 64)
    (h1 : 1 ≤ bs.length) :
    (ptsToU64 p .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (p + 8#64) .full buf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo buf .full bs ∗ block buf bs.length) ⊢
    RustVecU8Own block p .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  have hnz : bs.length ≠ 0 := by omega
  simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  refine pure_sepConj_intro_left ⟨hp, Nat.le_refl _, hlen63, hbuf_nz, hbuf_bnd⟩ ?_
  sep_perm

private theorem ptsTo_u64_append3 (p : BitVec 64) (a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b ++ leBytes64 c) := by
  dsimp only [ptsToU64]
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b ++ leBytes64 c) (by simp)
  have h2 := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := leBytes64 b) (bs2 := leBytes64 c) (by simp)
  simp only [length_leBytes64] at h1 h2
  rw [List.append_assoc, h1, h2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem trunc32_or_shl32 (x : BitVec 32) (u : BitVec 64) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x)) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 u) <<< 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt64 : i < 64 := by omega
  have hlt32 : i < 32 := hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hlt32, hlt64, decide_true, Bool.true_and, Bool.not_true,
    Bool.and_false, Bool.false_and, Bool.or_false]

private theorem pack_sret_seed_mkg (block : BitVec 64 → Nat → SepProp)
    (sretPtr clBuf : BitVec 64) (mk0 : MessageKeyGenerator)
    (w0 w20 : BitVec 64) (u40 : BitVec 16) (u42 u67 u83 : BitVec 8)
    (u43 u51 u59 u75 : BitVec 64) (u71 u84 : BitVec 32) (b68 : List (BitVec 8))
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_58 : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (h1 : 1 ≤ mk0.seed.length) (hclLen63 : mk0.seed.length < 2 ^ 63)
    (hclBuf_nz : clBuf ≠ 0#64) (hclBuf_bnd : clBuf.toNat + mk0.seed.length ≤ 2 ^ 64)
    (hw0 : w0.truncate 32 = 1#32) (hw20 : w20.truncate 32 = mk0.counter) (hb68 : b68.length = 3) :
    (ptsToU64 sretPtr .full w0 ∗
     ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
     ptsToU64 (sretPtr + 16#64) .full clBuf ∗
     ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
     ptsTo clBuf .full mk0.seed ∗ block clBuf mk0.seed.length ∗
     ptsToU64 (sretPtr + 32#64) .full w20 ∗
     ptsToU16 (sretPtr + 40#64) .full u40 ∗
     ptsToU8 (sretPtr + 42#64) .full u42 ∗
     ptsToU64 (sretPtr + 43#64) .full u43 ∗
     ptsToU64 (sretPtr + 51#64) .full u51 ∗
     ptsToU64 (sretPtr + 59#64) .full u59 ∗
     ptsToU8 (sretPtr + 67#64) .full u67 ∗
     ptsTo (sretPtr + 68#64) .full b68 ∗
     ptsToU32 (sretPtr + 71#64) .full u71 ∗
     ptsToU64 (sretPtr + 75#64) .full u75 ∗
     ptsToU8 (sretPtr + 83#64) .full u83 ∗
     ptsToU32 (sretPtr + 84#64) .full u84) ⊢
    MessageKeyGenValOwn block sretPtr .full (.seed mk0) := by
  dsimp only [MessageKeyGenValOwn]
  have htake4 : ∀ x : BitVec 64, (leBytes64 x).take 4 = leBytes32 (x.truncate 32) := by
    intro x
    rw [AtomSep.leBytes64_eq_append32, List.take_append_of_le_length (by simp)]
    have h4 : (leBytes32 (x.extractLsb' 0 32)).take 4 = leBytes32 (x.extractLsb' 0 32) :=
      List.take_of_length_le (Nat.le_of_eq (length_leBytes32 _))
    rw [h4]; rfl
  have hw0_sp : ptsToU64 sretPtr .full w0 =
      (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full ((leBytes64 w0).drop 4)) := by
    dsimp only [ptsToU64, ptsToU32]
    rw [ptsTo_split_at (k := 4) (by simp) (by simp), htake4, hw0]
  have hw20_sp : ptsToU64 (sretPtr + 32#64) .full w20 =
      (ptsToU32 (sretPtr + 0x20#64) .full mk0.counter ∗
       ptsTo (sretPtr + 36#64) .full ((leBytes64 w20).drop 4)) := by
    dsimp only [ptsToU64, ptsToU32]
    rw [ptsTo_split_at (k := 4) (by simp) (by simp), htake4, hw20]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  set tail52 : List (BitVec 8) :=
    (leBytes64 w20).drop 4 ++ leBytes16 u40 ++ [u42] ++ leBytes64 u43 ++ leBytes64 u51 ++
    leBytes64 u59 ++ [u67] ++ b68 ++ leBytes32 u71 ++ leBytes64 u75 ++ [u83] ++ leBytes32 u84
  have ht52_len : tail52.length = 52 := by simp [tail52, hb68]
  have ht52_join :
      (ptsTo (sretPtr + 36#64) .full ((leBytes64 w20).drop 4) ∗
       ptsToU16 (sretPtr + 40#64) .full u40 ∗ ptsToU8 (sretPtr + 42#64) .full u42 ∗
       ptsToU64 (sretPtr + 43#64) .full u43 ∗ ptsToU64 (sretPtr + 51#64) .full u51 ∗
       ptsToU64 (sretPtr + 59#64) .full u59 ∗ ptsToU8 (sretPtr + 67#64) .full u67 ∗
       ptsTo (sretPtr + 68#64) .full b68 ∗ ptsToU32 (sretPtr + 71#64) .full u71 ∗
       ptsToU64 (sretPtr + 75#64) .full u75 ∗ ptsToU8 (sretPtr + 83#64) .full u83 ∗
       ptsToU32 (sretPtr + 84#64) .full u84) ⊢
      ptsTo (sretPtr + 0x24#64) .full tail52 := by
    dsimp only [tail52, ptsToU8, ptsToU16, ptsToU32, ptsToU64]
    simp only [List.append_assoc]
    repeat (rw [ptsTo_append (by simp [hb68])]; simp only [List.length_drop, length_leBytes64,
      length_leBytes32, length_leBytes16, List.length_singleton, hb68, BitVec.add_assoc, BitVec.reduceAdd])
    sep_perm
  have hvec_ok := pack_exact_vec_seed block (sretPtr + 8#64) clBuf mk0.seed
    (by bv_omega) hclLen63 hclBuf_nz hclBuf_bnd h1
  refine Entails.trans ?_ (sepExists_intro _ ((leBytes64 w0).drop 4))
  refine Entails.trans ?_ (sepExists_intro _ tail52)
  refine pure_sepConj_intro_left ⟨hsret_al, hsret_58, by simp, ht52_len⟩ ?_
  rw [hw0_sp, hw20_sp]
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono hvec_ok (sepConj_mono Entails.rfl ht52_join))))
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- `Bug15` `RatchetState::consume_message_key` satisfies `bug15ConsumeMkHitSpec` (`0-sorry`). -/
theorem bug15_consume_mk_hit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (idx : Nat) (rc : ReceiverChain) (mk0 : MessageKeyGenerator) (mksTail : List MessageKeyGenerator)
    (physAvail slotsAvail : Nat)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven_cmk : ∀ off, pl.veneerAt bug15ConsumeMkAtom.id off = none)
    (hno_ven_clone : ∀ off, pl.veneerAt bug15MkCloneAtom.id off = none)
    (hcode_cmk : ctx ⊢ CodeAtomLoaded bug15ConsumeMkAtom pl)
    (hcode_clone : ctx ⊢ CodeAtomLoaded bug15MkCloneAtom pl)
    (hmc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hfind : ∀ bufPtr rcs,
      AbiCallOk onExit (pl.atomAddr bug15FindRecvChainIdxAtomId) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk)) :
    AbiCallOk onExit (pl.atomAddr bug15ConsumeMkAtom.id) ctx
      (bug15ConsumeMkHitSpec m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr idx rc mk0 mksTail
        physAvail slotsAvail (bug15ConsumeMkStackNeed m.mallocStackNeed)) := by
  let mcs := max (bug15MkCloneStackNeed m.mallocStackNeed) 384
  have hcallees : VDec.Lift.CalleeAbiEnv onExit bug15ConsumeMkAtom pl ctx mcs
      bug15ConsumeMkMachCFG.symSigs (consumeMkCallees m dqEk theirEkPtr theirEk)
      bug15ConsumeMkMachCFG.sretSyms := by
    refine calleeAbiEnv_ofList fun i _ h => ?_
    match i with
    | 0 =>
      cases h
      exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hno_ven_cmk r.offset)
        fun _ ⟨dstP, srcP, dq0, mk, pa, sa, hs⟩ =>
          ⟨_, hs, {}, by dsimp [bug15MkCloneSeedSpec, mcs]; omega,
            bug15_mk_clone_seed_ok m dstP srcP dq0 mk pa sa hrtPl hsym_mc hno_ven_clone
              hcode_clone hmc hrt hm⟩
    | 1 =>
      cases h
      exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hno_ven_cmk r.offset)
        fun _ ⟨bufP, rcs0, hs⟩ =>
          ⟨_, hs, {}, by dsimp [findReceiverChainIndexSpec, mcs]; omega, hfind bufP rcs0⟩
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 =>
      cases h; exact VDec.Lift.calleeEntryOk_data
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug15ConsumeMkAtom bug15ConsumeMkMachCFG bug15ConsumeMkHints bug15ConsumeMkIR
    (consumeMkCallees m dqEk theirEkPtr theirEk)
    (bug15ConsumeMkHitSpec m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr idx rc mk0 mksTail
      physAvail slotsAvail (bug15ConsumeMkStackNeed m.mallocStackNeed))
    7 0 mcs hcode_cmk bug15ConsumeMk_decompiled bug15ConsumeMk_all64 rfl rfl rfl rfl
    {} hcallees (irFnOkWith_abiSret7 fun ab sret a0 a1 a2 a3 a4 a5 a6 hab => ?_)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [mcs]; omega))
  dsimp only [bug15ConsumeMkHitSpec, bug15ConsumeMkIR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsret_al, hsret_58,
    haddr_63, haddr_bnd, hctr_lt, hfind_eq, hget_rc, hmks_eq, hmk0_ctr, hseed1, hseedMax, hpa, hsa⟩
  subst sret; subst a0; subst a1; subst a2; subst a5; subst a6
  -- Unpack ChainKeyAt to read ck.index at ckPtr + 0x20
  have hunf_ck : ChainKeyAt ckPtr dqCk ck =
      (⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
        ptsTo ckPtr dqCk (CryptoGames.HMAC.keyToBytes32 ck.key) ∗
        ptsToU32 (ckPtr + 32#64) dqCk ck.index) := rfl
  ir_sep_rw [hunf_ck]
  ir_pure_left hck36
  have hck32 : ckPtr + (32 : BitVec 64) = ckPtr + 0x20#64 := by bv_omega
  rw [hck32]
  -- Split alloca 0 (16 B) and alloca 1 (288 B)
  have ha0_sp : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) := by
    have s := ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by decide)
    exact s
  have ha1_sp : ptsToUninit (ab 1) 288 =
      (ptsToUninit (ab 1) 8 ∗ ptsToUninit (ab 1 + 8#64) 20 ∗
       ptsToUninit (ab 1 + 28#64) 4 ∗
       ptsToUninit (ab 1 + 32#64) 8 ∗ ptsToUninit (ab 1 + 32#64 + 8#64) 8 ∗
       ptsToUninit (ab 1 + 48#64) 4 ∗ ptsToUninit (ab 1 + 52#64) 4 ∗
       ptsToUninit (ab 1 + 56#64) 8 ∗
       ptsToUninit (ab 1 + 64#64) 2 ∗ ptsToUninit (ab 1 + 66#64) 1 ∗
       ptsToUninit (ab 1 + 67#64) 8 ∗ ptsToUninit (ab 1 + 75#64) 61 ∗
       ptsToUninit (ab 1 + 136#64) 104 ∗
       ptsToUninit (ab 1 + 240#64) 48) := by
    have s1 := ptsToUninit_add (addr := ab 1) (m := 240) (n := 48) (by decide)
    have s2 := ptsToUninit_add (addr := ab 1) (m := 136) (n := 104) (by decide)
    have s3 := ptsToUninit_add (addr := ab 1) (m := 75) (n := 61) (by decide)
    have s4 := ptsToUninit_add (addr := ab 1) (m := 67) (n := 8) (by decide)
    have s5 := ptsToUninit_add (addr := ab 1) (m := 66) (n := 1) (by decide)
    have s6 := ptsToUninit_add (addr := ab 1) (m := 64) (n := 2) (by decide)
    have s7 := ptsToUninit_add (addr := ab 1) (m := 56) (n := 8) (by decide)
    have s8 := ptsToUninit_add (addr := ab 1) (m := 52) (n := 4) (by decide)
    have s9 := ptsToUninit_add (addr := ab 1) (m := 48) (n := 4) (by decide)
    have s10 := ptsToUninit_add (addr := ab 1) (m := 40) (n := 8) (by decide)
    have s11 := ptsToUninit_add (addr := ab 1) (m := 32) (n := 8) (by decide)
    have s12 := ptsToUninit_add (addr := ab 1) (m := 28) (n := 4) (by decide)
    have s13 := ptsToUninit_add (addr := ab 1) (m := 8) (n := 20) (by decide)
    conv_lhs =>
      rw [show ptsToUninit (ab 1) 288 = ptsToUninit (ab 1) (240 + 48) from rfl, s1,
          show ptsToUninit (ab 1) 240 = ptsToUninit (ab 1) (136 + 104) from rfl, s2,
          show ptsToUninit (ab 1) 136 = ptsToUninit (ab 1) (75 + 61) from rfl, s3,
          show ptsToUninit (ab 1) 75 = ptsToUninit (ab 1) (67 + 8) from rfl, s4,
          show ptsToUninit (ab 1) 67 = ptsToUninit (ab 1) (66 + 1) from rfl, s5,
          show ptsToUninit (ab 1) 66 = ptsToUninit (ab 1) (64 + 2) from rfl, s6,
          show ptsToUninit (ab 1) 64 = ptsToUninit (ab 1) (56 + 8) from rfl, s7,
          show ptsToUninit (ab 1) 56 = ptsToUninit (ab 1) (52 + 4) from rfl, s8,
          show ptsToUninit (ab 1) 52 = ptsToUninit (ab 1) (48 + 4) from rfl, s9,
          show ptsToUninit (ab 1) 48 = ptsToUninit (ab 1) (40 + 8) from rfl, s10,
          show ptsToUninit (ab 1) 40 = ptsToUninit (ab 1) (32 + 8) from rfl, s11,
          show ptsToUninit (ab 1) 32 = ptsToUninit (ab 1) (28 + 4) from rfl, s12,
          show ptsToUninit (ab 1) 28 = ptsToUninit (ab 1) (8 + 20) from rfl, s13]
    rw [show ab 1 + 40#64 = ab 1 + 32#64 + 8#64 by bv_omega]
    simp only [sepConj_assoc]
  ir_sep_rw [ha0_sp]
  ir_sep_rw [ha1_sp]
  -- Block 0: compare counter < ck.index -> CS false -> B1
  ir_blk bug15ConsumeMk_ir_0
  ir_branch hbr0
  · exfalso; simp only [AtomSep.subPState_c, hx3, decide_eq_true_eq] at hbr0; bv_omega
  -- Repack ChainKeyAt immediately (never touched again after Block 0)
  have hpack_ck :
      (ptsTo ckPtr dqCk (CryptoGames.HMAC.keyToBytes32 ck.key) ∗
       ptsToU32 (ckPtr + 0x20#64) dqCk ck.index) ⊢
      ChainKeyAt ckPtr dqCk ck := by
    rw [hunf_ck]; exact pure_sepConj_intro_left hck36 Entails.rfl
  ir_sep_rw [hpack_ck]
  -- Unpack RatchetStateOwn -> VecProtoChainOwn
  have hunf_rs : RatchetStateOwn m.Block rsPtr .full rs =
      (∃ₛ pad : List (BitVec 8),
        ⌜rsPtr.toNat + 176 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
        ptsTo (rsPtr + 0x80#64) .full (CryptoGames.HMAC.keyToBytes32 rs.rootKey) ∗
        ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
        ptsTo (rsPtr + 0xac#64) .full pad) := rfl
  ir_sep_rw [hunf_rs]
  ir_exists rsPad; ir_pure_left ⟨hrs176, hrsPad⟩
  have hunf_vcs : VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜rsPtr.toNat + 24 ≤ 2 ^ 64 ∧
          (rs.receiverChains.map ProtoChainData.ofReceiverChain).length ≤ cap ∧
          cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
          bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 rsPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rsPtr + 8#64) .full bufPtr ∗
        ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 (rs.receiverChains.map ProtoChainData.ofReceiverChain).length) ∗
        (if cap = 0 then emp
         else ProtoChainSliceOwn m.Block bufPtr .full (rs.receiverChains.map ProtoChainData.ofReceiverChain) ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (rs.receiverChains.map ProtoChainData.ofReceiverChain).length))
                (104 * (cap - (rs.receiverChains.map ProtoChainData.ofReceiverChain).length)) ∗
              m.Block bufPtr (104 * cap)
            else emp))) := rfl
  ir_sep_rw [hunf_vcs]
  ir_exists rcCap; ir_exists rcBuf
  ir_pure_left ⟨hrs24, hrcLe, hrc63, hrc104_63, hrcBuf_nz, hrcBuf_al, hrcBuf_bnd⟩
  have hidx_lt : idx < rs.receiverChains.length :=
    (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind_eq).1
  have hrcCap_nz : rcCap ≠ 0 := by simp at hrcLe; omega
  simp only [hrcCap_nz, ↓reduceIte, List.length_map]
  -- Block 1: loadPair64 (rcBuf, rcs.length), call find_receiver_chain_index -> some idx -> B2
  ir_blk bug15ConsumeMk_ir_1
  ir_call (findReceiverChainIndexSpec m.Block rcBuf theirEkPtr .full dqEk rs.receiverChains theirEk) with tagV idxV
  · rw [hfind_eq]
    ir_pure_left ⟨htagV, hidxV⟩
    subst htagV; subst hidxV
    ir_steps
    ir_branch hbr1; · exfalso; revert hbr1; decide
    -- Block 2: bounds check idx < rcs.length -> CS false -> B3
    ir_blk bug15ConsumeMk_ir_2
    ir_branch hbr2
    · exfalso
      simp only [AtomSep.subPState_c, decide_eq_true_eq] at hbr2
      have hrcLe' : rs.receiverChains.length ≤ rcCap := by simpa using hrcLe
      have h1 : idx < 2 ^ 64 := by omega
      have h2 : rs.receiverChains.length < 2 ^ 64 := by omega
      have hle := BitVec.le_def.mp hbr2
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hle
      omega
    -- Split ProtoChainSliceOwn at idx
    have hmap_get : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
        some (.ofReceiverChain rc) := by
      rw [List.getElem?_map, hget_rc]; rfl
    have hsplit_rc := protoChainSliceOwn_split m.Block .full
      (rs.receiverChains.map ProtoChainData.ofReceiverChain) rcBuf idx (.ofReceiverChain rc) hmap_get
    ir_sep_rw [hsplit_rc]
    -- Unpack rc's ProtoChainOwn -> VecProtoMessageKeyOwn -> mk0
    set rcPtr : BitVec 64 := rcBuf + BitVec.ofNat 64 (104 * idx)
    have hunf_rc : ProtoChainOwn m.Block rcPtr .full (.ofReceiverChain rc) =
        (⌜rcPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
          RustVecU8Own m.Block rcPtr .full rc.senderRatchetKey.serialize ∗
          RustVecU8Own m.Block (rcPtr + 24#64) .full [] ∗
          VecProtoMessageKeyOwn m.Block (rcPtr + 48#64) .full (rc.messageKeys.map .ofGenerator) ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainKeyOwn m.Block (rcPtr + 72#64) .full
            (rc.chainKey.map .ofChainKey)) := rfl
    ir_sep_rw [hunf_rc]
    ir_pure_left hrcPtr104
    have hunf_vmk : VecProtoMessageKeyOwn m.Block (rcPtr + 48#64) .full (rc.messageKeys.map .ofGenerator) =
        (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜(rcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧
            (rc.messageKeys.map ProtoMessageKeyData.ofGenerator).length ≤ cap ∧
            cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
            bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (rcPtr + 48#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (rcPtr + 48#64 + 8#64) .full bufPtr ∗
          ptsToU64 (rcPtr + 48#64 + 16#64) .full (BitVec.ofNat 64 (rc.messageKeys.map ProtoMessageKeyData.ofGenerator).length) ∗
          (if cap = 0 then emp
           else ProtoMessageKeySliceOwn m.Block bufPtr .full (rc.messageKeys.map ProtoMessageKeyData.ofGenerator) ∗
             (if Dfrac.full = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (rc.messageKeys.map ProtoMessageKeyData.ofGenerator).length))
                  (104 * (cap - (rc.messageKeys.map ProtoMessageKeyData.ofGenerator).length)) ∗
                m.Block bufPtr (104 * cap)
              else emp))) := rfl
    ir_sep_rw [hunf_vmk]
    ir_exists mkCap; ir_exists mkBuf
    ir_pure_left ⟨hmkHdr24, hmkLe, hmkCap63, hmk104_63, hmkBuf_nz, hmkBuf_al, hmkBuf_bnd⟩
    have hmkLen_pos : 1 ≤ rc.messageKeys.length := by rw [hmks_eq]; simp
    have hmkCap_nz : mkCap ≠ 0 := by simp at hmkLe; omega
    simp only [hmkCap_nz, ↓reduceIte, List.length_map]
    -- Normalize rcPtr offsets for B3/B4
    have hmadd_rc : rcBuf + BitVec.ofNat 64 idx * BitVec.zeroExtend 64 104#32 = rcPtr := by
      dsimp only [rcPtr]; congr 1
      show BitVec.ofNat 64 idx * 104#64 = BitVec.ofNat 64 (104 * idx); bv_omega
    have hrc_40 : rcPtr + (48 : BitVec 64) + (16 : BitVec 64) = rcPtr + 0x40#64 := by bv_omega
    have hrc_38 : rcPtr + (48 : BitVec 64) + (8 : BitVec 64) = rcPtr + 0x38#64 := by bv_omega
    rw [hrc_40, hrc_38]
    -- Block 3: load mks.length (> 0) -> B4
    ir_blk bug15ConsumeMk_ir_3
    rw [hmadd_rc]
    ir_steps
    have hmkLen_ne0 : BitVec.ofNat 64 rc.messageKeys.length ≠ 0#64 := by
      intro h0
      have ht := congrArg BitVec.toNat h0
      have hlt : rc.messageKeys.length < 2 ^ 64 := by simp at hmkLe; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
      omega
    ir_branch hbr3; · exfalso; exact hmkLen_ne0 (by simpa using hbr3)
    -- Block 4: load mkBuf -> jump B5
    ir_blk bug15ConsumeMk_ir_4
    -- Unpack head mk0 of ProtoMessageKeySliceOwn to read mk0.counter at mkBuf + 0x60
    have hmk_slice_cons :
        ProtoMessageKeySliceOwn m.Block mkBuf .full (rc.messageKeys.map .ofGenerator) =
          (ProtoMessageKeyOwn m.Block mkBuf .full (.ofGenerator mk0) ∗
           ProtoMessageKeySliceOwn m.Block (mkBuf + 104#64) .full (mksTail.map .ofGenerator)) := by
      rw [hmks_eq]; rfl
    ir_sep_rw [hmk_slice_cons]
    have hunf_mk0 : ProtoMessageKeyOwn m.Block mkBuf .full (.ofGenerator mk0) =
        (∃ₛ pad : List (BitVec 8),
          ⌜mkBuf.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
          RustVecU8Own m.Block mkBuf .full [] ∗
          RustVecU8Own m.Block (mkBuf + 24#64) .full [] ∗
          RustVecU8Own m.Block (mkBuf + 48#64) .full [] ∗
          RustVecU8Own m.Block (mkBuf + 72#64) .full mk0.seed ∗
          ptsToU32 (mkBuf + 96#64) .full mk0.counter ∗
          ptsTo (mkBuf + 100#64) .full pad) := rfl
    ir_sep_rw [hunf_mk0]
    ir_exists mk0Pad; ir_pure_left ⟨hmk0_104, hmk0_pad⟩
    have hmk0_60 : mkBuf + (96 : BitVec 64) = mkBuf + 0x60#64 := by bv_omega
    rw [hmk0_60]
    -- Block 5: load mk0.counter == counter -> EQ true -> B10
    ir_blk bug15ConsumeMk_ir_5
    ir_branch hbr5; swap
    · exfalso; rw [hx3, hmk0_ctr] at hbr5
      have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 counter))) = counter := by bv_omega
      rw [htr, beq_self_eq_true] at hbr5; cases hbr5
    -- Repack mk0 before calling Bug15MkClone
    have hpack_mk0 :
        (RustVecU8Own m.Block mkBuf .full [] ∗
          RustVecU8Own m.Block (mkBuf + 24#64) .full [] ∗
          RustVecU8Own m.Block (mkBuf + 48#64) .full [] ∗
          RustVecU8Own m.Block (mkBuf + 72#64) .full mk0.seed ∗
          ptsToU32 (mkBuf + 0x60#64) .full mk0.counter ∗
          ptsTo (mkBuf + 100#64) .full mk0Pad) ⊢
        ProtoMessageKeyOwn m.Block mkBuf .full (.ofGenerator mk0) := by
      rw [hunf_mk0]
      refine Entails.trans ?_ (sepExists_intro _ mk0Pad)
      refine pure_sepConj_intro_left ⟨hmk0_104, hmk0_pad⟩ Entails.rfl
    ir_sep_apply hpack_mk0
    -- Block 10: call MessageKey::clone(ab 1 + 136, mkBuf) -> load seed.len (> 0) -> B11
    have hab1_136_104 : (ab 1 + 136#64).toNat + 104 ≤ 2 ^ 64 := by
      have h1 := hab.1 1 288 rfl
      have hlim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      bv_omega
    ir_blk bug15ConsumeMk_ir_10
    ir_call (bug15MkCloneSeedSpec m.Heap m.Block (ab 1 + 136#64) mkBuf .full
      (.ofGenerator mk0) physAvail slotsAvail (bug15MkCloneStackNeed m.mallocStackNeed))
    · -- Repack RatchetStateOwn immediately (never touched again after MessageKey::clone)
      have hpack_rs :
          (ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
           ptsToU64 (rsPtr + 8#64) .full rcBuf ∗
           ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
           ProtoChainSliceOwn m.Block rcBuf .full ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
           RustVecU8Own m.Block rcPtr .full rc.senderRatchetKey.serialize ∗
           RustVecU8Own m.Block (rcPtr + 24#64) .full [] ∗
           ptsToU64 (rcPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
           ptsToU64 (rcPtr + 0x38#64) .full mkBuf ∗
           ptsToU64 (rcPtr + 0x40#64) .full (BitVec.ofNat 64 rc.messageKeys.length) ∗
           ProtoMessageKeyOwn m.Block mkBuf .full (.ofGenerator mk0) ∗
           ProtoMessageKeySliceOwn m.Block (mkBuf + 104#64) .full (mksTail.map .ofGenerator) ∗
           ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * rc.messageKeys.length))
             (104 * (mkCap - rc.messageKeys.length)) ∗
           m.Block mkBuf (104 * mkCap) ∗
           LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainKeyOwn m.Block (rcPtr + 72#64) .full
             (rc.chainKey.map .ofChainKey) ∗
           ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * (idx + 1))) .full
             ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1)) ∗
           ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rs.receiverChains.length))
             (104 * (rcCap - rs.receiverChains.length)) ∗
           m.Block rcBuf (104 * rcCap) ∗
           LibsignalBinary.Proofs.Protocol.DefsLayout.OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
           ptsTo (rsPtr + 0x80#64) .full (CryptoGames.HMAC.keyToBytes32 rs.rootKey) ∗
           ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
           ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
           ptsTo (rsPtr + 0xac#64) .full rsPad) ⊢
          RatchetStateOwn m.Block rsPtr .full rs := by
        rw [hunf_rs]
        refine Entails.trans ?_ (sepExists_intro _ rsPad)
        refine pure_sepConj_intro_left ⟨hrs176, hrsPad⟩ ?_
        have hvmk_p :
            (ptsToU64 (rcPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
             ptsToU64 (rcPtr + 0x38#64) .full mkBuf ∗
             ptsToU64 (rcPtr + 0x40#64) .full (BitVec.ofNat 64 rc.messageKeys.length) ∗
             ProtoMessageKeyOwn m.Block mkBuf .full (.ofGenerator mk0) ∗
             ProtoMessageKeySliceOwn m.Block (mkBuf + 104#64) .full (mksTail.map .ofGenerator) ∗
             ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * rc.messageKeys.length))
               (104 * (mkCap - rc.messageKeys.length)) ∗
             m.Block mkBuf (104 * mkCap)) ⊢
            VecProtoMessageKeyOwn m.Block (rcPtr + 48#64) .full (rc.messageKeys.map .ofGenerator) := by
          rw [hunf_vmk]
          refine Entails.trans ?_ (sepExists_intro _ mkCap)
          refine Entails.trans ?_ (sepExists_intro _ mkBuf)
          simp only [hmkCap_nz, ↓reduceIte, List.length_map]
          refine pure_sepConj_intro_left ⟨hmkHdr24, by simpa using hmkLe, hmkCap63, hmk104_63, hmkBuf_nz, hmkBuf_al, hmkBuf_bnd⟩ ?_
          rw [hmk_slice_cons]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        have hrc_p :
            (RustVecU8Own m.Block rcPtr .full rc.senderRatchetKey.serialize ∗
             RustVecU8Own m.Block (rcPtr + 24#64) .full [] ∗
             ptsToU64 (rcPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
             ptsToU64 (rcPtr + 0x38#64) .full mkBuf ∗
             ptsToU64 (rcPtr + 0x40#64) .full (BitVec.ofNat 64 rc.messageKeys.length) ∗
             ProtoMessageKeyOwn m.Block mkBuf .full (.ofGenerator mk0) ∗
             ProtoMessageKeySliceOwn m.Block (mkBuf + 104#64) .full (mksTail.map .ofGenerator) ∗
             ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * rc.messageKeys.length))
               (104 * (mkCap - rc.messageKeys.length)) ∗
             m.Block mkBuf (104 * mkCap) ∗
             LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainKeyOwn m.Block (rcPtr + 72#64) .full
               (rc.chainKey.map .ofChainKey)) ⊢
            ProtoChainOwn m.Block rcPtr .full (.ofReceiverChain rc) := by
          rw [hunf_rc]; refine pure_sepConj_intro_left hrcPtr104 ?_
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono hvmk_p Entails.rfl)))
          sep_perm
        have hvcs_p :
            (ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
             ptsToU64 (rsPtr + 8#64) .full rcBuf ∗
             ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
             ProtoChainSliceOwn m.Block rcBuf .full ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
             RustVecU8Own m.Block rcPtr .full rc.senderRatchetKey.serialize ∗
             RustVecU8Own m.Block (rcPtr + 24#64) .full [] ∗
             ptsToU64 (rcPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
             ptsToU64 (rcPtr + 0x38#64) .full mkBuf ∗
             ptsToU64 (rcPtr + 0x40#64) .full (BitVec.ofNat 64 rc.messageKeys.length) ∗
             ProtoMessageKeyOwn m.Block mkBuf .full (.ofGenerator mk0) ∗
             ProtoMessageKeySliceOwn m.Block (mkBuf + 104#64) .full (mksTail.map .ofGenerator) ∗
             ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * rc.messageKeys.length))
               (104 * (mkCap - rc.messageKeys.length)) ∗
             m.Block mkBuf (104 * mkCap) ∗
             LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainKeyOwn m.Block (rcPtr + 72#64) .full
               (rc.chainKey.map .ofChainKey) ∗
             ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * (idx + 1))) .full
               ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1)) ∗
             ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rs.receiverChains.length))
               (104 * (rcCap - rs.receiverChains.length)) ∗
             m.Block rcBuf (104 * rcCap)) ⊢
            VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) := by
          rw [hunf_vcs]
          refine Entails.trans ?_ (sepExists_intro _ rcCap)
          refine Entails.trans ?_ (sepExists_intro _ rcBuf)
          simp only [hrcCap_nz, ↓reduceIte, List.length_map]
          refine pure_sepConj_intro_left ⟨hrs24, by simpa using hrcLe, hrc63, hrc104_63, hrcBuf_nz, hrcBuf_al, hrcBuf_bnd⟩ ?_
          rw [hsplit_rc]
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono (sepConj_mono Entails.rfl (sepConj_mono hrc_p Entails.rfl)) Entails.rfl))))
          sep_perm
        refine Entails.trans ?_ (sepConj_mono hvcs_p Entails.rfl)
        sep_perm
      ir_sep_rw [hpack_rs]
      -- Unpack exact cloned ProtoMessageKeySeedExactOwn at ab 1 + 136
      have hunf_cl : ProtoMessageKeySeedExactOwn m.Block (ab 1 + 136#64) (.ofGenerator mk0) =
          (∃ₛ buf : BitVec 64, ∃ₛ pad4 : List (BitVec 8),
            ⌜(ab 1 + 136#64).toNat + 104 ≤ 2 ^ 64 ∧ mk0.seed.length < 2 ^ 63 ∧
              buf ≠ 0#64 ∧ buf.toNat + mk0.seed.length ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
            ptsToU64 (ab 1 + 136#64) .full 0#64 ∗ ptsToU64 (ab 1 + 136#64 + 8#64) .full 1#64 ∗
            ptsToU64 (ab 1 + 136#64 + 16#64) .full 0#64 ∗
            ptsToU64 (ab 1 + 136#64 + 24#64) .full 0#64 ∗ ptsToU64 (ab 1 + 136#64 + 32#64) .full 1#64 ∗
            ptsToU64 (ab 1 + 136#64 + 40#64) .full 0#64 ∗
            ptsToU64 (ab 1 + 136#64 + 48#64) .full 0#64 ∗ ptsToU64 (ab 1 + 136#64 + 56#64) .full 1#64 ∗
            ptsToU64 (ab 1 + 136#64 + 64#64) .full 0#64 ∗
            ptsToU64 (ab 1 + 136#64 + 72#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
            ptsToU64 (ab 1 + 136#64 + 80#64) .full buf ∗
            ptsToU64 (ab 1 + 136#64 + 88#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
            ptsTo buf .full mk0.seed ∗ m.Block buf mk0.seed.length ∗
            ptsToU32 (ab 1 + 136#64 + 96#64) .full mk0.counter ∗
            ptsTo (ab 1 + 136#64 + 100#64) .full pad4) := rfl
      ir_sep_rw [hunf_cl]
      ir_exists clBuf; ir_exists clPad4
      ir_pure_left ⟨hcl104, hclLen63, hclBuf_nz, hclBuf_bnd, hclPad4⟩
      -- Finish Block 10: load seed.len at ab 1 + 136 + 0x58 (= ab 1 + 224)
      have h136_58 : ab 1 + (136 : BitVec 64) + (88 : BitVec 64) = ab 1 + 136#64 + 0x58#64 := by bv_omega
      rw [h136_58]
      ir_steps
      have hseed_ne0 : BitVec.ofNat 64 mk0.seed.length ≠ 0#64 := by
        intro h0
        have ht := congrArg BitVec.toNat h0
        have hlt : mk0.seed.length < 2 ^ 64 := Nat.lt_of_le_of_lt hseedMax (by decide)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
        omega
      ir_branch hbr10; · exfalso; exact hseed_ne0 (by simpa using hbr10)
      -- Prepare Block 11 byte-sliced view of cloned seed Vec header (ab 1 + 208..232)
      set sLen64 : BitVec 64 := BitVec.ofNat 64 mk0.seed.length
      set bs24 : List (BitVec 8) := leBytes64 sLen64 ++ leBytes64 clBuf ++ leBytes64 sLen64
      have hbs24_len : bs24.length = 24 := by simp [bs24]
      set h16 : BitVec 16 := word16OfBytesLE (bs24.take 2) 0
      set b8 : BitVec 8 := (bs24.drop 2).take 1 |>.getD 0 0#8
      set w3 : BitVec 64 := word64OfBytesLE ((bs24.drop 3).take 8) 0
      set w11 : BitVec 64 := word64OfBytesLE ((bs24.drop 11).take 8) 0
      have hbs24_split :
          (ptsToU64 (ab 1 + 136#64 + 72#64) .full sLen64 ∗
           ptsToU64 (ab 1 + 136#64 + 80#64) .full clBuf ∗
           ptsToU64 (ab 1 + 136#64 + 0x58#64) .full sLen64) =
          (ptsToU16 (ab 1 + 136#64 + 0x48#64) .full h16 ∗
           ptsToU8 (ab 1 + 136#64 + 0x4a#64) .full b8 ∗
           ptsToU64 (ab 1 + 136#64 + 0x4b#64) .full w3 ∗
           ptsToU64 (ab 1 + 136#64 + 0x53#64) .full w11 ∗
           ptsTo (ab 1 + 227#64) .full (bs24.drop 19)) := by
        have hp3 := ptsTo_u64_append3 (ab 1 + 136#64 + 72#64) sLen64 clBuf sLen64
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp3 ⊢
        rw [hp3]
        change ptsTo (ab 1 + 208#64) .full bs24 = _
        rw [ptsTo_split_at (k := 2) (by omega) (by omega),
            ptsTo_split_at (addr := ab 1 + 208#64 + 2#64) (k := 1) (by simp [hbs24_len]) (by simp [hbs24_len]),
            ptsTo_split_at (addr := ab 1 + 208#64 + 2#64 + 1#64) (k := 8) (by simp [hbs24_len]) (by simp [hbs24_len]),
            ptsTo_split_at (addr := ab 1 + 208#64 + 2#64 + 1#64 + 8#64) (k := 8) (by simp [hbs24_len]) (by simp [hbs24_len])]
        simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
        have hl2 : leBytes16 h16 = bs24.take 2 :=
          leBytes16_word16_eq _ (by simp [hbs24_len])
        have hl1 : [b8] = (bs24.drop 2).take 1 := by
          dsimp only [b8]
          have hlen1 : ((bs24.drop 2).take 1).length = 1 := by simp [hbs24_len]
          rcases hxs : (bs24.drop 2).take 1 with _ | ⟨x, _ | _⟩ <;> simp_all
        have hl8a : leBytes64 w3 = (bs24.drop 3).take 8 :=
          leBytes64_word64_eq _ (by simp [hbs24_len])
        have hl8b : leBytes64 w11 = (bs24.drop 11).take 8 :=
          leBytes64_word64_eq _ (by simp [hbs24_len])
        dsimp only [ptsToU16, ptsToU8, ptsToU64]
        rw [hl2, hl1, hl8a, hl8b]
      ir_sep_rw [hbs24_split]
      have h136_eq : ab 1 + 288#64 + 0xffffffffffffff68#64 = ab 1 + 136#64 := by bv_omega
      have h232_eq : ab 1 + 288#64 + 0xffffffffffffffc8#64 = ab 1 + 136#64 + 96#64 := by bv_omega
      -- Block 11: byte-copy seed cap/ptr/len pieces to ab 1 + 64..75, check cipherKey.cap == 0 -> B13
      ir_blk bug15ConsumeMk_ir_11
      ir_branch hbr11; swap; · exfalso; revert hbr11; decide
      -- Block 13: check macKey.cap == 0, store w3 at ab 1 + 0 -> B15
      ir_blk bug15ConsumeMk_ir_13
      ir_branch hbr13; swap; · exfalso; revert hbr13; decide
      -- Block 15: check iv.cap == 0, set discr = 1 -> B17
      ir_blk bug15ConsumeMk_ir_15
      ir_branch hbr15; swap; · exfalso; revert hbr15; decide
      -- Merge ab 1 + 64..75 into ptsToU64 (ab 1 + 64) sLen64 ∗ ptsTo (ab 1 + 72) tail3
      have h64_merge :
          (ptsToU16 (ab 1 + 64#64) .full h16 ∗
           ptsToU8 (ab 1 + 66#64) .full b8 ∗
           ptsToU64 (ab 1 + 67#64) .full w3) =
          (ptsToU64 (ab 1 + 64#64) .full sLen64 ∗
           ptsTo (ab 1 + 72#64) .full ((leBytes64 w3).drop 5)) := by
        dsimp only [ptsToU16, ptsToU8, ptsToU64]
        have ha1 := ptsTo_append (addr := ab 1 + 64#64) (dq := .full)
          (bs1 := leBytes16 h16) (bs2 := [b8] ++ leBytes64 w3) (by simp)
        have ha2 := ptsTo_append (addr := ab 1 + 66#64) (dq := .full)
          (bs1 := [b8]) (bs2 := leBytes64 w3) (by simp)
        simp only [length_leBytes16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
        rw [← ha2, ← ha1]
        have hsp := ptsTo_split_at (addr := ab 1 + 64#64) (dq := .full)
          (bs := leBytes16 h16 ++ [b8] ++ leBytes64 w3) (k := 8) (by simp) (by simp)
        rw [List.append_assoc] at hsp
        rw [hsp]
        have hcap_eq : (leBytes16 h16 ++ ([b8] ++ leBytes64 w3)).take 8 = leBytes64 sLen64 := by
          have hsh := word64_shuf_cap sLen64 clBuf
          have htake : (leBytes64 sLen64 ++ leBytes64 clBuf).take 2 = bs24.take 2 := by
            dsimp only [bs24]; symm
            exact List.take_append_of_le_length (by simp)
          have hdrop2 : ((leBytes64 sLen64 ++ leBytes64 clBuf).drop 2).take 1 = (bs24.drop 2).take 1 := by
            dsimp only [bs24]; symm
            rw [List.drop_append_of_le_length (by simp : 2 ≤ (leBytes64 sLen64 ++ leBytes64 clBuf).length),
                List.take_append_of_le_length (by simp)]
          have hdrop3 : ((leBytes64 sLen64 ++ leBytes64 clBuf).drop 3).take 8 = (bs24.drop 3).take 8 := by
            dsimp only [bs24]; symm
            rw [List.drop_append_of_le_length (by simp : 3 ≤ (leBytes64 sLen64 ++ leBytes64 clBuf).length),
                List.take_append_of_le_length (by simp)]
          dsimp only at hsh
          rw [htake, hdrop2, hdrop3] at hsh
          have h8 : ((leBytes16 h16 ++ [b8] ++ leBytes64 w3).take 8).length = 8 := by simp
          have hle := leBytes64_word64_eq _ h8
          rw [hsh] at hle
          simpa [List.append_assoc] using hle.symm
        have hdrop_eq : (leBytes16 h16 ++ ([b8] ++ leBytes64 w3)).drop 8 = (leBytes64 w3).drop 5 := by
          have h1 := length_leBytes16 h16
          rw [List.drop_append, h1]; simp
        rw [hcap_eq, hdrop_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have htr_b8 : BitVec.truncate 8 (BitVec.zeroExtend 32 b8) = b8 := by bv_omega
      have htr_h16 : BitVec.truncate 16 (BitVec.zeroExtend 32 h16) = h16 := by bv_omega
      rw [htr_b8, htr_h16]
      ir_sep_rw [h64_merge]
      -- Materialize uninit alloca 0 + 8 (8 B) for Block 17
      ir_materialize_uninit (ab 0 + 8#64), bsA0, hbsA0
      -- Block 17: load sLen64, uA0, w3; reconstruct clBuf and sLen64; check 1 == 2 -> B18
      ir_blk bug15ConsumeMk_ir_17
      ir_branch hbr17; · exfalso; revert hbr17; decide
      -- Simplify reconstructed clBuf and sLen64
      have hptr_rec : (w3 >>> 40) ||| (w11 <<< 24) = clBuf := word64_shuf_ptr sLen64 clBuf sLen64
      have hlen_rec : (w11 >>> 40) ||| ((sLen64 >>> 24) <<< 24) = sLen64 := word64_shuf_len sLen64 clBuf sLen64
      -- Materialize ab 1 + 240..288 (48 B uninit padding read by Block 18)
      ir_materialize_uninit (ab 1 + 240#64), bs240, hbs240
      have hbs240_sp1 : ptsTo (ab 1 + 240#64) .full bs240 =
          (ptsTo (ab 1 + 240#64) .full (bs240.take 4) ∗
           ptsTo (ab 1 + 244#64) .full ((bs240.drop 4).take 4) ∗
           ptsTo (ab 1 + 248#64) .full ((bs240.drop 8).take 8) ∗
           ptsTo (ab 1 + 256#64) .full ((bs240.drop 16).take 1) ∗
           ptsTo (ab 1 + 257#64) .full ((bs240.drop 17).take 7) ∗
           ptsTo (ab 1 + 264#64) .full ((bs240.drop 24).take 2) ∗
           ptsTo (ab 1 + 266#64) .full ((bs240.drop 26).take 1) ∗
           ptsTo (ab 1 + 267#64) .full (bs240.drop 27)) := by
        rw [ptsTo_split_at (k := 4) (by omega) (by omega),
            ptsTo_split_at (addr := ab 1 + 240#64 + 4#64) (k := 4) (by simp [hbs240]) (by simp [hbs240]),
            ptsTo_split_at (addr := ab 1 + 240#64 + 4#64 + 4#64) (k := 8) (by simp [hbs240]) (by simp [hbs240]),
            ptsTo_split_at (addr := ab 1 + 240#64 + 4#64 + 4#64 + 8#64) (k := 1) (by simp [hbs240]) (by simp [hbs240]),
            ptsTo_split_at (addr := ab 1 + 240#64 + 4#64 + 4#64 + 8#64 + 1#64) (k := 7) (by simp [hbs240]) (by simp [hbs240]),
            ptsTo_split_at (addr := ab 1 + 240#64 + 4#64 + 4#64 + 8#64 + 1#64 + 7#64) (k := 2) (by simp [hbs240]) (by simp [hbs240]),
            ptsTo_split_at (addr := ab 1 + 240#64 + 4#64 + 4#64 + 8#64 + 1#64 + 7#64 + 2#64) (k := 1) (by simp [hbs240]) (by simp [hbs240])]
        simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
      ir_sep_rw [hbs240_sp1]
      -- Split sretPtr (0x58 = 88 B) for Block 18 + Block 19 stores
      have hsret_sp : ptsToUninit sretPtr 0x58 =
          (ptsToUninit sretPtr 8 ∗
           ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
           ptsToUninit (sretPtr + 24#64) 8 ∗
           ptsToUninit (sretPtr + 32#64) 8 ∗
           ptsToUninit (sretPtr + 40#64) 2 ∗ ptsToUninit (sretPtr + 42#64) 1 ∗
           ptsToUninit (sretPtr + 43#64) 8 ∗ ptsToUninit (sretPtr + 51#64) 8 ∗
           ptsToUninit (sretPtr + 59#64) 8 ∗ ptsToUninit (sretPtr + 67#64) 1 ∗
           ptsToUninit (sretPtr + 68#64) 4 ∗ ptsToUninit (sretPtr + 72#64) 3 ∗
           ptsToUninit (sretPtr + 75#64) 8 ∗ ptsToUninit (sretPtr + 83#64) 1 ∗
           ptsToUninit (sretPtr + 84#64) 4) := by
        have s1 := ptsToUninit_add (addr := sretPtr) (m := 84) (n := 4) (by decide)
        have s2 := ptsToUninit_add (addr := sretPtr) (m := 83) (n := 1) (by decide)
        have s3 := ptsToUninit_add (addr := sretPtr) (m := 75) (n := 8) (by decide)
        have s4 := ptsToUninit_add (addr := sretPtr) (m := 72) (n := 3) (by decide)
        have s5 := ptsToUninit_add (addr := sretPtr) (m := 68) (n := 4) (by decide)
        have s6 := ptsToUninit_add (addr := sretPtr) (m := 67) (n := 1) (by decide)
        have s7 := ptsToUninit_add (addr := sretPtr) (m := 59) (n := 8) (by decide)
        have s8 := ptsToUninit_add (addr := sretPtr) (m := 51) (n := 8) (by decide)
        have s9 := ptsToUninit_add (addr := sretPtr) (m := 43) (n := 8) (by decide)
        have s10 := ptsToUninit_add (addr := sretPtr) (m := 42) (n := 1) (by decide)
        have s11 := ptsToUninit_add (addr := sretPtr) (m := 40) (n := 2) (by decide)
        have s12 := ptsToUninit_add (addr := sretPtr) (m := 32) (n := 8) (by decide)
        have s13 := ptsToUninit_add (addr := sretPtr) (m := 24) (n := 8) (by decide)
        have s14 := ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)
        have s15 := ptsToUninit_add (addr := sretPtr) (m := 8) (n := 8) (by decide)
        conv_lhs =>
          rw [show ptsToUninit sretPtr 0x58 = ptsToUninit sretPtr (84 + 4) from rfl, s1,
              show ptsToUninit sretPtr 84 = ptsToUninit sretPtr (83 + 1) from rfl, s2,
              show ptsToUninit sretPtr 83 = ptsToUninit sretPtr (75 + 8) from rfl, s3,
              show ptsToUninit sretPtr 75 = ptsToUninit sretPtr (72 + 3) from rfl, s4,
              show ptsToUninit sretPtr 72 = ptsToUninit sretPtr (68 + 4) from rfl, s5,
              show ptsToUninit sretPtr 68 = ptsToUninit sretPtr (67 + 1) from rfl, s6,
              show ptsToUninit sretPtr 67 = ptsToUninit sretPtr (59 + 8) from rfl, s7,
              show ptsToUninit sretPtr 59 = ptsToUninit sretPtr (51 + 8) from rfl, s8,
              show ptsToUninit sretPtr 51 = ptsToUninit sretPtr (43 + 8) from rfl, s9,
              show ptsToUninit sretPtr 43 = ptsToUninit sretPtr (42 + 1) from rfl, s10,
              show ptsToUninit sretPtr 42 = ptsToUninit sretPtr (40 + 2) from rfl, s11,
              show ptsToUninit sretPtr 40 = ptsToUninit sretPtr (32 + 8) from rfl, s12,
              show ptsToUninit sretPtr 32 = ptsToUninit sretPtr (24 + 8) from rfl, s13,
              show ptsToUninit sretPtr 24 = ptsToUninit sretPtr (16 + 8) from rfl, s14,
              show ptsToUninit sretPtr 16 = ptsToUninit sretPtr (8 + 8) from rfl, s15]
        simp only [sepConj_assoc]
      ir_sep_rw [hsret_sp]
      -- Re-slice ab 1 + 240..248 from (4, 4) to (3, 4, 1) for overlapping load at ab 1 + 243
      have h240_reslice :
          (ptsTo (ab 1 + 240#64) .full (bs240.take 4) ∗
           ptsTo (ab 1 + 244#64) .full ((bs240.drop 4).take 4)) =
          (ptsTo (ab 1 + 240#64) .full (bs240.take 3) ∗
           ptsTo (ab 1 + 243#64) .full ((bs240.drop 3).take 4) ∗
           ptsTo (ab 1 + 247#64) .full ((bs240.drop 7).take 1)) := by
        have hjoin := ptsTo_split_at (addr := ab 1 + 240#64) (dq := .full)
          (bs := bs240.take 8) (k := 4) (by simp [hbs240]) (by simp [hbs240])
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at hjoin
        have hsp := ptsTo_split_at (addr := ab 1 + 240#64) (dq := .full)
          (bs := bs240.take 8) (k := 3) (by simp [hbs240]) (by simp [hbs240])
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at hsp
        have hsp2 := ptsTo_split_at (addr := ab 1 + 240#64 + 3#64) (dq := .full)
          (bs := (bs240.drop 3).take 5) (k := 4) (by simp [hbs240]) (by simp [hbs240])
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop] at hsp2
        simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceSub, Nat.reduceAdd] at hjoin hsp hsp2
        rw [← hjoin, hsp, hsp2]
      -- Block 18: step past first undef64, re-slice ab 1 + 240..248, step past second undef64
      ir_blk bug15ConsumeMk_ir_18
      ir_undef u0
      ir_steps
      ir_sep_rw [h240_reslice]
      ir_steps
      ir_undef u20
      ir_steps
      -- Block 19: write final 13 bytes of sretPtr tail52
      ir_blk bug15ConsumeMk_ir_19
      -- Reclaim alloca 0 (16 B) and alloca 1 (288 B) in small hierarchical chunks before returning
      ir_alloca_reclaim (ab 0), 16, [8, 8]
      have hlen_w3d5 : ((leBytes64 w3).drop 5).length = 3 := by simp
      have hlen_bs24d19 : (bs24.drop 19).length = 5 := by simp [hbs24_len]
      have hlen_b240_0 : (bs240.take 3).length = 3 := by simp [hbs240]
      have hlen_b240_1 : ((bs240.drop 3).take 4).length = 4 := by simp [hbs240]
      have hlen_b240_2 : ((bs240.drop 7).take 1).length = 1 := by simp [hbs240]
      have hlen_b240_3 : ((bs240.drop 8).take 8).length = 8 := by simp [hbs240]
      have hlen_b240_4 : ((bs240.drop 16).take 1).length = 1 := by simp [hbs240]
      have hlen_b240_5 : ((bs240.drop 17).take 7).length = 7 := by simp [hbs240]
      have hlen_b240_6 : ((bs240.drop 24).take 2).length = 2 := by simp [hbs240]
      have hlen_b240_7 : ((bs240.drop 26).take 1).length = 1 := by simp [hbs240]
      have hlen_b240_8 : (bs240.drop 27).length = 21 := by simp [hbs240]
      ir_alloca_reclaim (ab 1 + 240#64), 48, [3, 4, 1, 8, 1, 7, 2, 1, 21]
      rw [show ab 1 + (227 : BitVec 64) = ab 1 + 136#64 + 91#64 by bv_omega]
      ir_alloca_reclaim (ab 1 + 136#64), 72, [8, 8, 8, 8, 8, 8, 8, 8, 8]
      ir_alloca_reclaim (ab 1 + 136#64 + 72#64), 32, [2, 1, 8, 8, 5, 4, 4]
      ir_alloca_reclaim (ab 1 + 136#64), 104, [72, 32]
      rw [show ab 1 + (32 : BitVec 64) + (8 : BitVec 64) = ab 1 + 40#64 by bv_omega]
      ir_alloca_reclaim (ab 1), 136, [8, 20, 4, 8, 8, 4, 4, 8, 8, 3, 61]
      ir_alloca_reclaim (ab 1), 288, [136, 104, 48]
      -- Block 20: return
      ir_blk bug15ConsumeMk_ir_20
      -- Repack sretPtr into ConsumeMessageKeyResultOwn (rs, ck, allocas already packed/reclaimed)
      dsimp only [VDec.Lift.abiCallPostSret, bug15ConsumeMkHitSpec, ConsumeMessageKeyResultOwn]
      have hptr_rec' : (w3 >>> (40 % 64)) ||| (w11 <<< 24) = clBuf := hptr_rec
      have hlen_rec' : (w11 >>> (40 % 64)) ||| ((sLen64 >>> 24) <<< 24) = sLen64 := hlen_rec
      rw [hptr_rec', hlen_rec']
      have hsret_ent := pack_sret_seed_mkg m.Block sretPtr clBuf mk0
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 1#32)) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 u0) <<< 32)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 mk0.counter)) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 u20) <<< 32)
        (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE ((bs240.drop 24).take 2) 0)))
        (BitVec.truncate 8 (BitVec.zeroExtend 32 (((bs240.drop 26).take 1).headD 0#8)))
        (BitVec.truncate 8 (BitVec.zeroExtend 32 (((bs240.drop 16).take 1).headD 0#8)))
        (BitVec.truncate 8 w3)
        (BitVec.zeroExtend 64 ck.index)
        (word64OfBytesLE bsA0 0)
        (word64OfBytesLE ((bs240.drop 8).take 8) 0)
        sLen64
        (word32OfBytesLE ((bs240.drop 3).take 4) 0)
        (BitVec.truncate 32 theirEkPtr)
        ((leBytes32 (word32OfBytesLE (bs240.take 4) 0)).take 3)
        hsret_al hsret_58 hseed1 hclLen63 hclBuf_nz hclBuf_bnd
        (trunc32_or_shl32 1#32 u0) (trunc32_or_shl32 mk0.counter u20) (by simp)
      refine Entails.trans ?_ (sepConj_mono (sepConj_mono hsret_ent Entails.rfl) Entails.rfl)
      simp only [sepConj_emp]
      sep_perm
    · exact ⟨rfl, rfl, hab1_136_104, rfl, rfl, rfl, hseed1, hseedMax, hpa, hsa⟩
  · exact ⟨rfl, rfl, rfl, by simp at hrcLe; omega, Or.inr (by simp at hrcLe; omega)⟩

private theorem chainKeyAt_bupd_uninit (ckPtr : BitVec 64) (ck : ChainKey) :
    ChainKeyAt ckPtr .full ck ⊢ |==> ptsToUninit ckPtr 36 := by
  unfold ChainKeyAt AtomSep.ptsToU32
  refine pure_sepConj_elim_left fun h36 => ?_
  have h1 : ptsTo ckPtr .full (CryptoGames.HMAC.keyToBytes32 ck.key) ⊢ |==> ptsToUninit ckPtr 32 := by
    have h := ptsTo_uninit_of_full (addr := ckPtr) (bs := CryptoGames.HMAC.keyToBytes32 ck.key)
    simpa [CryptoGames.HMAC.keyToBytes32] using h
  have h2 : ptsTo (ckPtr + 0x20#64) .full (leBytes32 ck.index) ⊢ |==> ptsToUninit (ckPtr + 32#64) 4 := by
    have h := ptsTo_uninit_of_full (addr := ckPtr + 0x20#64) (bs := leBytes32 ck.index)
    simpa [leBytes32] using h
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (addr := ckPtr) (m := 32) (n := 4) (by omega)]
  exact Entails.rfl

/-- `CliExtProtocol`-shaped `ratchetConsumeMessageKeySpec` wrapper for Bug15's mutated
`RatchetState::consume_message_key` under any `consumeMkDom` implying the skipped-key hit path. -/
theorem bug15_consume_mk_ext_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : CryptoGames.LibsignalSession.ShaCompress) (abortPre : SepProp)
    (consumeMk : CryptoGames.LibsignalSession.ShaCompress → PublicKey → ChainKey →
      BitVec 32 → MessageType → RatchetState →
      Except CryptoGames.LibsignalSession.SignalProtocolError MessageKeyGenerator × RatchetState)
    (consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : bug15ConsumeMkStackNeed m.mallocStackNeed ≤ stackNeed)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven_cmk : ∀ off, pl.veneerAt bug15ConsumeMkAtom.id off = none)
    (hno_ven_mkcl : ∀ off, pl.veneerAt bug15MkCloneAtom.id off = none)
    (hcode_cmk : ctx ⊢ CodeAtomLoaded bug15ConsumeMkAtom pl)
    (hcode_mkcl : ctx ⊢ CodeAtomLoaded bug15MkCloneAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfind_idx : ∀ bufPtr rcs,
      AbiCallOk onExit (pl.atomAddr bug15FindRecvChainIdxAtomId) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk))
    (hdom : consumeMkDom theirEk ck counter msgType rs →
      counter < ck.index ∧
      ∃ (idx : Nat) (rc : ReceiverChain) (mk0 : MessageKeyGenerator)
        (mksTail : List MessageKeyGenerator),
        rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some idx ∧
        rs.receiverChains[idx]? = some rc ∧
        rc.messageKeys = mk0 :: mksTail ∧
        mk0.counter = counter ∧
        1 ≤ mk0.seed.length ∧ mk0.seed.length ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost mk0.seed.length ≤ physNeed ∧
        mallocSlotsCost mk0.seed.length ≤ slotsNeed ∧
        consumeMk F theirEk ck counter msgType rs = (.ok mk0, rs)) :
    AbiCallOk onExit (pl.atomAddr bug15ConsumeMkAtom.id) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec
        F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
        rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed stackNeed
        consumeMk consumeMkDom) := by
  by_cases hd : consumeMkDom theirEk ck counter msgType rs ∧ dqCk = .full
  · rcases hd with ⟨hd, rfl⟩
    obtain ⟨hlt, idx, rc, mk0, mksTail, hfi, hget, hmks, hctr, h1, hmax, hpn, hsn, hcmk⟩ := hdom hd
    refine VDec.Lift.abiCallOk_conseq_bupd hstack ?_ ?_
      (bug15_consume_mk_hit_ok m sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr
        rs theirEk ck counter msgType addrStr idx rc mk0 mksTail physAvail slotsAvail
        hrtPl hsym_mc hno_ven_cmk hno_ven_mkcl hcode_cmk hcode_mkcl hcode_mc hrt hm hfind_idx)
    · intro rb
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec,
        bug15ConsumeMkHitSpec]
      rw [hcmk]; simp only [reduceCtorEq, ↓reduceIte, sepConj_emp]
      refine pure_sepConj_elim_left fun ⟨h0, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, _, _, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h0, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hlt, hfi, hget, hmks, hctr, h1, hmax,
          Nat.le_trans hpn hpa, Nat.le_trans hsn hsa⟩ Entails.rfl
    · intro _ _
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec,
        bug15ConsumeMkHitSpec]
      rw [hcmk]; simp only [reduceCtorEq, ↓reduceIte, Except.map]
      let Frm : SepProp :=
        ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed mk0)) ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗
        ptsTo addrStrPtr dqAddr addrStr ∗
        m.Heap (physAvail - mallocPhysCost mk0.seed.length)
          (slotsAvail - mallocSlotsCost mk0.seed.length)
      have hstep : (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed mk0)) ∗
          RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
          ChainKeyAt ckPtr .full ck ∗ ptsTo addrStrPtr dqAddr addrStr ∗
          m.Heap (physAvail - mallocPhysCost mk0.seed.length)
            (slotsAvail - mallocSlotsCost mk0.seed.length)) ⊢
          |==> (Frm ∗ ptsToUninit ckPtr 36) :=
        Entails.trans (by dsimp only [Frm]; sep_perm)
          (Entails.trans (sepConj_mono_right _ (chainKeyAt_bupd_uninit ckPtr ck)) (bupd_frame_l _ _))
      refine Entails.trans hstep (bupd_mono ?_)
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost mk0.seed.length))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost mk0.seed.length))
      refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      have hres : ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed mk0)) =
          LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.ConsumeMessageKeyResultOwn m.Block sretPtr .full
            (.ok (.seed mk0)) := rfl
      dsimp only [Frm]; rw [hres]; sep_perm
  · intro rb cap _ _
    refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.pure_left (φ := False) (P := emp) fun hf => hf.elim)
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
        rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
        rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
        dqCk = .full ∧ CryptoVerification.SessionModel.ChainsOk rs ∧ rs.maxForwardJumps ≤ 25000 ∧
        consumeMkDom theirEk ck counter msgType rs ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗ _) ∗ emp) ?_
    exact sepConj_mono_left _ (pure_sepConj_elim_left fun
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfq, _, _, hdm, _, _⟩ => False.elim (hd ⟨hdm, hfq⟩))

end BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk
