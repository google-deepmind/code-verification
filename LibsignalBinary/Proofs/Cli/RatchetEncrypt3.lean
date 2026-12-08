/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop2
import LibsignalBinary.Proofs.Cli.RatchetDrop3

/-!
# `libsignal_cli_ratchet::encrypt` Shared Epilogues & Error Cleanup (`Cli.RatchetEncrypt3`)

Proves the shared return epilogue (`+0x610`), error return epilogue (`+0x5cc`), post-session
error cleanup (`+0x474`), and ciphertext-drop error cleanup (`+0xd5c`) of
`libsignal_cli_ratchet::encrypt` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

open AtomSep (CalleeSavedPreserved Entails MachineRegs Reaches ReachesAt SepPersistent SepProp StackBelow bupd_intro emp emp_sepConj ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsTo_append pure_sepConj_elim_left regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left sepImp sepImp_intro sepImp_mp)

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (IdentityKey OutgoingTripleRatchet)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn
  PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ChainKeyAt
  ProtoSessionData SessionStructureOwn OutgoingTripleRatchetOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CiphertextMessageVal CiphertextMessageOwn PollReadyCiphertextResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ctx_encrypt_code)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_step pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff pack_rustVecU8Src
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_hrm_ctx reaches_bind_framed
  reaches_forget_vecHdr24 reaches_forget_vec_data reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetDrop2 (drop_glue_ciphertext_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  Words192At Words208At ptsTo_eq_words208 split_ptsTo_240
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)

/-! ## 1. `encrypt` Stack Frame Partitions, SIMD Pair Simps, & Uninit Collapsers -/

@[local simp]
theorem readSlice_zero_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold AtomSep.Pure.readSlice leBytes128; rfl

@[local simp]
theorem word128OfBytesLE_leBytes128_pair_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0) = leBytes128 a := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp]
theorem word128OfBytesLE_leBytes128_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16) = leBytes128 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
      List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes128 b)).take 16 = leBytes128 b
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

theorem ptsToU128_pair_eq (addr : BitVec 64) (a b : BitVec 128) :
    (ptsToU128 addr .full a ∗ ptsToU128 (addr + 16#64) .full b) =
      ptsTo addr .full (leBytes128 a ++ leBytes128 b) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes128 a) (bs2 := leBytes128 b) (by simp)).symm

theorem reaches_apply_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hab : A ⊢ B) (hframe : P ⊢ A ∗ R) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  AtomSep.Reaches.mono_pre (AtomSep.Entails.trans hframe (sepConj_mono_left R hab)) hk

@[expose] def OptOtrSlotOwn (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    Option (OutgoingTripleRatchet (List (BitVec 8))) → SepProp
  | some otr => OutgoingTripleRatchetOwn block p .full otr
  | none => ptsToUninit p 200

@[expose] def EncryptLocals (pl : LinkPlacement)
    (spF ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x58#64) .full 0#64 ∗ ptsToU32 (spF + 0x60#64) .full 0#32 ∗
  ptsToUninit (spF + 0x64#64) 4 ∗ ptsToU64 (spF + 0x68#64) .full ptPtr ∗
  ptsToU64 (spF + 0x70#64) .full ptLen ∗ ptsToU64 (spF + 0x78#64) .full remotePtr ∗
  ptsToU64 (spF + 0x80#64) .full localPtr ∗ ptsToU64 (spF + 0x88#64) .full sessPtr ∗
  ptsToU64 (spF + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (spF + 0x98#64) .full idPtr ∗
  ptsToU64 (spF + 0xa0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (spF + 0xa8#64) .full (spF + 0xb6f#64) ∗
  ptsToU64 (spF + 0xb0#64) .full ptPtr ∗ ptsToU64 (spF + 0xb8#64) .full ptLen ∗
  ptsToU64 (spF + 0xc0#64) .full remotePtr ∗ ptsToU64 (spF + 0xc8#64) .full localPtr ∗
  ptsToU64 (spF + 0xd0#64) .full sessPtr ∗
  ptsToU64 (spF + 0xd8#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (spF + 0xe0#64) .full idPtr ∗
  ptsToU64 (spF + 0xe8#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (spF + 0xf0#64) .full 0#64 ∗ ptsToU32 (spF + 0xf8#64) .full 0#32 ∗
  ptsToUninit (spF + 0xfc#64) 4 ∗ ptsToU64 (spF + 0x100#64) .full (spF + 0xb6f#64) ∗
  ptsToU64 (spF + 0x108#64) .full remotePtr

@[expose] def EncryptPollSlots (spF : BitVec 64) (otrFlag : BitVec 8)
    (futPtr futVt wakerVt : BitVec 64) : SepProp :=
  ptsToU8 (spF + 0x468#64) .full 0#8 ∗ ptsToU8 (spF + 0x469#64) .full otrFlag ∗
  ptsToUninit (spF + 0x46a#64) 6 ∗ ptsToU64 (spF + 0x470#64) .full futPtr ∗
  ptsToU64 (spF + 0x478#64) .full futVt ∗ ptsToU64 (spF + 0x480#64) .full wakerVt ∗
  ptsToU64 (spF + 0x488#64) .full wakerVt ∗ ptsToU64 (spF + 0x490#64) .full 0#64 ∗
  ptsToUninit (spF + 0x498#64) 8

theorem ss_cap_ne_neg1 {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq
  have h1 : (BitVec.ofNat 64 cap).toNat = (0#64 - 1#64 : BitVec 64).toNat := by
    rw [show BitVec.ofNat 64 cap = 0#64 - 1#64 by bv_omega]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  change cap = 18446744073709551615 at h1; omega

theorem word64OfBytesLE_append_prefix {xs ys : List (BitVec 8)} (h : 8 ≤ xs.length) :
    word64OfBytesLE (xs ++ ys) 0 = word64OfBytesLE xs 0 := by
  have h1 : leBytes64 (word64OfBytesLE (xs ++ ys) 0) = (xs ++ ys).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero]
  have h2 : leBytes64 (word64OfBytesLE xs 0) = xs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE h, List.drop_zero]
  have h3 : (xs ++ ys).take 8 = xs.take 8 := List.take_append_of_le_length h
  have heq : leBytes64 (word64OfBytesLE (xs ++ ys) 0) = leBytes64 (word64OfBytesLE xs 0) := by
    rw [h1, h3, ← h2]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun b => word64OfBytesLE b 0) heq

theorem reaches_forget_encryptPollSlots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) (otrFlag : BitVec 8) (futPtr futVt wakerVt : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ EncryptPollSlots spF otrFlag futPtr futVt wakerVt ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x468#64) 0x38 ∗ R) post) :
    Reaches onExit pc P post := by
  refine AtomSep.Reaches.mono_pre hperm ?_; dsimp only [EncryptPollSlots]
  refine reaches_forget_u8 (spF + 0x468#64) 0#8 (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u8 (spF + 0x469#64) otrFlag (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x470#64) futPtr (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0x478#64) futVt (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x480#64) wakerVt (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0x488#64) wakerVt (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x490#64) 0#64 (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x468#64) 1 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x468#64) 2 6 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x468#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x468#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x468#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x468#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x468#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x468#64) 48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  exact hk

set_option maxHeartbeats 400000 in
theorem reaches_forget_encryptLocals {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P R : SepProp}
    (spF ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x58#64) 0xb8 ∗ R) post) :
    Reaches onExit pc P post := by
  refine AtomSep.Reaches.mono_pre hperm ?_; dsimp only [EncryptLocals, ptsToU32]
  refine reaches_forget_u64 (spF + 0x58#64) 0#64 (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_ptsTo_len (spF + 0x60#64) 4 (show (leBytes32 0#32).length = 4 from rfl) (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x68#64) ptPtr (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0x70#64) ptLen (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x78#64) remotePtr (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0x80#64) localPtr (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x88#64) sessPtr (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x98#64) idPtr (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0xb0#64) ptPtr (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0xb8#64) ptLen (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0xc0#64) remotePtr (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0xc8#64) localPtr (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0xd0#64) sessPtr (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0xe0#64) idPtr (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0xe8#64) _ (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0xf0#64) 0#64 (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0xf8#64) 4 (show (leBytes32 0#32).length = 4 from rfl) (by sep_frame; exact AtomSep.Entails.rfl) (reaches_forget_u64 (spF + 0x100#64) _ (by sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x108#64) remotePtr (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 12 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 56 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 64 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 72 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 80 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 88 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 96 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 104 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 112 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 120 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 128 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 136 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 144 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 152 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 160 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 164 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x58#64) 168 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) (reaches_merge_uninit (spF + 0x58#64) 176 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact AtomSep.Entails.rfl) ?_)
  exact hk

/-- Expose the first word (`localIdentityPublic` capacity) of `SessionStructureOwn` without opening
all five `RustVecU8Own` fields. -/
theorem sessionStructure_peek_cap {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block p .full sd ⊢
      ∃ₛ cap : Nat, ∃ₛ Rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        Rest ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ Rest) -∗ SessionStructureOwn block p .full sd) := by
  dsimp only [SessionStructureOwn]
  refine pure_sepConj_elim_left fun hp344 => ?_
  let Tail12 : SepProp :=
    RustVecU8Own block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
    RustVecU8Own block (p + 0x30#64) .full sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (p + 0x48#64) .full sd.receiverChains ∗
    RustVecU8Own block (p + 0x60#64) .full sd.aliceBaseKey ∗
    RustVecU8Own block (p + 0x78#64) .full sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (p + 0x90#64) .full sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (p + 0xf8#64) .full sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (p + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
    ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (p + 0x154#64) .full sd.localRegistrationId
  change RustVecU8Own block p .full sd.localIdentityPublic ∗ Tail12 ⊢ _
  dsimp only [RustVecU8Own]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  let Rest : SepProp :=
    ptsToU64 (p + 8#64) .full bufPtr ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full sd.localIdentityPublic ∗
       (if AtomSep.Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 sd.localIdentityPublic.length)
            (cap - sd.localIdentityPublic.length) ∗ block bufPtr cap
        else emp)) ∗
    Tail12
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ cap)
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ Rest)
  rw [pure_eq_emp hc63, emp_sepConj]
  have hwand : emp ⊢
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ Rest) -∗ SessionStructureOwn block p .full sd) := by
    refine sepImp_intro ?_; rw [emp_sepConj]
    dsimp only [Rest]
    have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := bufPtr)
      (dq := .full) (cap := cap) (bs := sd.localIdentityPublic) ⟨hp24, hle, hc63, hne, hbnd⟩
    have h1 : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full sd.localIdentityPublic ∗
           (if AtomSep.Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 sd.localIdentityPublic.length)
                (cap - sd.localIdentityPublic.length) ∗ block bufPtr cap
            else emp)) ∗
        Tail12) ⊢ RustVecU8Own block p .full sd.localIdentityPublic ∗ Tail12 := by
      sep_rw [hpack]; exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans h1 ?_
    dsimp only [SessionStructureOwn, Tail12]
    rw [pure_eq_emp hp344, emp_sepConj]; exact AtomSep.Entails.rfl
  refine AtomSep.Entails.trans ?_ (AtomSep.Entails.of_eq (sepConj_assoc _ Rest _))
  exact AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_emp _).symm)
    (sepConj_mono (by dsimp only [Rest]; sep_perm) hwand)

/-! ## 2. Shared `+0x610` & `+0x5cc` Return Epilogues -/

set_option maxHeartbeats 400000 in
theorem encrypt_epilogue_248 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {rem : Nat} {sretPtr : BitVec 64}
    {ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64}
    {otrFlag : BitVec 8} {futPtr futVt wakerVt : BitVec 64}
    {bs240 : List (BitVec 8)} {Frame Out : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hl240 : bs240.length = 240)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx27 : rb.x27 = word64OfBytesLE bs240 0)
    (hx21 : rb.x21 = word64OfBytesLE (bs240.drop 8) 0)
    (hx23 : rb.x23 = word64OfBytesLE (bs240.drop 16) 0)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x22 ∗ ptsTo (sretPtr + 8#64) .full bs240) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x610#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗
        ptsToUninit spF 0x58 ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF otrFlag futPtr futVt wakerVt ∗
        Words208At (spF + 0x4a0#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 (spF + 0x570#64) .full (word64OfBytesLE (bs240.drop 232) 0) ∗
        ptsToUninit (spF + 0x578#64) 0x608 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx
  have _ := hcode; have _ := hsret_al; have _ := hsret_248; have _ := hsp0; have _ := hf_le
  intro spF
  refine reaches_forget_encryptLocals spF ptPtr ptLen remotePtr localPtr sessPtr idPtr
    (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_encryptPollSlots spF otrFlag futPtr futVt wakerVt
    (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x58 0xb8 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x110 0x358 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x468 0x38 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x28 := spF + 0x4a0#64, x27 := word64OfBytesLE bs240 0, x21 := word64OfBytesLE (bs240.drop 8) 0, x23 := word64OfBytesLE (bs240.drop 16) 0 }) := by
    cases rb; dsimp only at hsp hx19 hx28 hx27 hx21 hx23 ⊢
    rw [hsp, hx19, hx28, hx27, hx21, hx23]
  rw [hr]
  dsimp only [Words208At, Words192At, SavedRegs96, spF]
  sym_steps
  repeat rw [← ptsToU128_pair_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hx28_eq :
      ptsTo ((rb0.sp - 3040#64) + 0x4a0#64) .full (bs240.drop 24) =
      (Words208At ((rb0.sp - 3040#64) + 0x4a0#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x570#64) .full (word64OfBytesLE (bs240.drop 232) 0)) := by
    have h216 : bs240.drop 24 = (bs240.drop 24).take 208 ++ (bs240.drop 24).drop 208 :=
      (List.take_append_drop 208 (bs240.drop 24)).symm
    have happ2 := ptsTo_append (addr := (rb0.sp - 3040#64) + 0x4a0#64) (dq := .full)
      (bs1 := (bs240.drop 24).take 208) (bs2 := (bs240.drop 24).drop 208) (by simp [hl240])
    rw [← h216, show ((rb0.sp - 3040#64) + 0x4a0#64) + BitVec.ofNat 64 ((bs240.drop 24).take 208).length =
      (rb0.sp - 3040#64) + 0x570#64 by simp [hl240]] at happ2
    rw [happ2, ptsTo_eq_words208 ((rb0.sp - 3040#64) + 0x4a0#64) (by simp [hl240]), List.drop_drop]
    rw [split_ptsTo_word64 ((rb0.sp - 3040#64) + 0x570#64) (n := 0) (by simp [hl240])]
    have hnil : (bs240.drop 232).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl240]
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  have hx28_pack :
      Words208At ((rb0.sp - 3040#64) + 0x4a0#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x570#64) .full (word64OfBytesLE (bs240.drop 232) 0) ⊢
      ptsTo ((rb0.sp - 3040#64) + 0x4a0#64) .full (bs240.drop 24) := AtomSep.Entails.of_eq hx28_eq.symm
  dsimp only [Words208At, Words192At] at hx28_pack
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at hx28_pack
  refine reaches_apply_sub hx28_pack (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x4a0#64) (bs := bs240.drop 24) 216 (by simp [hl240])
    (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 3040#64) 0x4a0 216 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 3040#64) 0x578 0x608 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret
  simp only [readSlice_zero_leBytes128_pair, word128OfBytesLE_leBytes128_pair_0,
    word128OfBytesLE_leBytes128_pair_16]
  have hreasm :
      (ptsTo (sretPtr + 0x00#64) .full (leBytes64 rb.x22 ++ leBytes64 (word64OfBytesLE bs240 0)) ∗
        ptsTo (sretPtr + 0x10#64) .full (leBytes64 (word64OfBytesLE (bs240.drop 8) 0) ++
          leBytes64 (word64OfBytesLE (bs240.drop 16) 0)) ∗
        Words208At ((sretPtr + 8#64) + 24#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 ((sretPtr + 8#64) + 232#64) .full (word64OfBytesLE (bs240.drop 232) 0)) ⊢
      ptsToU64 sretPtr .full rb.x22 ∗ ptsTo (sretPtr + 8#64) .full bs240 := by
    rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    rw [split_ptsTo_240 (sretPtr + 8#64) hl240]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  dsimp only [Words208At, Words192At] at hreasm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at hreasm
  refine AtomSep.Entails.trans ?_ (bupd_intro Out)
  have hdrop_ctx : ∀ P : SepProp, ctx ∗ P ⊢ P := fun P => by sep_frame
  have hsub : ∀ {P A B : SepProp}, (A ⊢ B) → (P ⊢ A ∗ Frame) → (P ⊢ B ∗ Frame) :=
    fun hab hf => AtomSep.Entails.trans hf (sepConj_mono_left Frame hab)
  exact AtomSep.Entails.trans (hdrop_ctx _) (AtomSep.Entails.trans (hsub hreasm (by sep_frame)) hwand)

set_option maxHeartbeats 400000 in
theorem encrypt_epilogue_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem : Nat} {sretPtr : BitVec 64}
    {ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64}
    {otrFlag : BitVec 8} {futPtr futVt wakerVt : BitVec 64}
    {bs40 : List (BitVec 8)} {SpeHeap Frame Out : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx21 : rb.x21 = word64OfBytesLE bs40 0)
    (hx23 : rb.x23 = word64OfBytesLE (bs40.drop 8) 0)
    (hsimd : SimdCsEq rb0 rb)
    (hspe : (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ SpeHeap ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x5cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗
        ptsToUninit spF 0x58 ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF otrFlag futPtr futVt wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 0x458 ∗
        ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ SpeHeap ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode
  intro spF
  refine reaches_materialize_uninit (spF + 0x9e8#64) 192 (by sep_frame; exact AtomSep.Entails.rfl)
    fun tail192 hl192 => ?_
  let bs240Raw : List (BitVec 8) := leBytes64 rb.x27 ++ bs40 ++ tail192
  have hl240 : bs240Raw.length = 240 := by simp [bs240Raw, leBytes64, hl40, hl192]
  have hb24 : bs240Raw.drop 24 = bs40.drop 16 ++ tail192 := by
    simp [bs240Raw, List.append_assoc, List.drop_append, leBytes64, hl40]
  have hw0 : word64OfBytesLE bs240Raw 0 = rb.x27 := by
    dsimp only [bs240Raw]; rw [List.append_assoc]
    rw [word64OfBytesLE_append_prefix (by simp [leBytes64]), AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hw1 : word64OfBytesLE (bs240Raw.drop 8) 0 = word64OfBytesLE bs40 0 := by
    have hd8 : bs240Raw.drop 8 = bs40 ++ tail192 := by
      simp [bs240Raw, List.append_assoc, List.drop_append, leBytes64]
    rw [hd8, word64OfBytesLE_append_prefix (by omega)]
  have hw2 : word64OfBytesLE (bs240Raw.drop 16) 0 = word64OfBytesLE (bs40.drop 8) 0 := by
    have hd16 : bs240Raw.drop 16 = bs40.drop 8 ++ tail192 := by
      simp [bs240Raw, List.append_assoc, List.drop_append, leBytes64, hl40]
    rw [hd16, word64OfBytesLE_append_prefix (by simp [hl40])]
  have h240_split :
      ptsTo (sretPtr + 8#64) .full bs240Raw =
        (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗
          ptsTo (sretPtr + 16#64) .full bs40 ∗
          ptsTo (sretPtr + 0x38#64) .full tail192) := by
    dsimp only [bs240Raw]; rw [List.append_assoc]
    rw [ptsTo_append (by simp [leBytes64, hl40, hl192])]
    rw [ptsTo_append (by simp [hl40, hl192])]
    change ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗ _ = _
    simp only [show BitVec.ofNat 64 (leBytes64 rb.x27).length = 8#64 from rfl,
      show BitVec.ofNat 64 bs40.length = 0x28#64 by simp [hl40],
      BitVec.add_assoc, BitVec.reduceAdd]
  generalize hbs240 : bs240Raw = bs240 at hl240 hb24 hw0 hw1 hw2 h240_split
  clear bs240Raw hbs240
  have hx26_eq :
      ptsTo (spF + 0x9d0#64) .full (bs240.drop 24) =
      (Words208At (spF + 0x9d0#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 (spF + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0)) := by
    have h216 : bs240.drop 24 = (bs240.drop 24).take 208 ++ (bs240.drop 24).drop 208 :=
      (List.take_append_drop 208 (bs240.drop 24)).symm
    have happ2 := ptsTo_append (addr := spF + 0x9d0#64) (dq := .full)
      (bs1 := (bs240.drop 24).take 208) (bs2 := (bs240.drop 24).drop 208) (by simp [hl240])
    rw [← h216, show (spF + 0x9d0#64) + BitVec.ofNat 64 ((bs240.drop 24).take 208).length =
      spF + 0xaa0#64 by simp [hl240]] at happ2
    rw [happ2, ptsTo_eq_words208 (spF + 0x9d0#64) (by simp [hl240]), List.drop_drop]
    rw [split_ptsTo_word64 (spF + 0xaa0#64) (n := 0) (by simp [hl240])]
    have hnil : (bs240.drop 232).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl240]
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  have hx26_pack :
      (ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        ptsTo (spF + 0x9e8#64) .full tail192) ⊢
      Words208At (spF + 0x9d0#64) ((bs240.drop 24).take 208) ∗
      ptsToU64 (spF + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0) := by
    have h24 : (ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0)) =
        ptsTo (spF + 0x9d0#64) .full (bs40.drop 16) := by
      rw [split_ptsTo_word128 (spF + 0x9d0#64) (n := 8) (by simp [hl40])]
      rw [show (spF + 0x9d0#64) + 16#64 = spF + 0x9e0#64 by bv_omega, List.drop_drop]
      rw [split_ptsTo_word64 (spF + 0x9e0#64) (n := 0) (by simp [hl40])]
      have hnil : (bs40.drop 32).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl40]
      rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
    rw [← sepConj_assoc, h24]
    have happ := ptsTo_append (addr := spF + 0x9d0#64) (dq := .full)
      (bs1 := bs40.drop 16) (bs2 := tail192) (by simp [hl40, hl192])
    rw [show (spF + 0x9d0#64) + BitVec.ofNat 64 (bs40.drop 16).length = spF + 0x9e8#64 by
      simp [hl40]] at happ
    rw [← happ, ← hb24, hx26_eq]; exact AtomSep.Entails.rfl
  refine reaches_apply_sub hx26_pack (by sep_frame; exact AtomSep.Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx26 hx28 ⊢; rw [hsp, hx19, hx26, hx28]
  rw [hr]
  dsimp only [Words208At, Words192At, spF]
  sym_steps to 0x610
  sym_bind_regs rb1
  repeat rw [← ptsToU128_pair_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hx26_pack2 :
      Words208At ((rb0.sp - 3040#64) + 0x9d0#64) ((bs240.drop 24).take 208) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0xaa0#64) .full (word64OfBytesLE (bs240.drop 232) 0) ⊢
      ptsTo ((rb0.sp - 3040#64) + 0x9d0#64) .full (bs240.drop 24) := AtomSep.Entails.of_eq hx26_eq.symm
  dsimp only [Words208At, Words192At] at hx26_pack2
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at hx26_pack2
  refine reaches_apply_sub hx26_pack2 (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x9d0#64) (bs := bs240.drop 24) 216 (by simp [hl240])
    (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x458 216 (by decide)
    (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x458#64 = (rb0.sp - 3040#64) + 0x9d0#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x530 0xd8 (by decide)
    (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x530#64 = (rb0.sp - 3040#64) + 0xaa8#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine AtomSep.Reaches.mono_pre ?_ (encrypt_epilogue_248 (rb := rb1)
    (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
    (sessPtr := sessPtr) (idPtr := idPtr) (otrFlag := otrFlag)
    (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt) (Frame := SpeHeap ∗ Frame)
    hctx hsp0 hf_le hsret_al hsret_248 hl240 rfl rfl rfl
    (by dsimp only [rb1]; exact hw0.symm) (by dsimp only [rb1]; rw [hw1]; exact hx21)
    (by dsimp only [rb1]; rw [hw2]; exact hx23) (by dsimp only [SimdCsEq, rb1]; exact hsimd) ?_)
  · dsimp only [Words208At, Words192At, spF]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  · rw [h240_split]
    have hnone : ((ptsToU64 sretPtr .full rb1.x22 ∗ (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗
        ptsTo (sretPtr + 16#64) .full bs40 ∗ ptsTo (sretPtr + 0x38#64) .full tail192)) ∗ SpeHeap) ⊢
        PollReadyCiphertextResultOwn m.Block sretPtr none := by
      dsimp only [PollReadyCiphertextResultOwn]; refine AtomSep.Entails.trans ?_ (sepExists_intro _ tail192)
      rw [pure_eq_emp ⟨hsret_248, hl192⟩, emp_sepConj, show rb1.x22 = vecNoneNicheWord from rfl]
      exact AtomSep.Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hspe))
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans (sepConj_mono_left Frame hnone) hwand)

/-! ## 3. Post-Session Cleanup (`+0x474`, `+0xd5c`) -/

private theorem reaches_forget_otr176 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    {pad : List (BitVec 8)} (hpad : pad.length = 7) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (KeyPairAt (p + 0x18#64) .full otr.senderRatchetKey ∗
      IdentityKeyAt (p + 0x58#64) .full otr.localIdentityKey ∗
      IdentityKeyAt (p + 0x78#64) .full otr.remoteIdentityKey ∗
      ChainKeyAt (p + 0x98#64) .full otr.senderChainKey ∗
      ptsToU32 (p + 0xbc#64) .full otr.previousCounter ∗
      ptsToU8 (p + 0xc0#64) .full otr.sessionVersion ∗
      ptsTo (p + 0xc1#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (p + 0x18#64) 176 ∗ R) post) :
    Reaches onExit pc P post := by
  refine AtomSep.Reaches.mono_pre hperm ?_
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, IdentityKeyAt, ChainKeyAt, ptsToU32, List.Vector.toList]
  sym_open_inv
  refine reaches_forget_ptsTo_len (p + 0x18#64) 32 otr.senderRatchetKey.publicKey.bytes.property (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((p + 0x18#64) + 32#64) 32 otr.senderRatchetKey.privateKey.bytes.property (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (p + 0x58#64) 32 otr.localIdentityKey.publicKey.bytes.property (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (p + 0x78#64) 32 otr.remoteIdentityKey.publicKey.bytes.property (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (p + 0x98#64) 32 rfl (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((p + 0x98#64) + 32#64) 4 rfl (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (p + 0xbc#64) 4 rfl (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_u8 (p + 0xc0#64) otr.sessionVersion (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (p + 0xc1#64) 7 hpad (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 32 32 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 64 32 (by decide) (by rw [show (p + 0x18#64) + 64#64 = p + 0x58#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 96 32 (by decide) (by rw [show (p + 0x18#64) + 96#64 = p + 0x78#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 128 32 (by decide) (by rw [show (p + 0x18#64) + 128#64 = p + 0x98#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 160 4 (by decide) (by rw [show (p + 0x18#64) + 160#64 = (p + 0x98#64) + 32#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 164 4 (by decide) (by rw [show (p + 0x18#64) + 164#64 = p + 0xbc#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 168 1 (by decide) (by rw [show (p + 0x18#64) + 168#64 = p + 0xc0#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (p + 0x18#64) 169 7 (by decide) (by rw [show (p + 0x18#64) + 169#64 = p + 0xc1#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  exact hk

set_option maxHeartbeats 400000 in
theorem encrypt_cleanup_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {sretPtr : BitVec 64}
    {ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64}
    {futPtr futVt wakerVt w280 : BitVec 64}
    {sdCur : ProtoSessionData} {otrOpt : Option (OutgoingTripleRatchet (List (BitVec 8)))}
    {bs40 : List (BitVec 8)} {SpeHeap Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx21 : rb.x21 = word64OfBytesLE bs40 0) (hx23 : rb.x23 = word64OfBytesLE (bs40.drop 8) 0)
    (hsimd : SimdCsEq rb0 rb)
    (hspe : (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ SpeHeap ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x474#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗
        ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
        ptsToU64 (spF + 0x280#64) .full w280 ∗
        OptOtrSlotOwn m.Block (spF + 0x288#64) otrOpt ∗
        ptsToUninit (spF + 0x350#64) 280 ∗
        EncryptPollSlots spF (if otrOpt.isSome then 1#8 else 0#8) futPtr futVt wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 0x458 ∗
        ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ SpeHeap ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx
  have hven_otr := hpl.no_veneers encryptAtom.id 0x48c
  have hven_ss := hpl.no_veneers encryptAtom.id 0x578
  have hven_pv := hpl.no_veneers encryptAtom.id 0x5c8
  have _ := hrem; have _ := hven_otr; have _ := hven_ss; have _ := hven_pv
  intro spF
  have hotr_step :
      ReachesAt onExit (pl.atomAddr encryptAtom.id + 0x474#64)
        (pl.atomAddr encryptAtom.id + 0x574#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
          SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
          OptOtrSlotOwn m.Block (spF + 0x288#64) otrOpt ∗
          EncryptPollSlots spF (if otrOpt.isSome then 1#8 else 0#8) futPtr futVt wakerVt ∗
          m.Heap pa sa)
        (∃ₛ r : MachineRegs,
          ⌜r.sp = spF ∧ r.x19 = sretPtr ∧ r.x26 = spF + 0x9d0#64 ∧ r.x28 = spF + 0x4a0#64 ∧
            r.x27 = rb.x27 ∧ r.x21 = word64OfBytesLE bs40 0 ∧ r.x23 = word64OfBytesLE (bs40.drop 8) 0 ∧
            SimdCsEq rb0 r⌝ ∗
          regsOwn r ∗ StackBelow spF rem ∗
          SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
          ptsToUninit (spF + 0x288#64) 200 ∗
          EncryptPollSlots spF 0#8 futPtr futVt wakerVt ∗
          m.Heap pa sa) := by
    unfold ReachesAt
    have hr0 : rb = ({ rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x21 := word64OfBytesLE bs40 0, x23 := word64OfBytesLE (bs40.drop 8) 0 }) := by
      cases rb; dsimp only at hsp hx19 hx26 hx28 hx21 hx23 ⊢; rw [hsp, hx19, hx26, hx28, hx21, hx23]
    rw [hr0]
    have hpeek := sessionStructure_peek_cap (block := m.Block) (spF + 0x128#64) sdCur
    refine AtomSep.Reaches.mono_pre (by sep_rw [hpeek]; exact AtomSep.Entails.rfl) ?_
    sym_open_inv as ⟨ssCap, ssRest, hss63⟩
    dsimp only [EncryptPollSlots, spF]
    have hrestore_ss :
        (ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
          ((ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
            SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sdCur)) ⊢
        SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sdCur := by
      exact AtomSep.Entails.trans (by rw [← sepConj_assoc]; sep_perm)
        (sepImp_mp (ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
          (SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sdCur))
    cases otrOpt with
    | none =>
      dsimp only [OptOtrSlotOwn]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      sym_steps to 0x570; sym_branch hcmn
      · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hcmn))
      · sym_bind_regs rOut; sep_rw [hrestore_ss]; sym_pack_post [rOut]
    | some otr =>
      dsimp only [OptOtrSlotOwn, OutgoingTripleRatchetOwn]
      simp only [Option.isSome_some, ↓reduceIte]
      sym_open_inv [RustVecU8Own] as ⟨otrPad, otrCap, otrBuf, _, hotrPad, _, hotrLe, hotr63, hotrNe, hotrBnd⟩
      have _ := hotrBnd
      refine reaches_forget_otr176 ((rb0.sp - 3040#64) + 0x288#64) otr hotrPad
        (by sep_frame; exact AtomSep.Entails.rfl) ?_
      sym_steps to 0x480; sym_branch hotr0
      · have hc0 : otrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hotr0
        subst hc0; simp only [↓reduceIte]
        sym_steps to 0x570; sym_branch hcmn
        · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hcmn))
        · refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x288#64) _ _ _ (by sep_frame; exact AtomSep.Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x288#64) 24 176 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
          sym_bind_regs rOut; sep_rw [hrestore_ss]; sym_pack_post [rOut]
      · have hc_ne : otrCap ≠ 0 := fun h0 => by subst h0; simp at hotr0
        simp only [hc_ne, ↓reduceIte]; have _ := hotrNe
        refine reaches_forget_vec_data otrBuf otrCap otr.pqrState hotrLe (by omega) (by sep_frame; exact AtomSep.Entails.rfl) ?_
        sym_steps to 0x48c
        sym_call (dealloc_no_refund_in_hrm_ctx m otrBuf otrCap pa sa hpl hrt hm)
        have hcsOtr := ‹CalleeSavedPreserved _ _›
        sym_steps to 0x49c; sym_branch hcmn
        · refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x288#64) _ _ _ (by sep_frame; exact AtomSep.Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x288#64) 24 176 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
          sym_bind_regs rOut; sep_rw [hrestore_ss]; sym_pack_post [rOut]
          exact simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd rfl) hcsOtr) rfl
        · exact False.elim (ss_cap_ne_neg1 hss63 (bne_eq_false_iff_eq.mp hcmn))
  refine reaches_bind_framed (by sep_frame; exact AtomSep.Entails.rfl) hotr_step ?_
  sym_open_inv as ⟨r1, hsp1, hx19_1, hx26_1, hx28_1, hx27_1, hx21_1, hx23_1, hsimd1⟩
  have hr1 : r1 = ({ r1 with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x27 := rb.x27, x21 := word64OfBytesLE bs40 0, x23 := word64OfBytesLE (bs40.drop 8) 0 }) := by
    cases r1; dsimp only at hsp1 hx19_1 hx26_1 hx28_1 hx27_1 hx21_1 hx23_1 ⊢
    rw [hsp1, hx19_1, hx26_1, hx28_1, hx27_1, hx21_1, hx23_1]
  rw [hr1]; dsimp only [spF]
  sym_steps to 0x578
  sym_call (drop_glue_session_structure_atom_ok m ((rb0.sp - 3040#64) + 0x128#64) sdCur pa sa hpl hctx hrt hm)
  have hcsSs := ‹CalleeSavedPreserved _ _›
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, _, hpvNe, _, _⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x50#64) _ (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x280#64) _ (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 3040#64) 0x50 8 (by decide) (by sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 344 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x128#64) + 344#64 = (rb0.sp - 3040#64) + 0x280#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 352 200 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x128#64) + 352#64 = (rb0.sp - 3040#64) + 0x288#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 552 280 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x128#64) + 552#64 = (rb0.sp - 3040#64) + 0x350#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  sym_steps to 0x5b4; sym_branch hpv0
  · have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpv0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x110#64) _ _ _ (by sep_frame; exact AtomSep.Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x110#64) 24 832 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x110#64) + 24#64 = (rb0.sp - 3040#64) + 0x128#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
    sym_bind_regs r2; simp only [Nat.reduceAdd]
    refine AtomSep.Reaches.mono_pre (by sep_perm)
      (encrypt_epilogue_err (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (otrFlag := 0#8) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt)
        (SpeHeap := SpeHeap) (Frame := m.Heap pa sa ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl
        (simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd1 rfl) hcsSs) rfl)
        hspe (by simpa only [sepConj_assoc] using hwand))
  · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
    simp only [hc_ne, ↓reduceIte]; have _ := hpvNe
    sym_steps to 0x5c8
    sym_call (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm)
    have hcsPv := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x110#64) _ _ _ (by sep_frame; exact AtomSep.Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x110#64) 24 832 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x110#64) + 24#64 = (rb0.sp - 3040#64) + 0x128#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
    sym_bind_regs r2; simp only [Nat.reduceAdd]
    have hsimd2 := simdCsEq_upd (simdCsEq_step (simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd1 rfl) hcsSs) rfl) hcsPv) rfl
    refine AtomSep.Reaches.mono_pre (by sep_perm)
      (encrypt_epilogue_err (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (otrFlag := 0#8) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt)
        (SpeHeap := SpeHeap) (Frame := m.Heap pa sa ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl
        hsimd2 hspe (by simpa only [sepConj_assoc] using hwand))

theorem encrypt_drop_cm_cleanup_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {sretPtr : BitVec 64}
    {ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64}
    {futPtr futVt wakerVt w280 : BitVec 64}
    {sdCur : ProtoSessionData} {otrOpt : Option (OutgoingTripleRatchet (List (BitVec 8)))}
    {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    {bs40 : List (BitVec 8)} {SpeHeap Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx21 : rb.x21 = word64OfBytesLE bs40 0) (hx23 : rb.x23 = word64OfBytesLE (bs40.drop 8) 0)
    (hsimd : SimdCsEq rb0 rb)
    (hspe : (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ SpeHeap ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xd5c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗
        ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
        ptsToU64 (spF + 0x280#64) .full w280 ∗
        OptOtrSlotOwn m.Block (spF + 0x288#64) otrOpt ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗
        EncryptPollSlots spF (if otrOpt.isSome then 1#8 else 0#8) futPtr futVt wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 0x458 ∗
        ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ SpeHeap ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out) := by
  have hcode := ctx_encrypt_code hctx
  have hven_cm := hpl.no_veneers encryptAtom.id 0xd64
  have _ := hcode; have _ := hven_cm
  intro spF
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x21 := word64OfBytesLE bs40 0, x23 := word64OfBytesLE (bs40.drop 8) 0 }) := by
    cases rb; dsimp only at hsp hx19 hx26 hx28 hx21 hx23 ⊢; rw [hsp, hx19, hx26, hx28, hx21, hx23]
  rw [hr]; dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList, spF]
  sym_open_inv
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x350#64) 32 remoteIk.publicKey.bytes.property
    (by sep_frame; exact AtomSep.Entails.rfl) ?_
  sym_steps to 0xd64
  sym_call (drop_glue_ciphertext_atom_ok m ((rb0.sp - 3040#64) + 0x370#64) cm pa sa hpl hctx hrt hm)
  have hcsCm := ‹CalleeSavedPreserved _ _›
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x350#64) 32 248 (by decide)
    (by rw [show ((rb0.sp - 3040#64) + 0x350#64) + 32#64 = (rb0.sp - 3040#64) + 0x370#64 by bv_omega]; sep_frame; exact AtomSep.Entails.rfl) ?_
  sym_steps to 0x474; sym_bind_regs r1; simp only [Nat.reduceAdd]
  refine AtomSep.Reaches.mono_pre (by sep_perm)
    (encrypt_cleanup_err (m := m) (rb := r1) (ptPtr := ptPtr) (ptLen := ptLen)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt) (w280 := w280)
      (sdCur := sdCur) (otrOpt := otrOpt) (SpeHeap := SpeHeap) (Frame := Frame)
      hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_248 hl40
      rfl rfl rfl rfl rfl rfl
      (simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd rfl) hcsCm) rfl)
      hspe hwand)

end LibsignalBinary.Proofs.Cli.RatchetEncrypt3
