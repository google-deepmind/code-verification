/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e
import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2

/-!
# `Historical/WeakState` Stage B Part 1b (`WeakStateDecryptPrekey3b`)

Steps `WeakState`'s `message_decrypt_prekey<Coins>` from `+0x1c08` through:
1. First `try_decrypt_with_state<Coins>` on the freshly promoted session
   `bobSd`, returning `MacFailSpeOwn` (`tag = 24 ≠ 23 DuplicatedMessage`).
2. Error logging (`try_decrypt_from_record` closure), `RawVec<SPE>::grow_one`,
   pushing the tag-24 error into `errs`, and `drop_glue<SessionStructure>` on
   the failed current clone (`+0x2cd4 -> +0x1db0 -> +0x1e6c`).
3. Decoding the archived session `prev = [encodeSessionStructure old_sd]` via
   `WeakStatePrev2.mdp_decode_old_session_at_20f4` (`+0x20f4 -> +0x1f6c`).
4. Second `try_decrypt_with_state<Coins>` on `old_sd`, succeeding with
   `Ok(pt, oldSd')` and branching to `+0x2d50`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b

open Arm64 (leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp emp_sepConj ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToU128 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn sepConj_assoc sepConj_comm sepConj_elim_right sepConj_emp
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepImp_mp ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress MessageType)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptSessionStructureOwn ProstDecodeErrorInnerOwn ProtoSessionData
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionRecordRawOwn
  SessionStructureOwn SignalProtocolErrorValOwn SpeRuntimeVal
  speTagBaseWord vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  MaxLogOffCtx ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliHwStorageInv PollReadyVecResultOwn PreKeySignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  cliAddressOwn_to_protocolAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomAddr shiftAtomPl shiftAtomPl_atomAddr_ne shiftAtomPl_atomAddr_self
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSessionStructureAtom messageDecryptPrekeyClosureAtom
  tryDecryptFromRecordClosureAtom tryDecryptFromRecordClosureSpec_frameX16
  tryDecryptFromRecordClosureSpec_frameX30 tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq evalTryDecryptWithState_dev32_eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid exit_mdpSub reaches_pers_extract
  regs_eq_of_fields sepImp_mp_swap simdV10To15Eq_upd split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_forget_u32)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  SessionStructureArchiveBounded encodeSessionStructure
  encodeSessionStructure_ne_nil_of_ver_ne_zero sessionDecodePhys
  sessionDecodeSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  RelocAny chainMergeSubStack relocAny_congr relocAny_pair relocAny_ptsTo
  relocAny_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val cst16Off20Val_eq cst16Off20Val_split
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e (
  zero64_split_u32 zero128_split
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateDecryptPrekeyCtx wsMdpWin_1b10 wsMdpWin_1db0 wsMdpWin_1e6c
  wsMdpWin_1f20 wsMdpWin_2cd4
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement reaches_with_wsMdp ws_ctx_cst8_10_u64
  ws_ctx_cst8_18_exists_u64 ws_ctx_cst16_20_u128 ws_ctx_cst16_50_u128
  ws_ctx_cst16_70_u128 ws_drop_glue_session_structure_ok
  ws_try_decrypt_from_record_closure_ok
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1 (
  MacFailSpeOwn TryDecryptMacFailPath tryDecryptMacFailSpec
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1 (
  liftWsMdpAtomOk liftWsMdpSymOk
)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a (MdpMergeSavedRegs)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2 (
  MdpEmptySessionSlotsOwn mdp_decode_old_session_at_20f4
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a (
  WeakStatePostCloneStack
)

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost

private theorem tryDecryptMacFailSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : CryptoGames.LibsignalSession.SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (rb : MachineRegs) (v : BitVec 64) :
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre { rb with x16 := v } =
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre rb := rfl

private theorem tryDecryptMacFailSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : CryptoGames.LibsignalSession.SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (rb : MachineRegs) (v : BitVec 64) :
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre { rb with x30 := v } =
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre rb := rfl

attribute [local simp]
  tryDecryptMacFailSpec_frameX16 tryDecryptMacFailSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

local macro "exit_ws3b_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

/-! ## 1. Pure Helpers for `MacFailSpeOwn` Relocation & `1e6c` Empty-Slot Uninit Split -/

private theorem macFailSpe_split_48 {block : BitVec 64 → Nat → SepProp}
    {src : BitVec 64} :
    MacFailSpeOwn block src ⊢
      ∃ₛ (raw : List (BitVec 8)) (H : SepProp),
        ⌜raw.length = 48 ∧ word64OfBytesLE raw 0 = speTagBaseWord + 24#64 ∧
          (∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
            ptsTo dst .full raw ∗ H ⊢ MacFailSpeOwn block dst)⌝ ∗
        ptsTo src .full raw ∗ H := by
  unfold MacFailSpeOwn
  refine sepExists_elim fun strBs => sepExists_elim fun tail16 => ?_
  unfold SignalProtocolErrorValOwn
  refine pure_sepConj_elim_left fun ⟨_, htag, hlen16⟩ => ?_
  have h40 := (relocAny_pair (n1 := 24) (n2 := 16) (by decide)
    (relocAny_vecU8 block .full strBs) (hlen16 ▸ relocAny_ptsTo .full tail16)) (src + 8#64)
  dsimp only at h40
  have haddr : (src + 8#64) + 24#64 = src + 32#64 := by bv_omega
  rw [haddr] at h40
  refine Entails.trans (sepConj_mono_right _ h40) ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun raw40 => ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun H => ?_
  rw [sepConj_comm, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hl40, hrec40⟩ => ?_
  let w24 : BitVec 64 := speTagBaseWord + 24#64
  let raw := leBytes64 w24 ++ raw40
  have hl48 : raw.length = 48 := by simp [raw, AtomSep.Pure.leBytes64_length, hl40]
  have hw0 : word64OfBytesLE raw 0 = w24 := by
    have h1 : leBytes64 (word64OfBytesLE raw 0) = leBytes64 w24 := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
      dsimp only [raw]
      rw [List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
    simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
      congrArg (fun bs => word64OfBytesLE bs 0) h1
  refine Entails.trans ?_ (sepExists_intro _ raw)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨hl48, hw0, fun dst hdst => ?_⟩ ?_
  · refine Entails.trans ?_ (sepExists_intro _ strBs)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    dsimp only
    refine pure_sepConj_intro_left ⟨hdst, htag, hlen16⟩ ?_
    have hsp := ptsTo_append (addr := dst) (dq := .full) (bs1 := leBytes64 w24) (bs2 := raw40)
      (by simp [AtomSep.Pure.leBytes64_length, hl40])
    simp only [AtomSep.Pure.leBytes64_length] at hsp
    change (ptsTo dst .full (leBytes64 w24 ++ raw40) ∗ H) ⊢ _
    rw [hsp, sepConj_assoc]
    refine sepConj_mono_right _ ?_
    have hdst40 : (dst + 8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
    have hback := hrec40 (dst + 8#64) hdst40
    rwa [show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hback
  · have hsp := (ptsTo_append (addr := src) (dq := .full) (bs1 := leBytes64 w24) (bs2 := raw40)
      (by simp [AtomSep.Pure.leBytes64_length, hl40])).symm
    simp only [AtomSep.Pure.leBytes64_length] at hsp
    dsimp only [ptsToU64, raw]
    rw [sepConj_comm, ← sepConj_assoc, ← hsp]; exact Entails.rfl

private theorem split_ptsTo_48_q3 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++
          leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  dsimp only [ptsToU128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl])]
  have h1 : bs.take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by
    conv_rhs => rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add]
  have h2 : (bs.drop 32).take 16 = bs.drop 32 := List.take_of_length_le (by simp [hl])
  simp only [List.drop_zero, h1, h2]
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 32) (bs2 := bs.drop 32)
    (by simp [hl])
  rw [List.take_append_drop, show (bs.take 32).length = 32 by simp [hl]] at ha
  exact ha

private theorem split_ptsTo_48_w0 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) := by
  dsimp only [ptsToU64]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8) (bs2 := bs.drop 8)
    (by simp [hl])
  rw [List.take_append_drop, show (bs.take 8).length = 8 by simp [hl]] at ha
  exact ha

private theorem reaches_forget_ptsTo_len' {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (n : Nat) {bs : List (BitVec 8)}
    (hsplit : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr n hlen hsplit hk

private theorem ws_split_prev_scratch_3e8 (spF : BitVec 64) :
    ptsToUninit (spF + 0x3e8#64) 0x6a8 =
      (ptsToUninit (spF + 0x3e8#64) 0x178 ∗
       ptsToUninit (spF + 0x560#64) 320 ∗
       ptsToUninit (spF + 0x6a0#64) 320 ∗
       ptsToUninit (spF + 0x7e0#64) 320 ∗
       ptsToUninit (spF + 0x920#64) 8 ∗ ptsToUninit (spF + 0x928#64) 8 ∗
       ptsToUninit (spF + 0x930#64) 8 ∗ ptsToUninit (spF + 0x938#64) 8 ∗
       ptsToUninit (spF + 0x940#64) 16 ∗ ptsToUninit (spF + 0x950#64) 8 ∗
       ptsToUninit (spF + 0x958#64) 16 ∗ ptsToUninit (spF + 0x968#64) 8 ∗
       ptsToUninit (spF + 0x970#64) 16 ∗ ptsToUninit (spF + 0x980#64) 8 ∗
       ptsToUninit (spF + 0x988#64) 16 ∗ ptsToUninit (spF + 0x998#64) 8 ∗
       ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 8 ∗
       ptsToUninit (spF + 0x9b8#64) 16 ∗ ptsToUninit (spF + 0x9c8#64) 96 ∗
       ptsToUninit (spF + 0xa28#64) 8 ∗ ptsToUninit (spF + 0xa30#64) 40 ∗
       ptsToUninit (spF + 0xa58#64) 8 ∗ ptsToUninit (spF + 0xa60#64) 24 ∗
       ptsToUninit (spF + 0xa78#64) 16 ∗ ptsToUninit (spF + 0xa88#64) 8) := by
  rw [split_uninit (spF + 0x3e8#64) 0x178 0x530 0x6a8,
    show (spF + 0x3e8#64) + 0x178#64 = spF + 0x560#64 by bv_omega,
    split_uninit (spF + 0x560#64) 320 0x3f0 0x530,
    show (spF + 0x560#64) + 320#64 = spF + 0x6a0#64 by bv_omega,
    split_uninit (spF + 0x6a0#64) 320 0x2b0 0x3f0,
    show (spF + 0x6a0#64) + 320#64 = spF + 0x7e0#64 by bv_omega,
    split_uninit (spF + 0x7e0#64) 320 0x170 0x2b0,
    show (spF + 0x7e0#64) + 320#64 = spF + 0x920#64 by bv_omega,
    split_uninit (spF + 0x920#64) 8 0x168 0x170,
    show (spF + 0x920#64) + 8#64 = spF + 0x928#64 by bv_omega,
    split_uninit (spF + 0x928#64) 8 0x160 0x168,
    show (spF + 0x928#64) + 8#64 = spF + 0x930#64 by bv_omega,
    split_uninit (spF + 0x930#64) 8 0x158 0x160,
    show (spF + 0x930#64) + 8#64 = spF + 0x938#64 by bv_omega,
    split_uninit (spF + 0x938#64) 8 0x150 0x158,
    show (spF + 0x938#64) + 8#64 = spF + 0x940#64 by bv_omega,
    split_uninit (spF + 0x940#64) 16 0x140 0x150,
    show (spF + 0x940#64) + 16#64 = spF + 0x950#64 by bv_omega,
    split_uninit (spF + 0x950#64) 8 0x138 0x140,
    show (spF + 0x950#64) + 8#64 = spF + 0x958#64 by bv_omega,
    split_uninit (spF + 0x958#64) 16 0x128 0x138,
    show (spF + 0x958#64) + 16#64 = spF + 0x968#64 by bv_omega,
    split_uninit (spF + 0x968#64) 8 0x120 0x128,
    show (spF + 0x968#64) + 8#64 = spF + 0x970#64 by bv_omega,
    split_uninit (spF + 0x970#64) 16 0x110 0x120,
    show (spF + 0x970#64) + 16#64 = spF + 0x980#64 by bv_omega,
    split_uninit (spF + 0x980#64) 8 0x108 0x110,
    show (spF + 0x980#64) + 8#64 = spF + 0x988#64 by bv_omega,
    split_uninit (spF + 0x988#64) 16 0xf8 0x108,
    show (spF + 0x988#64) + 16#64 = spF + 0x998#64 by bv_omega,
    split_uninit (spF + 0x998#64) 8 0xf0 0xf8,
    show (spF + 0x998#64) + 8#64 = spF + 0x9a0#64 by bv_omega,
    split_uninit (spF + 0x9a0#64) 16 0xe0 0xf0,
    show (spF + 0x9a0#64) + 16#64 = spF + 0x9b0#64 by bv_omega,
    split_uninit (spF + 0x9b0#64) 8 0xd8 0xe0,
    show (spF + 0x9b0#64) + 8#64 = spF + 0x9b8#64 by bv_omega,
    split_uninit (spF + 0x9b8#64) 16 0xc8 0xd8,
    show (spF + 0x9b8#64) + 16#64 = spF + 0x9c8#64 by bv_omega,
    split_uninit (spF + 0x9c8#64) 96 0x68 0xc8,
    show (spF + 0x9c8#64) + 96#64 = spF + 0xa28#64 by bv_omega,
    split_uninit (spF + 0xa28#64) 8 0x60 0x68,
    show (spF + 0xa28#64) + 8#64 = spF + 0xa30#64 by bv_omega,
    split_uninit (spF + 0xa30#64) 40 0x38 0x60,
    show (spF + 0xa30#64) + 40#64 = spF + 0xa58#64 by bv_omega,
    split_uninit (spF + 0xa58#64) 8 0x30 0x38,
    show (spF + 0xa58#64) + 8#64 = spF + 0xa60#64 by bv_omega,
    split_uninit (spF + 0xa60#64) 24 0x18 0x30,
    show (spF + 0xa60#64) + 24#64 = spF + 0xa78#64 by bv_omega,
    split_uninit (spF + 0xa78#64) 16 8 0x18,
    show (spF + 0xa78#64) + 16#64 = spF + 0xa88#64 by bv_omega]

/-! ## 2. Stage B Part 1b: First MAC-Fail Attempt -> Archived Decode -> Second Ok Attempt (`+0x1c08 -> +0x2d50`) -/

set_option maxHeartbeats 1600000 in
theorem ws_stageb_try1_prev_try2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre Keep : SepProp}
    {rb0 rC : MachineRegs} {rem paC saC : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)}
    {bobSd oldSd oldSd' : ProtoSessionData}
    {pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (htry_fail : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr np
          dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (htry_ok : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem_td : tryDecryptStackNeed m pops ≤ rem)
    (hrem_prev : 432 + chainMergeSubStack m pops ≤ rem)
    (hrem_call : pops.callStack ≤ rem)
    (hrem_free : 128 + m.freeStackNeed ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (hver_old : oldSd.sessionVersion = 4#32)
    (hver_msg : pm.message.messageVersion.zeroExtend 32 = 4#32)
    (harch : SessionStructureArchiveBounded oldSd)
    (htry1_bnd : TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape)
    (htry1_fail : ∀ rDev32 lDev32, rDev32.truncate 8 = rDev → lDev32.truncate 8 = lDev →
      TryDecryptMacFailPath F K pops bobSd pm.message .preKey
        rName rDev32 lName lDev32 tape)
    (htry2_bnd : ∀ tp', TryDecryptWithStateBounded F K pops oldSd pm.message rName lName tp')
    (htry2_pred : ∀ tp', pops.tryDecryptPred oldSd pm.message .preKey rName rDev lName lDev tp')
    (htry2_ok : ∀ tp', evalTryDecryptWithState F K pops oldSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tp' = .ok (pt, oldSd'))
    (hpaC : 2 * tryDecryptPhysCost pops pm.message.ciphertext.length +
      pops.callPhys + sessionDecodePhys pops oldSd ≤ paC)
    (hsaC : 2 * tryDecryptSlotsCost pops pm.message.ciphertext.length +
      pops.callSlots + sessionDecodeSlots pops oldSd ≤ saC)
    (hspC : rC.sp = rb0.sp - 0xce0#64) (hx19 : rC.x19 = a.futPtr)
    (hx27 : rC.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hx29 : rC.x29 = rb0.sp - 0x60#64) (hsimdC : SimdV10To15Eq rb0 rC)
    (hk : ∀ (errCap : Nat) (errBuf nextPtr2 : BitVec 64) (tape2 : List (BitVec 8))
      paD saD (rD : MachineRegs),
      1 ≤ errCap → 48 * errCap < 2 ^ 63 →
      errBuf ≠ 0#64 → errBuf.toNat % 8 = 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64 →
      paC - 2 * tryDecryptPhysCost pops pm.message.ciphertext.length -
        pops.callPhys - sessionDecodePhys pops oldSd ≤ paD →
      saC - 2 * tryDecryptSlotsCost pops pm.message.ciphertext.length -
        pops.callSlots - sessionDecodeSlots pops oldSd ≤ saD →
      rD.sp = rb0.sp - 0xce0#64 → rD.x19 = a.futPtr →
      rD.x21 = (rb0.sp - 0xce0#64) + 0xa90#64 →
      rD.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      rD.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rD →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2d50#64)
        (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
           [encodeSessionStructure oldSd] (some bobSd) ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         CoinsState pl dqTape nextPtr2 tape2 ∗ CliHwStorageInv pl ∗
         ptsToUninit spF 0x60 ∗
         ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
         ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
         ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
         ptsToUninit (spF + 0x78#64) 0x38 ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xb8#64) 0x18 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0x198 ∗
         PollReadyVecResultOwn m.Block (spF + 0x270#64) (some pt) ∗
         ptsToUninit (spF + 0x2a0#64) 0x128 ∗
         ptsToU64 (spF + 0x3c8#64) .full (BitVec.ofNat 64 errCap) ∗
         ptsToU64 (spF + 0x3d0#64) .full errBuf ∗
         ptsToU64 (spF + 0x3d8#64) .full 1#64 ∗
         ptsToU64 (spF + 0x3e0#64) .full (-1#64) ∗
         ptsToUninit (spF + 0x3e8#64) 0x538 ∗
         ptsToU64 (spF + 0x920#64) .full 0#64 ∗
         ptsToUninit (spF + 0x928#64) 8 ∗
         SessionStructureOwn m.Block (spF + 0x930#64) .full oldSd' ∗
         ptsToUninit (spF + 0xa88#64) 8 ∗
         ptsToUninit (spF + 0xa90#64) 0x1e0 ∗
         MacFailSpeOwn m.Block errBuf ∗
         ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
         m.Block errBuf (48 * errCap) ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1c08#64)
      (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
         [encodeSessionStructure oldSd] (some bobSd) ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
       WeakStatePostCloneStack m spF a pm bobSd ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paC saC ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h270_nz : spF + 0x270#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h270_al : (spF + 0x270#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h270_48 : (spF + 0x270#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha90_nz : spF + 0xa90#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have ha90_al : (spF + 0xa90#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h930_nz : spF + 0x930#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h930_al : (spF + 0x930#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3c8_al : (spF + 0x3c8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3c8_16 : (spF + 0x3c8#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, _⟩
  dsimp only [WeakStatePostCloneStack]
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  have hrepack_pm :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
          pm.message innerAddrs ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt
          pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block
          (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block
          (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt
          pm.baseKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt
          pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  -- Split [spF + 0xd8..0x3a0] around sret [spF + 0x270..0x2a0]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0x2c8 =
      (ptsToUninit (spF + 0xd8#64) 0x198 ∗ ptsToUninit (spF + 0x270#64) 48 ∗
       ptsToUninit (spF + 0x2a0#64) 0x100) := by
    rw [split_uninit (spF + 0xd8#64) 0x198 0x130 0x2c8,
      show (spF + 0xd8#64) + 0x198#64 = spF + 0x270#64 by bv_omega,
      split_uninit (spF + 0x270#64) 48 0x100 0x130,
      show (spF + 0x270#64) + 48#64 = spF + 0x2a0#64 by bv_omega]
  sep_rw [Entails.of_eq hd8_sp]
  -- 1. First try_decrypt_with_state at +0x1c08 (wsMdpWin_1b10 localOff 0xf8) -> +0x2cd4
  refine reaches_with_wsMdp wsMdpWin_1b10 0x1b10 0xf8 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 hven0 => ?_
  have _ := hcode0; have _ := hven0 wsMdpWin_1b10.id 0x114
  rw [regs_eq_of_fields rC
    { rC with sp := spF, x19 := a.futPtr, x27 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hspC) (h19 := hx19) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x114
  have htd1_fail := htry1_fail rDev32 lDev32 hr32 hl32
  have htd1_pa : tryDecryptPhysCost pops pm.message.ciphertext.length ≤ paC := by omega
  have htd1_sa : tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ saC := by omega
  have htd_rem : tryDecryptStackNeed m pops ≤ rem := by omega
  sym_call (liftWsMdpAtomOk wsMdpWin_1b10 0x1b10 (by decide)
    (htry_fail (spF + 0x270#64) (spF + 0xa90#64) a.remoteAddrPtr a.localAddrPtr a.ctPtr
      nextPtr dqR dqL dqCt dqTape bobSd pm.message innerAddrs .preKey 0#64
      rName rDev32 lName lDev32 tape paC saC))
  sym_bind_regs rTd1; have hcsTd1 := ‹CalleeSavedPreserved _ _›
  have hsimdTd1 : SimdV10To15Eq rb0 rTd1 :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdC) hcsTd1)
  sym_open_inv as ⟨pa1, sa1, sdErr1, nextPtr1, tape1, hpa1, hsa1⟩
  -- Unpack MacFailSpeOwn at spF + 0x270 to expose tag word 0x8000000000000018
  refine reaches_apply_sub (macFailSpe_split_48 (block := m.Block) (src := spF + 0x270#64))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rawErr1, HErr1, hraw48, hrawW0, hpackErr1⟩
  have hw0_sp := split_ptsTo_48_w0 (spF + 0x270#64) hraw48
  rw [hrawW0] at hw0_sp
  sep_rw [Entails.of_eq hw0_sp]
  sym_steps; sym_bind_regs r2cd4
  exit_ws3b_to ctx 0x2cd4#64
  sep_rw [Entails.of_eq hw0_sp.symm]
  -- 2. wsMdpWin_2cd4 (0x2cd4..0x2d4c -> 0x1db0)
  have h3e0_sp : ptsToUninit (spF + 0x3e0#64) 0x6b0 =
      (ptsToUninit (spF + 0x3e0#64) 32 ∗ ptsToUninit (spF + 0x400#64) 16 ∗
       ptsToUninit (spF + 0x410#64) 0x680) := by
    rw [split_uninit (spF + 0x3e0#64) 32 0x690 0x6b0,
      show (spF + 0x3e0#64) + 32#64 = spF + 0x400#64 by bv_omega,
      split_uninit (spF + 0x400#64) 16 0x680 0x690,
      show (spF + 0x400#64) + 16#64 = spF + 0x410#64 by bv_omega]
  sep_rw [Entails.of_eq h3e0_sp]
  sep_rw [Entails.of_eq (split_ptsTo_48_q3 (spF + 0x270#64) hraw48)]
  refine reaches_with_wsMdp wsMdpWin_2cd4 0x2cd4 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have _ := hven1 wsMdpWin_2cd4.id 0x48
  have _ := hven1 wsMdpWin_2cd4.id 0x60
  sym_steps to 0x48
  have hlog_rem : 432 ≤ rem := by omega
  sym_call (liftWsMdpAtomOk wsMdpWin_2cd4 0x2cd4 (by decide)
    (ws_try_decrypt_from_record_closure_ok hctx hlog))
  sym_bind_regs rLog; have hcsLog := ‹CalleeSavedPreserved _ _›
  have hsimdLog : SimdV10To15Eq rb0 rLog :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdTd1) hcsLog)
  sym_steps to 0x60
  have hgrow_rem : pops.callStack ≤ rem := by omega
  have hgrow_p : (spF + 0x3c8#64).toNat % 8 = 0 ∧ (spF + 0x3c8#64).toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ 48 ∧ ([] : List (BitVec 8)).length ≤ 48 * 0 ∧ 48 * max 4 (2 * 0) < 2 ^ 62 ∧
      pops.callPhys ≤ pa1 ∧ pops.callSlots ≤ sa1 :=
    ⟨h3c8_al, h3c8_16, by decide, by decide, by decide, by omega, by omega⟩
  sym_call (liftWsMdpSymOk wsMdpWin_2cd4 0x2cd4
    (hp.grow_one_spe_ok (spF + 0x3c8#64) 8#64 0 [] pa1 sa1 (by decide)))
  sym_bind_regs rGr; have hcsGr := ‹CalleeSavedPreserved _ _›
  have hsimdGr : SimdV10To15Eq rb0 rGr :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdLog hcsGr)
  sym_open_inv as ⟨errCap, errBuf, pa2, sa2, hcap_pos, hcap_le, hcap48,
    hebuf_nz, hebuf_al, hebuf_bd, hpa2, hsa2⟩
  dsimp only [List.length_nil, Nat.sub_zero]
  simp only [AtomSep.ptsTo_nil, emp_sepConj]
  have hebuf_sp : ptsToUninit errBuf (48 * errCap) =
      (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗
       ptsToUninit (errBuf + 48#64) (48 * (errCap - 1))) := by
    rw [split_uninit errBuf 48 (48 * (errCap - 1)) (48 * errCap) (by omega) (by omega),
      split_uninit errBuf 32 16 48]
    simp only [sepConj_assoc]
  sep_rw [Entails.of_eq hebuf_sp]
  sym_steps; sym_bind_regs r1db0
  exit_ws3b_to ctx 0x1db0#64
  -- Forget the 48B copy at spF + 0x3e0..0x410 and original at spF + 0x270..0x2a0
  refine reaches_forget_ptsTo_len' (spF + 0x270#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo_len' (spF + 0x290#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_merge_uninit (spF + 0x270#64) 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len' (spF + 0x3e0#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo_len' (spF + 0x400#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 48 0x680 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- Split [spF + 0x3e0..0xa90] into 8 (for -1 at 0x3e0) + 0x6a8
  have h3e0_8 := split_uninit (spF + 0x3e0#64) 8 0x6a8 0x6b0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h3e0_8
  sep_rw [Entails.of_eq h3e0_8]
  -- Split [spF + 0x80..0xa0] into 16 + 16, and [spF + 0xb8..0xd0] into 8 + 16
  have h80_sp := split_uninit (spF + 0x80#64) 16 16 0x20
  have hb8_sp := split_uninit (spF + 0xb8#64) 8 16 0x18
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h80_sp hb8_sp
  sep_rw [Entails.of_eq h80_sp]; sep_rw [Entails.of_eq hb8_sp]
  -- Unpack SessionRecordRawOwn [encodeSessionStructure oldSd] (some bobSd)
  let encBs := encodeSessionStructure oldSd
  have henc_ne : encBs ≠ [] :=
    encodeSessionStructure_ne_nil_of_ver_ne_zero (by rw [hver_old]; decide)
  have henc_pos : 1 ≤ encBs.length := List.length_pos_of_ne_nil henc_ne
  have henc_24 : encBs.length ≤ 2 ^ 24 :=
    Nat.le_trans harch.2.2.2.2.2.2.2.2.2.2 (by decide)
  dsimp only [SessionRecordRawOwn]
  sym_open_inv as ⟨hrec368⟩
  sym_open_inv [RustVecVecU8Own] as ⟨prevCap, prevBuf, hprev24, hpcap_ge1, hpcap63,
    hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩
  dsimp only [List.length_singleton] at hpcap_ge1 ⊢
  have hpcap_ne0 : prevCap ≠ 0 := by omega
  simp only [hpcap_ne0, ↓reduceIte]
  dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp]
  sym_open_inv [RustVecU8Own] as ⟨elemCap, elemPtr, helem24, hecap_ge, hecap63,
    heptr_nz, heptr_bd⟩
  have hecap_ne0 : elemCap ≠ 0 := by dsimp only [encBs] at henc_pos; omega
  simp only [hecap_ne0, ↓reduceIte]
  -- 3. wsMdpWin_1db0 (0x1db0..0x1e28 -> 0x1e6c): push err1, drop sdErr1, init prev loop
  refine reaches_with_wsMdp wsMdpWin_1db0 0x1db0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 wsMdpWin_1db0.id 0x14
  have hc20 := ws_ctx_cst16_20_u128 hctx
  have hc50 := ws_ctx_cst16_50_u128 hpl hctx
  have hc70 := ws_ctx_cst16_70_u128 hpl hctx
  have hc18 := ws_ctx_cst8_18_exists_u64 hctx
  have hc10 := ws_ctx_cst8_10_u64 hctx
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1db0.id _ 0x1db0] at hc20 hc50 hc70 hc18 hc10
  dsimp only [ptsToU128, ptsToU64] at hc20 hc50 hc70 hc10
  refine reaches_pers_extract hc20 (hk := ?_)
  refine reaches_pers_extract hc50 (hk := ?_)
  refine reaches_pers_extract hc70 (hk := ?_)
  refine reaches_pers_extract hc18 (hk := ?_)
  sym_open_inv as ⟨w18⟩
  dsimp only [ptsToU64]
  refine reaches_pers_extract hc10 (hk := ?_)
  rw [cst16Off20Val_eq]
  sym_steps to 0x14
  have hdrop_rem : m.freeStackNeed ≤ rem := by omega
  sym_call (liftWsMdpAtomOk wsMdpWin_1db0 0x1db0 (by decide)
    (ws_drop_glue_session_structure_ok m (spF + 0xa90#64) sdErr1 pa2 sa2 hpl hctx hrt hm))
  sym_bind_regs rDr; have hcsDr := ‹CalleeSavedPreserved _ _›
  have hsimdDr : SimdV10To15Eq rb0 rDr :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdGr) hcsDr)
  -- Pack MacFailSpeOwn at errBuf from the 48B stored there
  have herr_repack :
      (ptsTo errBuf .full (leBytes128 (word128OfBytesLE rawErr1 0) ++
          leBytes128 (word128OfBytesLE (rawErr1.drop 16) 0)) ∗
       ptsToU128 (errBuf + 32#64) .full (word128OfBytesLE (rawErr1.drop 32) 0) ∗
       HErr1) ⊢ MacFailSpeOwn m.Block errBuf := by
    rw [← sepConj_assoc, ← split_ptsTo_48_q3 errBuf hraw48]
    exact hpackErr1 errBuf (by omega)
  refine reaches_apply_sub herr_repack (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  rw [show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega,
    show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega]
  sym_steps; sym_bind_regs r1e6c
  exit_ws3b_to ctx 0x1e6c#64
  -- 4. wsMdpWin_1e6c (0x1e6c..0x1edc -> 0x20f4)
  sep_rw [Entails.of_eq (ws_split_prev_scratch_3e8 spF)]
  have hel_pair := ptsToU64_pair_eq (prevBuf + 8#64) elemPtr (BitVec.ofNat 64 encBs.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hel_pair
  sep_rw [Entails.of_eq hel_pair]
  have hbe8_sp := split_uninit (spF + 0xbe8#64) 8 0x80 0x88
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbe8_sp
  sep_rw [Entails.of_eq hbe8_sp]
  refine reaches_with_wsMdp wsMdpWin_1e6c 0x1e6c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
  have _ := hcode3
  have hx29_e6c : r1e6c.x29 = spF + 0xc80#64 := by
    have : r1e6c.x29 = rb0.sp - 0x60#64 := rfl
    rw [this]; dsimp only [spF]; bv_omega
  rw [regs_eq_of_fields r1e6c { r1e6c with x29 := spF + 0xc80#64 } (h29 := hx29_e6c)]
  sym_steps to 0x6c
  sym_steps 1
  sym_branch hcbnz_len
  · sym_bind_regs r20f4
    exit_ws3b_to ctx 0x20f4#64
    sep_rw [Entails.of_eq hel_pair.symm]
    -- Pack MdpEmptySessionSlotsOwn and CliProstBufCursorOwn
    have hz128 := zero128_split
    have hz64 := zero64_split_u32
    have hc20_sp := cst16Off20Val_split
    dsimp only [ptsToU128, ptsToU64] at hz128 hz64 hc20_sp
    rw [hz128 (spF + 0x940#64), hz128 (spF + 0x958#64),
      hz128 (spF + 0x970#64), hz128 (spF + 0x988#64),
      hz128 (spF + 0x9a0#64), hc20_sp (spF + 0x9b8#64),
      show leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 by decide,
      hz128 (spF + 0xa78#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hz64 (spF + 0xa78#64), hz64 (spF + 0xa80#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpack_cur :
        (ptsTo (spF + 0xbe8#64) .full (leBytes64 (spF + 0x920#64)) ∗
         ptsTo (spF + 0x920#64) .full (leBytes64 elemPtr) ∗
         ptsTo (spF + 0x928#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length))) ⊢
        CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64) elemPtr encBs := by
      unfold CliProstBufCursorOwn; dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by dsimp only [encBs]; omega⟩ Entails.rfl
    sep_rw [hpack_cur]
    -- Split [spF + 0xa90..0xbe8] (344B) into 104 + 240, and [spF + 0xbf0..0xc70] (0x80) into 104 + 24
    have ha90_sp : ptsToUninit (spF + 0xa90#64) 344 =
        (ptsToUninit (spF + 0xa90#64) 104 ∗ ptsToUninit (spF + 0xaf8#64) 240) := by
      rw [split_uninit (spF + 0xa90#64) 104 240 344,
        show (spF + 0xa90#64) + 104#64 = spF + 0xaf8#64 by bv_omega]
    have hbf0_sp : ptsToUninit (spF + 0xbf0#64) 0x80 =
        (ptsToUninit (spF + 0xbf0#64) 104 ∗ ptsToUninit (spF + 0xc58#64) 24) := by
      rw [split_uninit (spF + 0xbf0#64) 104 24 0x80,
        show (spF + 0xbf0#64) + 104#64 = spF + 0xc58#64 by bv_omega]
    sep_rw [Entails.of_eq ha90_sp]; sep_rw [Entails.of_eq hbf0_sp]
    -- Construct aPrev with pollSretPtr := r20f4.x20 so MdpMergeSavedRegs holds
    let aPrev : MdpArgs :=
      { pollSretPtr := r20f4.x20, futPtr := a.futPtr, cxPtr := a.cxPtr,
        ctPtr := a.ctPtr, remoteAddrPtr := a.remoteAddrPtr, localAddrPtr := a.localAddrPtr,
        sessionStorePtr := a.sessionStorePtr, identityStorePtr := a.identityStorePtr,
        preKeyStorePtr := a.preKeyStorePtr, signedPreKeyStorePtr := a.signedPreKeyStorePtr,
        kyberPreKeyStorePtr := a.kyberPreKeyStorePtr, csprngPtr := a.csprngPtr,
        wakerVt := a.wakerVt }
    have hs20f4 : MdpMergeSavedRegs rb0 aPrev prevBuf r20f4 :=
      ⟨rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdDr⟩
    -- 5. Full archived-session decode (+0x20f4 -> +0x1f6c)
    refine Reaches.mono_pre
      (by dsimp only [MdpEmptySessionSlotsOwn, ptsToU128, ptsToU64, ptsToU32, vecNoneNicheWord, spF]
          sep_frame; exact Entails.rfl) <|
      mdp_decode_old_session_at_20f4 m hpool pops aPrev oldSd
        (pm.message.messageVersion.zeroExtend 32) prevBuf elemPtr .full
        rem pa2 sa2 rb0 r20f4 _ post hsp0 hf_le (by omega) hver_old harch hver_msg
        (by omega) (by omega) hpl hctx hrt hm hrts hwire hp hslow hs20f4
        fun r1f6c pa3 sa3 hsp_3 hx21_3 hx19_3 _ _ _ _ _ hx29_3 hsimd_3 hpa3 hsa3 => ?_
    -- Repack SessionRecordRawOwn [encodeSessionStructure oldSd] (some bobSd)
    have hpack_elem :
        (ptsToU64 prevBuf .full (BitVec.ofNat 64 elemCap) ∗
         ptsTo (prevBuf + 8#64) .full (leBytes64 elemPtr) ∗
         ptsTo (prevBuf + 16#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length)) ∗
         ptsTo elemPtr .full encBs ∗
         ptsToUninit (elemPtr + BitVec.ofNat 64 encBs.length) (elemCap - encBs.length) ∗
         m.Block elemPtr elemCap) ⊢
        RustVecU8Own m.Block prevBuf .full encBs := by
      unfold RustVecU8Own; dsimp only [ptsToU64]
      refine Entails.trans ?_ (sepExists_intro _ elemCap)
      refine Entails.trans ?_ (sepExists_intro _ elemPtr)
      simp only [hecap_ne0, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨helem24, hecap_ge, hecap63, heptr_nz, heptr_bd⟩ Entails.rfl
    sep_rw [hpack_elem]
    have hpack_rec :
        (ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
         ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗
         ptsToU64 (a.futPtr + 0xf0#64) .full 1#64 ∗
         RustVecU8Own m.Block prevBuf .full encBs ∗
         ptsToUninit (prevBuf + 24#64) (24 * (prevCap - 1)) ∗
         m.Block prevBuf (24 * prevCap) ∗
         OptSessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full (some bobSd)) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encBs] (some bobSd) := by
      unfold SessionRecordRawOwn RustVecVecU8Own; dsimp only [ptsToU64]
      refine pure_sepConj_intro_left hrec368 ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevCap))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevBuf))
      dsimp only [List.length_singleton, RustVecU8SliceOwn]
      rw [sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, hpcap_ne0, ↓reduceIte, sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨hprev24, hpcap_ge1, hpcap63, hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩ Entails.rfl
    refine reaches_apply_sub hpack_rec
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    -- 6. Second try_decrypt_with_state at +0x1f6c (wsMdpWin_1f20 localOff 0x4c) -> +0x2d50
    have heval2 := evalTryDecryptWithState_dev32_eq F K pops oldSd pm.message .preKey
      rName rDev32 rDev lName lDev32 lDev tape1 hr32 hl32
    have htry2_ok' : evalTryDecryptWithState F K pops oldSd pm.message .preKey
        rName rDev32 lName lDev32 tape1 = .ok (pt, oldSd') := by
      rw [heval2]; exact htry2_ok tape1
    have hpan2_f : (evalTryDecryptWithState F K pops oldSd pm.message .preKey
        rName rDev32 lName lDev32 tape1).isPanic = false := by
      rw [htry2_ok']; rfl
    have htrp2 : pops.tryDecryptPred oldSd pm.message .preKey rName (rDev32.truncate 8)
        lName (lDev32.truncate 8) tape1 := by
      rw [hr32, hl32]; exact htry2_pred tape1
    refine reaches_with_wsMdp wsMdpWin_1f20 0x1f20 0x4c hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode4 hven4 => ?_
    have _ := hcode4; have _ := hven4 wsMdpWin_1f20.id 0x68
    rw [regs_eq_of_fields r1f6c
      { r1f6c with sp := spF, x19 := a.futPtr, x21 := spF + 0xa90#64, x29 := rb0.sp - 0x60#64 }
      (hsp := hsp_3) (h19 := hx19_3) (h21 := hx21_3)
      (h29 := by rw [hx29_3]; dsimp only [spF]; bv_omega)]
    sym_steps to 0x68
    have htd2_bnd := htry2_bnd tape1
    have htd2_pa : tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa3 := by omega
    have htd2_sa : tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa3 := by omega
    sym_call (liftWsMdpAtomOk wsMdpWin_1f20 0x1f20 (by decide)
      (htry_ok (spF + 0x270#64) (spF + 0x930#64) a.remoteAddrPtr a.localAddrPtr a.ctPtr
        nextPtr1 dqR dqL dqCt dqTape oldSd pm.message innerAddrs .preKey 1#64
        rName rDev32 lName lDev32 tape1 pa3 sa3))
    sym_bind_regs rTd2; have hcsTd2 := ‹CalleeSavedPreserved _ _›
    have hsimdTd2 : SimdV10To15Eq rb0 rTd2 :=
      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd_3) hcsTd2)
    rw [htry2_ok']; dsimp only
    sym_open_inv as ⟨pa4, sa4, nextPtr2, tape2, hpa4, hsa4⟩
    -- Peek word0 = -2 of PollReadyVecResultOwn at spF + 0x270
    dsimp only [PollReadyVecResultOwn]
    sym_open_inv as ⟨tail16Pt, hsp624, hl16Pt⟩
    sym_steps; sym_bind_regs rD
    exit_ws3b_to ctx 0x2d50#64
    -- Repack PollReadyVecResultOwn, PreKeySignalMessageOwn, CliAddressOwn
    have hrepack_poll :
        (ptsToU64 (spF + 0x270#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
         RustVecU8Own m.Block (spF + 0x270#64 + 8#64) .full pt ∗
         ptsTo (spF + 0x270#64 + 32#64) .full tail16Pt) ⊢
        PollReadyVecResultOwn m.Block (spF + 0x270#64) (some pt) := by
      unfold PollReadyVecResultOwn
      refine Entails.trans ?_ (sepExists_intro _ tail16Pt)
      rw [pure_eq_emp ⟨hsp624, hl16Pt⟩, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hrepack_poll
      (by dsimp only [ptsToU64, LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (hr32 ▸ LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.protocolAddressOwn_to_cliAddressOwn
        m.Block a.remoteAddrPtr dqR rName rDev32)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (hl32 ▸ LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.protocolAddressOwn_to_cliAddressOwn
        m.Block a.localAddrPtr dqL lName lDev32)
      (by sep_frame; exact Entails.rfl) ?_
    -- Forget dead stack slots and merge into clean ranges for WeakStateDecryptPrekey4
    refine reaches_forget_u64 (spF + 0x58#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x78#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len' (spF + 0x80#64) 16 (by sep_frame; exact Entails.rfl)
      (by simp [AtomSep.Pure.leBytes128_length]) ?_
    refine reaches_forget_ptsTo_len' (spF + 0x90#64) 16 (by sep_frame; exact Entails.rfl)
      (by simp [AtomSep.Pure.leBytes128_length]) ?_
    refine reaches_forget_u64 (spF + 0xa0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0xa8#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len' (spF + 0xc0#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl)
      (by simp [AtomSep.Pure.leBytes128_length]) ?_
    refine reaches_forget_u64 (spF + 0x3a0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (spF + 0x3ac#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3b0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3b8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3c0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    -- Merge stack uninit ranges
    refine reaches_merge_uninit spF 0x58 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x78#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x78#64) 24 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x78#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x78#64) 48 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x78#64) 52 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2a0#64) 0x100 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2a0#64) 0x108 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2a0#64) 0x10c 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2a0#64) 0x10d 3 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2a0#64) 0x110 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2a0#64) 0x118 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2a0#64) 0x120 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3e8#64) 0x178 320 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3e8#64) 0x2b8 320 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3e8#64) 0x3f8 320 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa90#64) 104 240 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa90#64) 344 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa90#64) 352 104 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa90#64) 456 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [ptsToU64, spF]
          simp only [Nat.reduceAdd]
          sep_perm)
      (hk errCap errBuf nextPtr2 tape2 pa4 sa4 rD
        (by omega) hcap48 hebuf_nz hebuf_al hebuf_bd
        (by omega) (by omega) rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimdTd2))
  · exfalso
    have hzero : encBs.length = 0 := by
      have h0 : BitVec.ofNat 64 encBs.length = 0#64 := by
        simpa only [bne_eq_false_iff_eq] using hcbnz_len
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
    omega

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b
