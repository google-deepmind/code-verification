/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey3
public import LibsignalBinary.Proofs.Cli.SmallClonePool1
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.HandshakeClone0
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1

/-!
# `Natural/Bug33` `message_decrypt_prekey` Stage B (`Bug33DecryptPrekey4`)

Verifies `Bug33`'s Stage B on the concrete OPK happy path (`+0x15b0 -> rb0.x30`):
1. `bug33_stageb_clone_15b0` (`+0x15b0 -> +0x1b70`): copies `Bug33`'s 12B
   `PreKeyOffsets`, clones the 5 non-empty `Vec<u8>` fields of fresh Bob
   `bobSd`, packs `SessionStructureOwn` at `spF + 0xa80`, passes version check.
2. `bug33_stageb_try_decrypt_1b70` (`+0x1b70 -> +0x01e0`): calls
   `try_decrypt_with_state`, copies `sd''` into `SessionRecord`, skips empty
   `errs`, saves `pt` at `a.futPtr + 0x280`, starts `save_identity`.
3. `bug33_stageb_commit_01e0` (`+0x01e0 -> rb0.x30`): polls `save_identity`,
   calls & polls `mark_kyber_pre_key_used` (**no `remove_pre_key`!** -> `chOpk`
   unchanged), calls & polls `store_session`, drops `SessionStructure` + empty
   `prev`, writes `PollReadyVecResultOwn (some pt)`, sets state `1#8`, returns.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp fdCredit fsEntries ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsTo_nil
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  emp_sepConj stackBelow_free_uninit
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimePlacement RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptPendingKyberOwn OptPendingPreKeyOwn OptProtoChainOwn OptSessionStructureOwn
  ProtoChainData ProtoChainOwn ProtoSessionData RustVecU8Own RustVecVecU8Own
  SessionRecordRawOwn SessionStructureOwn VecProtoChainOwn resultOkNeg2Word
  vecNoneNicheWord
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef CliHwStorageInv DirOwn PollReadyUnitResultOwn
  PollReadyVecResultOwn PreKeySignalMessageOwn addressTextBytes decimalBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead PollReadyBoolResultOwn StoresTraitVtablesLoaded
  baseKeysSuffixBytes cliAddressOwn_to_protocolAddressOwn dirUpsert
  evalMarkKyberUsed evalPeerIdentity identitiesDirBytes lastResortKyberDirBytes
  markKyberPreKeyUsedFutVtAtom noopRetSpec noopRetSpec_frameX16
  noopRetSpec_frameX30 oneTimeKyberDirBytes protocolAddressOwn_to_cliAddressOwn
  saveIdentityFutVtAtom storeSessionFutVtAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed32Ptr3TraitSpec boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  markKyberPreKeyUsedPollSpec markKyberPreKeyUsedPollSpec_frameX16
  markKyberPreKeyUsedPollSpec_frameX30 markKyberPreKeyUsedSpec
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  saveIdentityPollSpec saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  saveIdentitySpec storeSessionPollSpec storeSessionPollSpec_frameX16
  storeSessionPollSpec_frameX30 storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomAddr shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSessionStructureAtom messageDecryptPrekeyClosureAtom
  tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ProtoChainCloneBounded ofNat64_add_one_ne_zero ofNat64_eq_zero_iff reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reaches_blr_call reaches_materialize_uninit relocAt_of_relocHead
  relocHead_sessionStructure split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  reaches_apply_sub readSlice_zero_leBytes128_pair sessionStructure_peek_cap
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn MdpSavedRegs SimdV10To15Eq boxedFut32MarkKyber_to_raw
  boxedFut32Ptr3_to_raw evalTryDecryptWithState_dev32_eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  ptsToU32_regIds_eq regIdWord
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid exit_mdpSub reaches_bupd_sub
  reaches_pers_extract reaches_with_fut_vt regs_eq_of_fields sepImp_mp_swap
  simdV10To15Eq_upd split_ptsTo_word32 split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_forget_u32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeChainCloneAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reloc_protoChain
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms (
  Bug33DecryptPrekeyCtx bug33MdpWin_007c bug33MdpWin_01e0 bug33MdpWin_0218
  bug33MdpWin_0418 bug33MdpWin_06d4 bug33MdpWin_150c bug33MdpWin_1798
  bug33MdpWin_1830 bug33MdpWin_186c bug33MdpWin_190c bug33MdpWin_1968
  bug33MdpWin_19cc bug33MdpWin_1a78 bug33MdpWin_1ca0 bug33MdpWin_3410
  bug33MdpWin_3524
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  bug33_drop_glue_session_structure_ok bug33_memcpy_uninit_ok
  reaches_with_bug33Mdp vt_slot_mark_kpk_of_vt vt_slot_save_id_of_vt
  vt_slot_store_session_of_vt
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1 (
  liftBug33MdpAtomOk liftBug33MdpSymOk ptsTo_drop_future_dealloc
  reaches_forget_u128
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

local macro "exit_mdp4_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

/-! ## 1. Pure Helpers for Stage B -/

private theorem bug33_maxLog_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (hlog : ctx ⊢ MaxLogOffCtx pl) :
    ctx ⊢ MaxLogOffCtx
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) := by
  dsimp only [MaxLogOffCtx] at hlog ⊢
  exact hlog

private theorem pair32_low_byte (a b : BitVec 32) (s : Nat) (hs : s + 8 ≤ 32) :
    BitVec.extractLsb' s 8 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      BitVec.extractLsb' s 8 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt32 : s + i < 32 := by omega
  have hlt64 : s + i < 64 := by omega
  simp [hi, hlt32, hlt64]

private theorem pair32_high_byte (a b : BitVec 32) (s : Nat) (hs : s + 8 ≤ 32) :
    BitVec.extractLsb' (32 + s) 8 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      BitVec.extractLsb' s 8 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt32 : s + i < 32 := by omega
  have hnlt32 : ¬ (32 + s + i < 32) := by omega
  have hlt64 : 32 + s + i < 64 := by omega
  have hsub : 32 + s + i - 32 = s + i := by omega
  have ha : a.getLsbD (32 + s + i) = false := by
    rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
  simp [hi, hlt32, hnlt32, hlt64, hsub, ha]

private theorem ptsTo_pair32_eq_u64 (p : BitVec 64) (a b : BitVec 32) :
    ptsToU64 p .full (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
  have hbytes : leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      leBytes32 a ++ leBytes32 b := by
    simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq,
      and_true]
    exact ⟨pair32_low_byte a b 0 (by decide), pair32_low_byte a b 8 (by decide),
      pair32_low_byte a b 16 (by decide), pair32_low_byte a b 24 (by decide),
      pair32_high_byte a b 0 (by decide), pair32_high_byte a b 8 (by decide),
      pair32_high_byte a b 16 (by decide), pair32_high_byte a b 24 (by decide)⟩
  dsimp only [ptsToU64, ptsToU32]
  rw [hbytes, ptsTo_append (addr := p) (by simp)]
  simp only [AtomSep.Pure.leBytes32_length]

private theorem split_tail40_4_16_16_4 (p : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
       ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0) ∗
       ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) h,
    split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [h]),
    split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [h]),
    split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 bs))) = [] := by
    simp [h]
  rw [hnil, ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hpos : 1 ≤ bs.length)
    (hlt63 : bs.length < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl _, hlt63, hbuf_ne, hbuf_bnd⟩, emp_sepConj]
  have hnz : bs.length ≠ 0 := by omega
  simp only [hnz, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj]
  exact Entails.rfl

private theorem pack_vecProtoChain_nil {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 8#64 ∗
     ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
    VecProtoChainOwn block hdrPtr .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hhdr, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    emp_sepConj]
  simp only [↓reduceIte, sepConj_emp]
  exact Entails.rfl

private theorem pack_optProtoChain_none {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {q0 q1 q2 q3 q4 q5 : BitVec 128}
    (hp : p.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU64 p .full vecNoneNicheWord ∗
     ptsToU128 (p + 8#64) .full q0 ∗ ptsToU128 (p + 24#64) .full q1 ∗
     ptsToU128 (p + 40#64) .full q2 ∗ ptsToU128 (p + 56#64) .full q3 ∗
     ptsToU128 (p + 72#64) .full q4 ∗ ptsToU128 (p + 88#64) .full q5) ⊢
    OptProtoChainOwn block p .full none := by
  let bs96 := ((((leBytes128 q0 ++ leBytes128 q1) ++ leBytes128 q2) ++
    leBytes128 q3) ++ leBytes128 q4) ++ leBytes128 q5
  have hjoin :
      (ptsToU128 (p + 8#64) .full q0 ∗ ptsToU128 (p + 24#64) .full q1 ∗
       ptsToU128 (p + 40#64) .full q2 ∗ ptsToU128 (p + 56#64) .full q3 ∗
       ptsToU128 (p + 72#64) .full q4 ∗ ptsToU128 (p + 88#64) .full q5) =
      ptsTo (p + 8#64) .full bs96 := by
    dsimp only [ptsToU128, bs96]
    rw [ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp)]
    simp only [List.length_append, AtomSep.Pure.leBytes128_length, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hjoin]; unfold OptProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ bs96)
  rw [pure_eq_emp ⟨hp, by simp [bs96]⟩, emp_sepConj]; exact Entails.rfl

private theorem pack_optPendingPreKey_none {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {w8 w16 w32 : BitVec 64} {w24 w28 w40 : BitVec 32}
    {pad4 : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hl4 : pad4.length = 4) :
    (ptsToU64 p .full vecNoneNicheWord ∗
     ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
     ptsToU32 (p + 24#64) .full w24 ∗ ptsToU32 (p + 28#64) .full w28 ∗
     ptsToU64 (p + 32#64) .full w32 ∗ ptsToU32 (p + 40#64) .full w40 ∗
     ptsTo (p + 44#64) .full pad4) ⊢
    OptPendingPreKeyOwn block p .full none := by
  let bs40 := (((((leBytes64 w8 ++ leBytes64 w16) ++ leBytes32 w24) ++
    leBytes32 w28) ++ leBytes64 w32) ++ leBytes32 w40) ++ pad4
  have hjoin :
      (ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
       ptsToU32 (p + 24#64) .full w24 ∗ ptsToU32 (p + 28#64) .full w28 ∗
       ptsToU64 (p + 32#64) .full w32 ∗ ptsToU32 (p + 40#64) .full w40 ∗
       ptsTo (p + 44#64) .full pad4) =
      ptsTo (p + 8#64) .full bs40 := by
    dsimp only [ptsToU64, ptsToU32, bs40]
    rw [ptsTo_append (addr := p + 8#64) (by simp [hl4]),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp)]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length,
      AtomSep.Pure.leBytes32_length, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hjoin]; unfold OptPendingPreKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ bs40)
  rw [pure_eq_emp ⟨hp, by simp [bs40, hl4]⟩, emp_sepConj]; exact Entails.rfl

private theorem pack_optPendingKyber_none {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {w8 w16 : BitVec 64} {w24 : BitVec 32}
    {pad4 : List (BitVec 8)} (hp : p.toNat + 32 ≤ 2 ^ 64) (hl4 : pad4.length = 4) :
    (ptsToU64 p .full vecNoneNicheWord ∗
     ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
     ptsToU32 (p + 24#64) .full w24 ∗ ptsTo (p + 28#64) .full pad4) ⊢
    OptPendingKyberOwn block p .full none := by
  let bs24 := ((leBytes64 w8 ++ leBytes64 w16) ++ leBytes32 w24) ++ pad4
  have hjoin :
      (ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
       ptsToU32 (p + 24#64) .full w24 ∗ ptsTo (p + 28#64) .full pad4) =
      ptsTo (p + 8#64) .full bs24 := by
    dsimp only [ptsToU64, ptsToU32, bs24]
    rw [ptsTo_append (addr := p + 8#64) (by simp [hl4]),
      ptsTo_append (addr := p + 8#64) (by simp),
      ptsTo_append (addr := p + 8#64) (by simp)]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length,
      AtomSep.Pure.leBytes32_length, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hjoin]; unfold OptPendingKyberOwn
  refine Entails.trans ?_ (sepExists_intro _ bs24)
  rw [pure_eq_emp ⟨hp, by simp [bs24, hl4]⟩, emp_sepConj]; exact Entails.rfl

/-- Pool-backed `AbiSpec` for `Cli.handshakeChainCloneAtom` charging
`SMALL_POOL_ENTRY_* + amortizedProtoChainClone*`. -/
def bug33ChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoChainCloneBounded ch ∧
      SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys ch ≤ physAvail ∧
      SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots ch ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗
    ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys ch)
      (slotsAvail - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots ch)

#derive_abi_frames bug33ChainCloneSpec

attribute [local simp] bug33ChainCloneSpec_frameX16 bug33ChainCloneSpec_frameX30

private theorem bug33_vec_clone_budget (n1 n2 n3 n4 n5 : Nat)
    (h1 : n1 ≤ 4096) (h2 : n2 ≤ 4096) (h3 : n3 ≤ 4096)
    (h4 : n4 ≤ 4096) (h5 : n5 ≤ 262144) :
    mallocPhysCost n1 + mallocPhysCost n2 + mallocPhysCost n3 +
      mallocPhysCost n4 + mallocPhysCost n5 ≤ 6000000 ∧
    mallocSlotsCost n1 + mallocSlotsCost n2 + mallocSlotsCost n3 +
      mallocSlotsCost n4 + mallocSlotsCost n5 ≤ 320 := by
  have _ := mallocPhysCost_le_linear n1; have _ := mallocPhysCost_le_linear n2
  have _ := mallocPhysCost_le_linear n3; have _ := mallocPhysCost_le_linear n4
  have _ := mallocPhysCost_le_linear n5
  have _ := mallocSlotsCost_le_const n1; have _ := mallocSlotsCost_le_const n2
  have _ := mallocSlotsCost_le_const n3; have _ := mallocSlotsCost_le_const n4
  have _ := mallocSlotsCost_le_const n5
  omega

private theorem bug33_chain_clone_budget (sc : ProtoChainData)
    (h1 : sc.senderRatchetKey.length ≤ 64)
    (h2 : sc.senderRatchetKeyPrivate.length ≤ 64)
    (h3 : ∀ ck, sc.chainKey = some ck → ck.key.length ≤ 64)
    (h4 : sc.messageKeys = []) :
    ProtoChainCloneBounded sc ∧
    SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ 4000000 ∧
    SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ 320 := by
  have hmax : ∀ n, n ≤ 64 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  have hp1 := mallocPhysCost_le_linear sc.senderRatchetKey.length
  have hp2 := mallocPhysCost_le_linear sc.senderRatchetKeyPrivate.length
  have hs1 := mallocSlotsCost_le_const sc.senderRatchetKey.length
  have hs2 := mallocSlotsCost_le_const sc.senderRatchetKeyPrivate.length
  have hEP : SMALL_POOL_ENTRY_PHYS = 295168 := rfl
  have hES : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
  refine ⟨⟨hmax _ h1, hmax _ h2,
    by cases hck : sc.chainKey with
       | none => trivial
       | some ck => exact hmax _ (h3 ck hck),
    by rw [h4]; decide,
    fun mk hmk => by rw [h4] at hmk; cases hmk⟩, ?_, ?_⟩
  · unfold amortizedProtoChainClonePhys
      LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyClonePhysCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkClonePhys
    rw [h4, hEP]
    cases hck : sc.chainKey with
    | none => simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
    | some ck =>
      have hk := h3 ck hck
      have hpk := mallocPhysCost_le_linear ck.key.length
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost]
      simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
  · unfold amortizedProtoChainCloneSlots
      LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyCloneSlotsCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkCloneSlots
    rw [h4, hES]
    cases hck : sc.chainKey with
    | none => simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
    | some ck =>
      have hk := h3 ck hck
      have hsk := mallocSlotsCost_le_const ck.key.length
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost]
      simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega

private theorem bug33_vecU8_peek_word0 {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {bs : List (BitVec 8)} :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ w0 : BitVec 64,
        ⌜(w0 + 1#64 == 0#64) = false⌝ ∗
        ptsToU64 p .full w0 ∗
        (ptsToU64 p .full w0 -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun h => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine pure_sepConj_intro_left (ofNat64_add_one_ne_zero h.2.2.1) ?_
  refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine Entails.trans ?_ (pure_sepConj_intro_left h Entails.rfl)
  sep_perm

private theorem bug33_protoChain_peek_word0 {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {sc : ProtoChainData} :
    ProtoChainOwn block p .full sc ⊢
      ∃ₛ w0 : BitVec 64,
        ⌜(w0 + 1#64 == 0#64) = false⌝ ∗
        ptsToU64 p .full w0 ∗
        (ptsToU64 p .full w0 -∗ ProtoChainOwn block p .full sc) := by
  unfold ProtoChainOwn
  refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (sepConj_mono_left _ bug33_vecU8_peek_word0) ?_
  rw [sepConj_comm, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun w0 => ?_
  refine Entails.trans ?_ (sepExists_intro _ w0)
  rw [sepConj_comm, sepConj_assoc]
  refine pure_sepConj_elim_left fun hne => ?_
  refine pure_sepConj_intro_left hne ?_
  rw [sepConj_assoc]
  refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  refine pure_sepConj_intro_left hp ?_
  refine Entails.trans (by sep_perm)
    (sepConj_mono_left _ (sepImp_mp_swap (ptsToU64 p .full w0)
      (RustVecU8Own block p .full sc.senderRatchetKey)))

private theorem bug33_split_ptsTo_104 (p : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 16) ∗
       ptsTo (p + 24#64) .full ((bs.drop 24).take 16) ∗
       ptsTo (p + 40#64) .full ((bs.drop 40).take 16) ∗
       ptsTo (p + 56#64) .full ((bs.drop 56).take 16) ∗
       ptsTo (p + 72#64) .full ((bs.drop 72).take 16) ∗
       ptsTo (p + 88#64) .full ((bs.drop 88).take 16)) := by
  have h1 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have h2 : bs.drop 8 = (bs.drop 8).take 16 ++ bs.drop 24 := by
    rw [show (24 : Nat) = 8 + 16 from rfl, ← List.drop_drop]
    exact (List.take_append_drop 16 (bs.drop 8)).symm
  have h3 : bs.drop 24 = (bs.drop 24).take 16 ++ bs.drop 40 := by
    rw [show (40 : Nat) = 24 + 16 from rfl, ← List.drop_drop]
    exact (List.take_append_drop 16 (bs.drop 24)).symm
  have h4 : bs.drop 40 = (bs.drop 40).take 16 ++ bs.drop 56 := by
    rw [show (56 : Nat) = 40 + 16 from rfl, ← List.drop_drop]
    exact (List.take_append_drop 16 (bs.drop 40)).symm
  have h5 : bs.drop 56 = (bs.drop 56).take 16 ++ bs.drop 72 := by
    rw [show (72 : Nat) = 56 + 16 from rfl, ← List.drop_drop]
    exact (List.take_append_drop 16 (bs.drop 56)).symm
  have h6 : bs.drop 72 = (bs.drop 72).take 16 ++ bs.drop 88 := by
    rw [show (88 : Nat) = 72 + 16 from rfl, ← List.drop_drop]
    exact (List.take_append_drop 16 (bs.drop 72)).symm
  have h7 : bs.drop 88 = (bs.drop 88).take 16 := by
    rw [List.take_of_length_le (by simp [hl])]
  conv_lhs => rw [h1, h2, h3, h4, h5, h6, h7]
  rw [ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl]),
    ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl]),
    ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl])]
  simp only [List.length_take, List.length_drop, hl,
    show min 8 104 = 8 from rfl, show min 16 (104 - 8) = 16 from rfl,
    show min 16 (104 - 24) = 16 from rfl, show min 16 (104 - 40) = 16 from rfl,
    show min 16 (104 - 56) = 16 from rfl, show min 16 (104 - 72) = 16 from rfl,
    BitVec.add_assoc, BitVec.reduceAdd]

private theorem bug33_split_ptsTo_104_words {bs : List (BitVec 8)}
    (hl : bs.length = 104) :
    ∃ (w0 : BitVec 64) (q1 q2 q3 q4 q5 q6 : BitVec 128),
      ∀ p : BitVec 64,
        ptsTo p .full bs =
          (ptsToU64 p .full w0 ∗
           ptsToU128 (p + 8#64) .full q1 ∗
           ptsToU128 (p + 24#64) .full q2 ∗
           ptsToU128 (p + 40#64) .full q3 ∗
           ptsToU128 (p + 56#64) .full q4 ∗
           ptsToU128 (p + 72#64) .full q5 ∗
           ptsToU128 (p + 88#64) .full q6) := by
  refine ⟨word64OfBytesLE (bs.take 8) 0,
    word128OfBytesLE ((bs.drop 8).take 16) 0,
    word128OfBytesLE ((bs.drop 24).take 16) 0,
    word128OfBytesLE ((bs.drop 40).take 16) 0,
    word128OfBytesLE ((bs.drop 56).take 16) 0,
    word128OfBytesLE ((bs.drop 72).take 16) 0,
    word128OfBytesLE ((bs.drop 88).take 16) 0, fun p => ?_⟩
  dsimp only [ptsToU64, ptsToU128]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl])]
  simp only [List.drop_zero, List.take_take, show min 8 8 = 8 from rfl,
    show min 16 16 = 16 from rfl]
  exact bug33_split_ptsTo_104 p hl
/-- Pure preconditions on fresh Bob `bobSd` needed by `Bug33`'s straight-line
Stage B `SessionStructure::clone` (`+0x15b0 -> +0x1b70`). -/
def Bug33FreshBobSd (sd : ProtoSessionData) (msgVer : BitVec 8) : Prop :=
  (∃ sc, sd.senderChain = some sc ∧
    sc.senderRatchetKey.length ≤ 64 ∧ sc.senderRatchetKeyPrivate.length ≤ 64 ∧
    (∀ ck, sc.chainKey = some ck → ck.key.length ≤ 64) ∧ sc.messageKeys = []) ∧
  sd.receiverChains = [] ∧
  sd.pendingPreKey = none ∧ sd.pendingKyberPreKey = none ∧
  1 ≤ sd.localIdentityPublic.length ∧ sd.localIdentityPublic.length ≤ 4096 ∧
  1 ≤ sd.remoteIdentityPublic.length ∧ sd.remoteIdentityPublic.length ≤ 4096 ∧
  1 ≤ sd.rootKey.length ∧ sd.rootKey.length ≤ 4096 ∧
  1 ≤ sd.aliceBaseKey.length ∧ sd.aliceBaseKey.length ≤ 4096 ∧
  1 ≤ sd.pqRatchetState.length ∧ sd.pqRatchetState.length ≤ 262144 ∧
  (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
    msgVer.zeroExtend 32

/-- Stack state left live between `bug33_stageb_clone_15b0` (`+0x1b70`) and
`bug33_stageb_try_decrypt_1b70`. -/
def Bug33PostCloneStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF : BitVec 64) (a : MdpFrontArgs)
    (pm : PreKeySignalMessage) (bobSd : ProtoSessionData) : SepProp :=
  ptsToUninit spF 0x68 ∗
  ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (spF + 0x80#64) 0x18 ∗
  ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0xa0#64) 0x10 ∗
  ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
  ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xc4#64) 4 ∗
  ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xd0#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0xd8#64) 0x2b8 ∗
  ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0x398#64) 4 ∗
  ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
  ptsToUninit (spF + 0x39d#64) 3 ∗
  ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
  ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
  ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
  ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
  ptsToUninit (spF + 0x3d0#64) 0x6b0 ∗
  SessionStructureOwn m.Block (spF + 0xa80#64) .full bobSd ∗
  ptsToUninit (spF + 0xbd8#64) 0x88

/-! ## 2. Stage B Part 1: Fresh Bob `SessionStructure::clone` (`+0x15b0 -> +0x1b70`) -/

private theorem bug33_split_uninit_a80 (spF : BitVec 64) :
    ptsToUninit (spF + 0xa80#64) 344 =
      (ptsToUninit (spF + 0xa80#64) 8 ∗ ptsToUninit (spF + 0xa88#64) 8 ∗
       ptsToUninit (spF + 0xa90#64) 8 ∗ ptsToUninit (spF + 0xa98#64) 8 ∗
       ptsToUninit (spF + 0xaa0#64) 8 ∗ ptsToUninit (spF + 0xaa8#64) 8 ∗
       ptsToUninit (spF + 0xab0#64) 8 ∗ ptsToUninit (spF + 0xab8#64) 8 ∗
       ptsToUninit (spF + 0xac0#64) 8 ∗ ptsToUninit (spF + 0xac8#64) 8 ∗
       ptsToUninit (spF + 0xad0#64) 8 ∗ ptsToUninit (spF + 0xad8#64) 8 ∗
       ptsToUninit (spF + 0xae0#64) 8 ∗ ptsToUninit (spF + 0xae8#64) 8 ∗
       ptsToUninit (spF + 0xaf0#64) 8 ∗ ptsToUninit (spF + 0xaf8#64) 8 ∗
       ptsToUninit (spF + 0xb00#64) 8 ∗ ptsToUninit (spF + 0xb08#64) 8 ∗
       ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 16 ∗
       ptsToUninit (spF + 0xb28#64) 16 ∗ ptsToUninit (spF + 0xb38#64) 16 ∗
       ptsToUninit (spF + 0xb48#64) 16 ∗ ptsToUninit (spF + 0xb58#64) 16 ∗
       ptsToUninit (spF + 0xb68#64) 16 ∗ ptsToUninit (spF + 0xb78#64) 8 ∗
       ptsToUninit (spF + 0xb80#64) 8 ∗ ptsToUninit (spF + 0xb88#64) 8 ∗
       ptsToUninit (spF + 0xb90#64) 4 ∗ ptsToUninit (spF + 0xb94#64) 4 ∗
       ptsToUninit (spF + 0xb98#64) 8 ∗ ptsToUninit (spF + 0xba0#64) 4 ∗
       ptsToUninit (spF + 0xba4#64) 4 ∗ ptsToUninit (spF + 0xba8#64) 8 ∗
       ptsToUninit (spF + 0xbb0#64) 8 ∗ ptsToUninit (spF + 0xbb8#64) 8 ∗
       ptsToUninit (spF + 0xbc0#64) 4 ∗ ptsToUninit (spF + 0xbc4#64) 4 ∗
       ptsToUninit (spF + 0xbc8#64) 4 ∗ ptsToUninit (spF + 0xbcc#64) 4 ∗
       ptsToUninit (spF + 0xbd0#64) 8) := by
  have add_eq (a b c : BitVec 64) (h : a + b = c) : (spF + a) + b = spF + c := by
    rw [BitVec.add_assoc, h]
  rw [split_uninit (spF + 0xa80#64) 8 336 344, add_eq _ _ 0xa88#64 rfl,
    split_uninit (spF + 0xa88#64) 8 328 336, add_eq _ _ 0xa90#64 rfl,
    split_uninit (spF + 0xa90#64) 8 320 328, add_eq _ _ 0xa98#64 rfl,
    split_uninit (spF + 0xa98#64) 8 312 320, add_eq _ _ 0xaa0#64 rfl,
    split_uninit (spF + 0xaa0#64) 8 304 312, add_eq _ _ 0xaa8#64 rfl,
    split_uninit (spF + 0xaa8#64) 8 296 304, add_eq _ _ 0xab0#64 rfl,
    split_uninit (spF + 0xab0#64) 8 288 296, add_eq _ _ 0xab8#64 rfl,
    split_uninit (spF + 0xab8#64) 8 280 288, add_eq _ _ 0xac0#64 rfl,
    split_uninit (spF + 0xac0#64) 8 272 280, add_eq _ _ 0xac8#64 rfl,
    split_uninit (spF + 0xac8#64) 8 264 272, add_eq _ _ 0xad0#64 rfl,
    split_uninit (spF + 0xad0#64) 8 256 264, add_eq _ _ 0xad8#64 rfl,
    split_uninit (spF + 0xad8#64) 8 248 256, add_eq _ _ 0xae0#64 rfl,
    split_uninit (spF + 0xae0#64) 8 240 248, add_eq _ _ 0xae8#64 rfl,
    split_uninit (spF + 0xae8#64) 8 232 240, add_eq _ _ 0xaf0#64 rfl,
    split_uninit (spF + 0xaf0#64) 8 224 232, add_eq _ _ 0xaf8#64 rfl,
    split_uninit (spF + 0xaf8#64) 8 216 224, add_eq _ _ 0xb00#64 rfl,
    split_uninit (spF + 0xb00#64) 8 208 216, add_eq _ _ 0xb08#64 rfl,
    split_uninit (spF + 0xb08#64) 8 200 208, add_eq _ _ 0xb10#64 rfl,
    split_uninit (spF + 0xb10#64) 8 192 200, add_eq _ _ 0xb18#64 rfl,
    split_uninit (spF + 0xb18#64) 16 176 192, add_eq _ _ 0xb28#64 rfl,
    split_uninit (spF + 0xb28#64) 16 160 176, add_eq _ _ 0xb38#64 rfl,
    split_uninit (spF + 0xb38#64) 16 144 160, add_eq _ _ 0xb48#64 rfl,
    split_uninit (spF + 0xb48#64) 16 128 144, add_eq _ _ 0xb58#64 rfl,
    split_uninit (spF + 0xb58#64) 16 112 128, add_eq _ _ 0xb68#64 rfl,
    split_uninit (spF + 0xb68#64) 16 96 112, add_eq _ _ 0xb78#64 rfl,
    split_uninit (spF + 0xb78#64) 8 88 96, add_eq _ _ 0xb80#64 rfl,
    split_uninit (spF + 0xb80#64) 8 80 88, add_eq _ _ 0xb88#64 rfl,
    split_uninit (spF + 0xb88#64) 8 72 80, add_eq _ _ 0xb90#64 rfl,
    split_uninit (spF + 0xb90#64) 4 68 72, add_eq _ _ 0xb94#64 rfl,
    split_uninit (spF + 0xb94#64) 4 64 68, add_eq _ _ 0xb98#64 rfl,
    split_uninit (spF + 0xb98#64) 8 56 64, add_eq _ _ 0xba0#64 rfl,
    split_uninit (spF + 0xba0#64) 4 52 56, add_eq _ _ 0xba4#64 rfl,
    split_uninit (spF + 0xba4#64) 4 48 52, add_eq _ _ 0xba8#64 rfl,
    split_uninit (spF + 0xba8#64) 8 40 48, add_eq _ _ 0xbb0#64 rfl,
    split_uninit (spF + 0xbb0#64) 8 32 40, add_eq _ _ 0xbb8#64 rfl,
    split_uninit (spF + 0xbb8#64) 8 24 32, add_eq _ _ 0xbc0#64 rfl,
    split_uninit (spF + 0xbc0#64) 4 20 24, add_eq _ _ 0xbc4#64 rfl,
    split_uninit (spF + 0xbc4#64) 4 16 20, add_eq _ _ 0xbc8#64 rfl,
    split_uninit (spF + 0xbc8#64) 4 12 16, add_eq _ _ 0xbcc#64 rfl,
    split_uninit (spF + 0xbcc#64) 4 8 12, add_eq _ _ 0xbd0#64 rfl]

private theorem ver_check_contra (sv : BitVec 32) (mv : BitVec 8)
    (heq : (if sv == 0#32 then 2#32 else sv) = mv.zeroExtend 32)
    (hne : (BitVec.truncate 32
      (if (sv == BitVec.truncate 32 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)
       else BitVec.zeroExtend 64 sv) != BitVec.zeroExtend 32 mv) = true) : False := by
  have htz (x : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
    apply BitVec.eq_of_toNat_eq; simp
  by_cases h0 : (sv == 0#32) = true
  · simp only [h0, ↓reduceIte] at heq
    rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, h0] at hne
    simp only [↓reduceIte, show BitVec.truncate 32 2#64 = 2#32 from rfl, htz,
      heq] at hne
    simp at hne
  · have h0f : (sv == 0#32) = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at heq
    rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, h0f] at hne
    simp only [Bool.false_eq_true, ↓reduceIte, htz, heq] at hne
    simp at hne

private theorem pack_rustVecU8_orig {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {c : Nat} {bs : List (BitVec 8)}
    (hh : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ c) (h63 : c < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + c ≤ 2 ^ 64) (hcnz : c ≠ 0) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 c) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c - bs.length) ∗
     block bufPtr c) ⊢
      RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ c)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hh, hle, h63, hne, hbnd⟩, emp_sepConj]
  simp only [hcnz, ↓reduceIte]
  exact Entails.rfl

private theorem pack_vecProtoChain_nil_orig {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {c : Nat}
    (hh : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hle : ([] : List LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData).length ≤ c)
    (h63 : c < 2 ^ 63) (h104 : 104 * c < 2 ^ 63) (hne : bufPtr ≠ 0#64)
    (hal : bufPtr.toNat % 8 = 0) (hbnd : bufPtr.toNat + 104 * c ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 c) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗
     (if c = 0 then emp else
       LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block bufPtr .full [] ∗
       ptsToUninit (bufPtr + 0#64) (104 * (c - 0)) ∗ block bufPtr (104 * c))) ⊢
      VecProtoChainOwn block hdrPtr .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ c)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hh, hle, h63, h104, hne, hal, hbnd⟩, emp_sepConj]
  simp only [List.length_nil, Nat.mul_zero, ↓reduceIte]
  exact Entails.rfl

private theorem pack_optProtoChain_none_orig {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {t96 : List (BitVec 8)}
    (hb : p.toNat + 104 ≤ 2 ^ 64) (hl : t96.length = 96) :
    (ptsToU64 p .full (-1#64) ∗ ptsTo (p + 8#64) .full t96) ⊢
      OptProtoChainOwn block p .full none := by
  unfold OptProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ t96)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

private theorem pack_optPendingPreKey_none_orig {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {t40 : List (BitVec 8)}
    (hb : p.toNat + 48 ≤ 2 ^ 64) (hl : t40.length = 40) :
    (ptsToU64 p .full (-1#64) ∗ ptsTo (p + 8#64) .full t40) ⊢
      OptPendingPreKeyOwn block p .full none := by
  unfold OptPendingPreKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ t40)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

private theorem reaches_forget_ptsTo_len' {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)}
    (n : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr n hlen hperm hk

private theorem pack_optPendingKyber_none_orig {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {t24 : List (BitVec 8)}
    (hb : p.toNat + 32 ≤ 2 ^ 64) (hl : t24.length = 24) :
    (ptsToU64 p .full (-1#64) ∗ ptsTo (p + 8#64) .full t24) ⊢
      OptPendingKyberOwn block p .full none := by
  unfold OptPendingKyberOwn
  refine Entails.trans ?_ (sepExists_intro _ t24)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

set_option maxHeartbeats 4000000 in
theorem bug33_stageb_clone_15b0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 rB : MachineRegs} {rem paB saB : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {bobSd : ProtoSessionData}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hchain : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
      AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
        (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
          m.mallocStackNeed))
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hpaB : 10000000 ≤ paB) (hsaB : 640 ≤ saB)
    (hfresh : Bug33FreshBobSd bobSd pm.message.messageVersion)
    (hspB : rB.sp = rb0.sp - 0xcd0#64) (hx19 : rB.x19 = a.futPtr)
    (hx21 : rB.x21 = a.remoteAddrPtr) (hx25 : rB.x25 = a.ctPtr + 0xc8#64)
    (hx27 : rB.x27 = a.pollSretPtr) (hx29 : rB.x29 = rb0.sp - 0x60#64)
    (hsimdB : SimdV10To15Eq rb0 rB)
    (hk : ∀ paC saC (rC : MachineRegs),
      paB - 10000000 ≤ paC → saB - 640 ≤ saC →
      rC.sp = rb0.sp - 0xcd0#64 → rC.x19 = a.futPtr →
      rC.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rC →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b70#64)
        (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
         ptsToU64 (a.futPtr + 0x298#64) .full
           (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
         ptsToU32 (a.futPtr + 0x2a0#64) .full pm.signedPreKeyId ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         Bug33PostCloneStack m spF a pm bobSd ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paC saC ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15b0#64)
      (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 8 ∗
       ptsToU64 (a.futPtr + 0x258#64) .full
         (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       ptsToU32 (a.futPtr + 0x260#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x264#64) 0x40 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToUninit spF 0xb8 ∗ ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xc0#64) 0xba0 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paB saB ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  rcases hfresh with ⟨⟨sc, hsc_s, hsc1, hsc2, hsc3, hsc4⟩, hrc_n, hppk_n, hpkp_n,
    h1_lo, h1_hi, h2_lo, h2_hi, h3_lo, h3_hi, h4_lo, h4_hi, h5_lo, h5_hi, hver_eq⟩
  have ⟨hsc_bnd, hsc_p, hsc_s_cost⟩ :=
    bug33_chain_clone_budget sc hsc1 hsc2 hsc3 hsc4
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have ⟨hbudP, hbudS⟩ := bug33_vec_clone_budget
    bobSd.localIdentityPublic.length bobSd.remoteIdentityPublic.length
    bobSd.rootKey.length bobSd.aliceBaseKey.length bobSd.pqRatchetState.length
    h1_hi h2_hi h3_hi h4_hi h5_hi
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  -- Split stack scratch areas for 0x15b0..0x1b6c
  have hsp_lo : ptsToUninit spF 0xb8 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 16 ∗
       ptsToUninit (spF + 0x18#64) 4 ∗ ptsToUninit (spF + 0x1c#64) 4 ∗
       ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x28#64) 4 ∗
       ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
       ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 8 ∗
       ptsToUninit (spF + 0x48#64) 8 ∗ ptsToUninit (spF + 0x50#64) 4 ∗
       ptsToUninit (spF + 0x54#64) 4 ∗ ptsToUninit (spF + 0x58#64) 8 ∗
       ptsToUninit (spF + 0x60#64) 4 ∗ ptsToUninit (spF + 0x64#64) 4 ∗
       ptsToUninit (spF + 0x68#64) 16 ∗ ptsToUninit (spF + 0x78#64) 8 ∗
       ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
       ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
       ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToUninit (spF + 0xb0#64) 8) := by
    rw [split_uninit spF 8 0xb0 0xb8,
      split_uninit (spF + 8#64) 16 0xa0 0xb0,
      show (spF + 8#64) + 16#64 = spF + 0x18#64 by bv_omega,
      split_uninit (spF + 0x18#64) 4 0x9c 0xa0,
      show (spF + 0x18#64) + 4#64 = spF + 0x1c#64 by bv_omega,
      split_uninit (spF + 0x1c#64) 4 0x98 0x9c,
      show (spF + 0x1c#64) + 4#64 = spF + 0x20#64 by bv_omega,
      split_uninit (spF + 0x20#64) 8 0x90 0x98,
      show (spF + 0x20#64) + 8#64 = spF + 0x28#64 by bv_omega,
      split_uninit (spF + 0x28#64) 4 0x8c 0x90,
      show (spF + 0x28#64) + 4#64 = spF + 0x2c#64 by bv_omega,
      split_uninit (spF + 0x2c#64) 4 0x88 0x8c,
      show (spF + 0x2c#64) + 4#64 = spF + 0x30#64 by bv_omega,
      split_uninit (spF + 0x30#64) 8 0x80 0x88,
      show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by bv_omega,
      split_uninit (spF + 0x38#64) 8 0x78 0x80,
      show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by bv_omega,
      split_uninit (spF + 0x40#64) 8 0x70 0x78,
      show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by bv_omega,
      split_uninit (spF + 0x48#64) 8 0x68 0x70,
      show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by bv_omega,
      split_uninit (spF + 0x50#64) 4 0x64 0x68,
      show (spF + 0x50#64) + 4#64 = spF + 0x54#64 by bv_omega,
      split_uninit (spF + 0x54#64) 4 0x60 0x64,
      show (spF + 0x54#64) + 4#64 = spF + 0x58#64 by bv_omega,
      split_uninit (spF + 0x58#64) 8 0x58 0x60,
      show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by bv_omega,
      split_uninit (spF + 0x60#64) 4 0x54 0x58,
      show (spF + 0x60#64) + 4#64 = spF + 0x64#64 by bv_omega,
      split_uninit (spF + 0x64#64) 4 0x50 0x54,
      show (spF + 0x64#64) + 4#64 = spF + 0x68#64 by bv_omega,
      split_uninit (spF + 0x68#64) 16 0x40 0x50,
      show (spF + 0x68#64) + 16#64 = spF + 0x78#64 by bv_omega,
      split_uninit (spF + 0x78#64) 8 0x38 0x40,
      show (spF + 0x78#64) + 8#64 = spF + 0x80#64 by bv_omega,
      split_uninit (spF + 0x80#64) 8 0x30 0x38,
      show (spF + 0x80#64) + 8#64 = spF + 0x88#64 by bv_omega,
      split_uninit (spF + 0x88#64) 16 0x20 0x30,
      show (spF + 0x88#64) + 16#64 = spF + 0x98#64 by bv_omega,
      split_uninit (spF + 0x98#64) 8 0x18 0x20,
      show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
      split_uninit (spF + 0xa0#64) 8 0x10 0x18,
      show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega,
      split_uninit (spF + 0xa8#64) 8 8 0x10,
      show (spF + 0xa8#64) + 8#64 = spF + 0xb0#64 by bv_omega]
  have hsp_hi : ptsToUninit (spF + 0xc0#64) 0xba0 =
      (ptsToUninit (spF + 0xc0#64) 4 ∗ ptsToUninit (spF + 0xc4#64) 4 ∗
       ptsToUninit (spF + 0xc8#64) 16 ∗ ptsToUninit (spF + 0xd8#64) 8 ∗
       ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 0x2a8 ∗
       ptsToUninit (spF + 0x390#64) 8 ∗ ptsToUninit (spF + 0x398#64) 4 ∗
       ptsToUninit (spF + 0x39c#64) 1 ∗ ptsToUninit (spF + 0x39d#64) 3 ∗
       ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 8 ∗
       ptsToUninit (spF + 0x3b0#64) 8 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗
       ptsToUninit (spF + 0x3c0#64) 8 ∗ ptsToUninit (spF + 0x3c8#64) 8 ∗
       ptsToUninit (spF + 0x3d0#64) 0x550 ∗
       ptsToUninit (spF + 0x920#64) 32 ∗ ptsToUninit (spF + 0x940#64) 32 ∗
       ptsToUninit (spF + 0x960#64) 32 ∗ ptsToUninit (spF + 0x980#64) 0x100 ∗
       ptsToUninit (spF + 0xa80#64) 344 ∗ ptsToUninit (spF + 0xbd8#64) 0x88) := by
    rw [split_uninit (spF + 0xc0#64) 4 0xb9c 0xba0,
      show (spF + 0xc0#64) + 4#64 = spF + 0xc4#64 by bv_omega,
      split_uninit (spF + 0xc4#64) 4 0xb98 0xb9c,
      show (spF + 0xc4#64) + 4#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 16 0xb88 0xb98,
      show (spF + 0xc8#64) + 16#64 = spF + 0xd8#64 by bv_omega,
      split_uninit (spF + 0xd8#64) 8 0xb80 0xb88,
      show (spF + 0xd8#64) + 8#64 = spF + 0xe0#64 by bv_omega,
      split_uninit (spF + 0xe0#64) 8 0xb78 0xb80,
      show (spF + 0xe0#64) + 8#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 0x2a8 0x8d0 0xb78,
      show (spF + 0xe8#64) + 0x2a8#64 = spF + 0x390#64 by bv_omega,
      split_uninit (spF + 0x390#64) 8 0x8c8 0x8d0,
      show (spF + 0x390#64) + 8#64 = spF + 0x398#64 by bv_omega,
      split_uninit (spF + 0x398#64) 4 0x8c4 0x8c8,
      show (spF + 0x398#64) + 4#64 = spF + 0x39c#64 by bv_omega,
      split_uninit (spF + 0x39c#64) 1 0x8c3 0x8c4,
      show (spF + 0x39c#64) + 1#64 = spF + 0x39d#64 by bv_omega,
      split_uninit (spF + 0x39d#64) 3 0x8c0 0x8c3,
      show (spF + 0x39d#64) + 3#64 = spF + 0x3a0#64 by bv_omega,
      split_uninit (spF + 0x3a0#64) 8 0x8b8 0x8c0,
      show (spF + 0x3a0#64) + 8#64 = spF + 0x3a8#64 by bv_omega,
      split_uninit (spF + 0x3a8#64) 8 0x8b0 0x8b8,
      show (spF + 0x3a8#64) + 8#64 = spF + 0x3b0#64 by bv_omega,
      split_uninit (spF + 0x3b0#64) 8 0x8a8 0x8b0,
      show (spF + 0x3b0#64) + 8#64 = spF + 0x3b8#64 by bv_omega,
      split_uninit (spF + 0x3b8#64) 8 0x8a0 0x8a8,
      show (spF + 0x3b8#64) + 8#64 = spF + 0x3c0#64 by bv_omega,
      split_uninit (spF + 0x3c0#64) 8 0x898 0x8a0,
      show (spF + 0x3c0#64) + 8#64 = spF + 0x3c8#64 by bv_omega,
      split_uninit (spF + 0x3c8#64) 8 0x890 0x898,
      show (spF + 0x3c8#64) + 8#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 0x550 0x340 0x890,
      show (spF + 0x3d0#64) + 0x550#64 = spF + 0x920#64 by bv_omega,
      split_uninit (spF + 0x920#64) 32 0x320 0x340,
      show (spF + 0x920#64) + 32#64 = spF + 0x940#64 by bv_omega,
      split_uninit (spF + 0x940#64) 32 0x300 0x320,
      show (spF + 0x940#64) + 32#64 = spF + 0x960#64 by bv_omega,
      split_uninit (spF + 0x960#64) 32 0x2e0 0x300,
      show (spF + 0x960#64) + 32#64 = spF + 0x980#64 by bv_omega,
      split_uninit (spF + 0x980#64) 0x100 0x1e0 0x2e0,
      show (spF + 0x980#64) + 0x100#64 = spF + 0xa80#64 by bv_omega,
      split_uninit (spF + 0xa80#64) 344 0x88 0x1e0,
      show (spF + 0xa80#64) + 344#64 = spF + 0xbd8#64 by bv_omega]
  have h264_sp : ptsToUninit (a.futPtr + 0x264#64) 0x40 =
      (ptsToUninit (a.futPtr + 0x264#64) 0x34 ∗
       ptsToUninit (a.futPtr + 0x298#64) 8 ∗
       ptsToUninit (a.futPtr + 0x2a0#64) 4) := by
    rw [split_uninit (a.futPtr + 0x264#64) 0x34 12 0x40,
      show (a.futPtr + 0x264#64) + 0x34#64 = a.futPtr + 0x298#64 by bv_omega,
      split_uninit (a.futPtr + 0x298#64) 8 4 12,
      show (a.futPtr + 0x298#64) + 8#64 = a.futPtr + 0x2a0#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hsp_hi]
  sep_rw [Entails.of_eq h264_sp]
  -- Unpack SessionRecordRawOwn + bobSd + PreKeySignalMessageOwn
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨hrec_bnd, hss_bnd⟩
  rw [hsc_s, hrc_n, hppk_n, hpkp_n]
  dsimp only [RustVecU8Own, VecProtoChainOwn, OptProtoChainOwn,
    OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨c1, b1, c2, b2, c3, b3, cRc, bRc, c4, b4, c5, b5,
    ppkT40, pkpT24,
    hb1_h, h1_le, h1_63, hb1_ne, hb1_bnd,
    hb2_h, h2_le, h2_63, hb2_ne, hb2_bnd,
    hb3_h, h3_le, h3_63, hb3_ne, hb3_bnd,
    hbRc_h, hRc_le, hRc_63, hRc_104, hbRc_ne, hbRc_al, hbRc_bnd,
    hb4_h, h4_le, h4_63, hb4_ne, hb4_bnd,
    hb5_h, h5_le, h5_63, hb5_ne, hb5_bnd,
    hppk_bnd, hppk_40, hpkp_bnd, hpkp_24⟩
  have hc1_nz : c1 ≠ 0 := by omega
  have hc2_nz : c2 ≠ 0 := by omega
  have hc3_nz : c3 ≠ 0 := by omega
  have hc4_nz : c4 ≠ 0 := by omega
  have hc5_nz : c5 ≠ 0 := by omega
  have hlen1_mod : (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat =
      bobSd.localIdentityPublic.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen2_mod : (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat =
      bobSd.remoteIdentityPublic.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen3_mod : (BitVec.ofNat 64 bobSd.rootKey.length).toNat =
      bobSd.rootKey.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen4_mod : (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat =
      bobSd.aliceBaseKey.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen5_mod : (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat =
      bobSd.pqRatchetState.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hc1_nz, hc2_nz, hc3_nz, hc4_nz, hc5_nz, ↓reduceIte,
    BitVec.add_assoc, BitVec.reduceAdd]
  have hreg_join := ptsToU32_regIds_eq (a.futPtr + 0x248#64) bobSd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_join
  sep_rw [Entails.of_eq hreg_join]
  dsimp only [MdpArgsBlock, PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn]
  sym_open_inv as ⟨pad7Sm, hsm_bnd, hpad7Sm⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmb_pair := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmb_pair
  sep_rw [Entails.of_eq hmb_pair]
  have ha0_pair : (ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full a.cxPtr) ⊢
      ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full a.cxPtr := Entails.rfl
  have _ := ha0_pair
  -- Step 1a: 0x15b0..0x1668 (bug33MdpWin_150c, localOff 0xa4)
  refine reaches_with_bug33Mdp bug33MdpWin_150c 0x150c 0xa4 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 hven0 => ?_
  have _ := hcode0
  have _ := hven0 bug33MdpWin_150c.id 0x138
  have _ := hven0 bug33MdpWin_150c.id 0x144
  have _ := hven0 bug33MdpWin_150c.id 0x158
  rw [regs_eq_of_fields rB
    { rB with
      sp := spF, x19 := a.futPtr, x21 := a.remoteAddrPtr,
      x25 := a.ctPtr + 0xc8#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspB) (h19 := hx19) (h21 := hx21) (h25 := hx25) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0xf4
  refine reaches_forget_u64 (spF + 0xb8#64) a.cxPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x124; sym_branch hbr_none
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero h1_63) hbr_none)
  · sym_steps to 0x130; sym_branch hbr_l1z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l1z; omega
    · sym_steps
      have hshim_rem : 0 ≤ rem := Nat.zero_le _
      have halloc_rem : m.mallocStackNeed ≤ rem := by omega
      have hmc_rem : 0 ≤ rem := Nat.zero_le _
      sym_call (liftBug33MdpSymOk bug33MdpWin_150c 0x150c (hrts.rust_no_alloc_shim_ok hrt))
      sym_bind_regs rS1; have hcsS1 := ‹CalleeSavedPreserved _ _›
      have hsimdS1 : SimdV10To15Eq rb0 rS1 :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdB) hcsS1)
      sym_steps
      have hal1_p : 1 ≤ (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ∧
          (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ paB ∧
          mallocSlotsCost (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ saB := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ⟨h1_lo, hmax _ (by omega), by decide, h1_lo, by omega, by omega⟩
      sym_call (liftBug33MdpSymOk bug33MdpWin_150c 0x150c (hrts.rust_alloc_ok m paB saB hrt hm))
      sym_bind_regs rA1; have hcsA1 := ‹CalleeSavedPreserved _ _›
      have hsimdA1 : SimdV10To15Eq rb0 rA1 :=
        simdV10To15Eq_upd (simdV10To15Eq_step hsimdS1 hcsA1)
      rw [hlen1_mod]
      refine Reaches.assert_pure
        (φ := rA1.x0 ≠ 0#64 ∧ rA1.x0.toNat % 16 = 0 ∧
          rA1.x0.toNat + bobSd.localIdentityPublic.length ≤ Arm64.USER_VA_LIMIT ∧
          rA1.x0.toNat + bobSd.localIdentityPublic.length ≤ 2 ^ 64)
        (by sep_cancel) fun ⟨ho1_ne, _, _, ho1_bnd⟩ => ?_
      sym_branch hoom1
      · exact False.elim (ho1_ne (beq_iff_eq.mp hoom1))
      · sym_steps
        have hmc1_len : bobSd.localIdentityPublic.length =
            (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hmc1_dst : rA1.x0.toNat +
            (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ 2 ^ 64 := by
          rw [← hmc1_len]; exact ho1_bnd
        have hmc1_src : b1.toNat +
            (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ 2 ^ 64 := by
          rw [← hmc1_len]; omega
        sym_call (liftBug33MdpSymOk bug33MdpWin_150c 0x150c
          (bug33_memcpy_uninit_ok .full bobSd.localIdentityPublic hpl hrt))
        sym_bind_regs rM1; have hcsM1 := ‹CalleeSavedPreserved _ _›
        have hsimdM1 : SimdV10To15Eq rb0 rM1 :=
          simdV10To15Eq_upd (simdV10To15Eq_step hsimdA1 hcsM1)
        sym_steps; sym_bind_regs r1798
        exit_mdp4_to ctx 0x1798#64
        -- Step 1b: 0x1798..0x182c (bug33MdpWin_1798)
        let pa1 := paB - mallocPhysCost bobSd.localIdentityPublic.length
        let sa1 := saB - mallocSlotsCost bobSd.localIdentityPublic.length
        refine reaches_with_bug33Mdp bug33MdpWin_1798 0x1798 0 hven hctx (by decide) rfl
          (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
        have _ := hcode1
        have _ := hven1 bug33MdpWin_1798.id 0x14
        have _ := hven1 bug33MdpWin_1798.id 0x20
        have _ := hven1 bug33MdpWin_1798.id 0x34
        have _ := hven1 bug33MdpWin_1798.id 0x54
        have _ := hven1 bug33MdpWin_1798.id 0x60
        have _ := hven1 bug33MdpWin_1798.id 0x74
        sym_steps to 0xc; sym_branch hbr_l2z
        · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l2z; omega
        · sym_steps
          sym_call (liftBug33MdpSymOk bug33MdpWin_1798 0x1798 (hrts.rust_no_alloc_shim_ok hrt))
          sym_bind_regs rS2; have hcsS2 := ‹CalleeSavedPreserved _ _›
          have hsimdS2 : SimdV10To15Eq rb0 rS2 :=
            simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdM1) hcsS2)
          sym_steps
          have hal2_p : 1 ≤ (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ∧
              (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ MAX_MALLOC_REQ ∧
              (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ pa1 ∧
              mallocSlotsCost (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ sa1 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact ⟨h2_lo, hmax _ (by omega), by decide, h2_lo, by omega, by omega⟩
          sym_call (liftBug33MdpSymOk bug33MdpWin_1798 0x1798 (hrts.rust_alloc_ok m pa1 sa1 hrt hm))
          sym_bind_regs rA2; have hcsA2 := ‹CalleeSavedPreserved _ _›
          have hsimdA2 : SimdV10To15Eq rb0 rA2 :=
            simdV10To15Eq_upd (simdV10To15Eq_step hsimdS2 hcsA2)
          rw [hlen2_mod]
          refine Reaches.assert_pure
            (φ := rA2.x0 ≠ 0#64 ∧ rA2.x0.toNat % 16 = 0 ∧
              rA2.x0.toNat + bobSd.remoteIdentityPublic.length ≤ Arm64.USER_VA_LIMIT ∧
              rA2.x0.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64)
            (by sep_cancel) fun ⟨ho2_ne, _, _, ho2_bnd⟩ => ?_
          sym_branch hoom2
          · exact False.elim (ho2_ne (beq_iff_eq.mp hoom2))
          · sym_steps
            have hmc2_len : bobSd.remoteIdentityPublic.length =
                (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hmc2_dst : rA2.x0.toNat +
                (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ 2 ^ 64 := by
              rw [← hmc2_len]; exact ho2_bnd
            have hmc2_src : b2.toNat +
                (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ 2 ^ 64 := by
              rw [← hmc2_len]; omega
            sym_call (liftBug33MdpSymOk bug33MdpWin_1798 0x1798
              (bug33_memcpy_uninit_ok .full bobSd.remoteIdentityPublic hpl hrt))
            sym_bind_regs rM2; have hcsM2 := ‹CalleeSavedPreserved _ _›
            have hsimdM2 : SimdV10To15Eq rb0 rM2 :=
              simdV10To15Eq_upd (simdV10To15Eq_step hsimdA2 hcsM2)
            let pa2 := pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length
            let sa2 := sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length
            sym_steps to 0x4c; sym_branch hbr_l3z
            · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l3z; omega
            · sym_steps
              sym_call (liftBug33MdpSymOk bug33MdpWin_1798 0x1798 (hrts.rust_no_alloc_shim_ok hrt))
              sym_bind_regs rS3; have hcsS3 := ‹CalleeSavedPreserved _ _›
              have hsimdS3 : SimdV10To15Eq rb0 rS3 :=
                simdV10To15Eq_upd (simdV10To15Eq_step hsimdM2 hcsS3)
              sym_steps
              have hal3_p : 1 ≤ (BitVec.ofNat 64 bobSd.rootKey.length).toNat ∧
                  (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ MAX_MALLOC_REQ ∧
                  (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
                  (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.rootKey.length).toNat ∧
                  mallocPhysCost (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ pa2 ∧
                  mallocSlotsCost (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ sa2 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact ⟨h3_lo, hmax _ (by omega), by decide, h3_lo, by omega, by omega⟩
              sym_call (liftBug33MdpSymOk bug33MdpWin_1798 0x1798 (hrts.rust_alloc_ok m pa2 sa2 hrt hm))
              sym_bind_regs rA3; have hcsA3 := ‹CalleeSavedPreserved _ _›
              have hsimdA3 : SimdV10To15Eq rb0 rA3 :=
                simdV10To15Eq_upd (simdV10To15Eq_step hsimdS3 hcsA3)
              rw [hlen3_mod]
              refine Reaches.assert_pure
                (φ := rA3.x0 ≠ 0#64 ∧ rA3.x0.toNat % 16 = 0 ∧
                  rA3.x0.toNat + bobSd.rootKey.length ≤ Arm64.USER_VA_LIMIT ∧
                  rA3.x0.toNat + bobSd.rootKey.length ≤ 2 ^ 64)
                (by sep_cancel) fun ⟨ho3_ne, _, _, ho3_bnd⟩ => ?_
              sym_branch hoom3
              · exact False.elim (ho3_ne (beq_iff_eq.mp hoom3))
              · sym_steps
                have hmc3_len : bobSd.rootKey.length =
                    (BitVec.ofNat 64 bobSd.rootKey.length).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hmc3_dst : rA3.x0.toNat +
                    (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ 2 ^ 64 := by
                  rw [← hmc3_len]; exact ho3_bnd
                have hmc3_src : b3.toNat +
                    (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ 2 ^ 64 := by
                  rw [← hmc3_len]; omega
                sym_call (liftBug33MdpSymOk bug33MdpWin_1798 0x1798
                  (bug33_memcpy_uninit_ok .full bobSd.rootKey hpl hrt))
                sym_bind_regs rM3; have hcsM3 := ‹CalleeSavedPreserved _ _›
                have hsimdM3 : SimdV10To15Eq rb0 rM3 :=
                  simdV10To15Eq_upd (simdV10To15Eq_step hsimdA3 hcsM3)
                refine reaches_apply_sub
                  (bug33_protoChain_peek_word0 (block := m.Block)
                    (p := a.futPtr + 0x188#64) (sc := sc))
                  (by sep_frame; exact Entails.rfl) ?_
                sym_open_inv as ⟨scW0, hscW0_ne⟩
                sym_steps
                · sym_bind_regs r1830
                  exit_mdp4_to ctx 0x1830#64
                  refine reaches_apply_sub
                    (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full scW0)
                      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
                    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                  let pa3a := pa2 - mallocPhysCost bobSd.rootKey.length
                  let sa3a := sa2 - mallocSlotsCost bobSd.rootKey.length
                  have h3d0_sp := split_uninit (spF + 0x3d0#64) 104 0x4e8 0x550
                  sep_rw [Entails.of_eq h3d0_sp]
                  refine reaches_with_bug33Mdp bug33MdpWin_1830 0x1830 0 hven hctx
                    (by decide) rfl (by sep_frame; exact Entails.rfl)
                    fun [_] hcodeCh hvenCh => ?_
                  have _ := hcodeCh; have _ := hvenCh bug33MdpWin_1830.id 0x8
                  sym_steps
                  have hch_p : (spF + 0x3d0#64).toNat + 104 ≤ 2 ^ 64 ∧
                      ProtoChainCloneBounded sc ∧
                      SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ pa3a ∧
                      SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ sa3a :=
                    ⟨by bv_omega, hsc_bnd, by omega, by omega⟩
                  sym_call (liftBug33MdpAtomOk bug33MdpWin_1830 0x1830 (by decide)
                    (hchain m.Block (spF + 0x3d0#64) (a.futPtr + 0x188#64) .full
                      sc pa3a sa3a))
                  sym_bind_regs rCh; have hcsCh := ‹CalleeSavedPreserved _ _›
                  have hsimdCh : SimdV10To15Eq rb0 rCh :=
                    simdV10To15Eq_upd (simdV10To15Eq_step hsimdM3 hcsCh)
                  refine reaches_apply_sub
                    (reloc_protoChain m.Block .full sc (spF + 0x3d0#64)
                      (spF + 0xb10#64) (by bv_omega))
                    (by sep_frame; exact Entails.rfl) ?_
                  sym_open_inv as ⟨bsSc, hbsSc_len⟩
                  obtain ⟨scW, scQ1, scQ2, scQ3, scQ4, scQ5, scQ6, hsc_w⟩ :=
                    bug33_split_ptsTo_104_words hbsSc_len
                  have hsc_sp := hsc_w (spF + 0x3d0#64)
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_sp
                  sep_rw [Entails.of_eq hsc_sp]
                  sym_steps; sym_bind_regs r1870
                  exit_mdp4_to ctx 0x1870#64
                  sep_rw [Entails.of_eq hsc_sp.symm]
                  refine reaches_forget_ptsTo_len (spF + 0x3d0#64) 104 hbsSc_len
                    (by sep_frame; exact Entails.rfl) ?_
                  refine reaches_merge_uninit (spF + 0x3d0#64) 104 0x4e8 (by decide)
                    (by sep_frame; exact Entails.rfl) ?_
                  -- Step 1c: 0x1870 -> 0x190c -> 0x1968 -> 0x19cc
                  refine reaches_with_bug33Mdp bug33MdpWin_186c 0x186c 4 hven hctx (by decide) rfl
                    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
                  have _ := hcode2; sym_steps; sym_bind_regs r190c
                  exit_mdp4_to ctx 0x190c#64
                  refine reaches_with_bug33Mdp bug33MdpWin_190c 0x190c 0 hven hctx (by decide) rfl
                    (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
                  have _ := hcode3; sym_steps; sym_bind_regs r1968
                  exit_mdp4_to ctx 0x1968#64
                  refine reaches_with_bug33Mdp bug33MdpWin_1968 0x1968 0 hven hctx (by decide) rfl
                    (by sep_frame; exact Entails.rfl) fun [_] hcode4 _ => ?_
                  have _ := hcode4; sym_steps; sym_bind_regs r19cc
                  exit_mdp4_to ctx 0x19cc#64
                  -- Step 1d: 0x19cc..0x1a70 (aliceBaseKey + pqRatchetState)
                  let pa3 := pa3a - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys sc
                  let sa3 := sa3a - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots sc
                  refine reaches_with_bug33Mdp bug33MdpWin_19cc 0x19cc 0 hven hctx (by decide) rfl
                    (by sep_frame; exact Entails.rfl) fun [_] hcode5 hven5 => ?_
                  have _ := hcode5
                  have _ := hven5 bug33MdpWin_19cc.id 0x28
                  have _ := hven5 bug33MdpWin_19cc.id 0x34
                  have _ := hven5 bug33MdpWin_19cc.id 0x48
                  have _ := hven5 bug33MdpWin_19cc.id 0x70
                  have _ := hven5 bug33MdpWin_19cc.id 0x7c
                  have _ := hven5 bug33MdpWin_19cc.id 0x90
                  sym_steps to 0x20; sym_branch hbr_l4z
                  · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l4z; omega
                  · sym_steps
                    sym_call (liftBug33MdpSymOk bug33MdpWin_19cc 0x19cc (hrts.rust_no_alloc_shim_ok hrt))
                    sym_bind_regs rS4; have hcsS4 := ‹CalleeSavedPreserved _ _›
                    have hsimdS4 : SimdV10To15Eq rb0 rS4 :=
                      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdCh) hcsS4)
                    sym_steps
                    have hal4_p : 1 ≤ (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ∧
                        (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ MAX_MALLOC_REQ ∧
                        (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
                        (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ∧
                        mallocPhysCost (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ pa3 ∧
                        mallocSlotsCost (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ sa3 := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      exact ⟨h4_lo, hmax _ (by omega), by decide, h4_lo, by omega, by omega⟩
                    sym_call (liftBug33MdpSymOk bug33MdpWin_19cc 0x19cc (hrts.rust_alloc_ok m pa3 sa3 hrt hm))
                    sym_bind_regs rA4; have hcsA4 := ‹CalleeSavedPreserved _ _›
                    have hsimdA4 : SimdV10To15Eq rb0 rA4 :=
                      simdV10To15Eq_upd (simdV10To15Eq_step hsimdS4 hcsA4)
                    rw [hlen4_mod]
                    refine Reaches.assert_pure
                      (φ := rA4.x0 ≠ 0#64 ∧ rA4.x0.toNat % 16 = 0 ∧
                        rA4.x0.toNat + bobSd.aliceBaseKey.length ≤ Arm64.USER_VA_LIMIT ∧
                        rA4.x0.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64)
                      (by sep_cancel) fun ⟨ho4_ne, _, _, ho4_bnd⟩ => ?_
                    sym_branch hoom4
                    · exact False.elim (ho4_ne (beq_iff_eq.mp hoom4))
                    · sym_steps
                      have hmc4_len : bobSd.aliceBaseKey.length =
                          (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hmc4_dst : rA4.x0.toNat +
                          (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ 2 ^ 64 := by
                        rw [← hmc4_len]; exact ho4_bnd
                      have hmc4_src : b4.toNat +
                          (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ 2 ^ 64 := by
                        rw [← hmc4_len]; omega
                      sym_call (liftBug33MdpSymOk bug33MdpWin_19cc 0x19cc
                        (bug33_memcpy_uninit_ok .full bobSd.aliceBaseKey hpl hrt))
                      sym_bind_regs rM4; have hcsM4 := ‹CalleeSavedPreserved _ _›
                      have hsimdM4 : SimdV10To15Eq rb0 rM4 :=
                        simdV10To15Eq_upd (simdV10To15Eq_step hsimdA4 hcsM4)
                      let pa4 := pa3 - mallocPhysCost bobSd.aliceBaseKey.length
                      let sa4 := sa3 - mallocSlotsCost bobSd.aliceBaseKey.length
                      sym_steps to 0x58; sym_branch hbr_l5z
                      · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l5z; omega
                      · sym_steps
                        sym_call (liftBug33MdpSymOk bug33MdpWin_19cc 0x19cc (hrts.rust_no_alloc_shim_ok hrt))
                        sym_bind_regs rS5; have hcsS5 := ‹CalleeSavedPreserved _ _›
                        have hsimdS5 : SimdV10To15Eq rb0 rS5 :=
                          simdV10To15Eq_upd (simdV10To15Eq_step hsimdM4 hcsS5)
                        sym_steps
                        have hal5_p : 1 ≤ (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ∧
                            (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ MAX_MALLOC_REQ ∧
                            (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
                            (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ∧
                            mallocPhysCost (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ pa4 ∧
                            mallocSlotsCost (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ sa4 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          exact ⟨h5_lo, hmax _ (by omega), by decide, h5_lo, by omega, by omega⟩
                        sym_call (liftBug33MdpSymOk bug33MdpWin_19cc 0x19cc (hrts.rust_alloc_ok m pa4 sa4 hrt hm))
                        sym_bind_regs rA5; have hcsA5 := ‹CalleeSavedPreserved _ _›
                        have hsimdA5 : SimdV10To15Eq rb0 rA5 :=
                          simdV10To15Eq_upd (simdV10To15Eq_step hsimdS5 hcsA5)
                        rw [hlen5_mod]
                        refine Reaches.assert_pure
                          (φ := rA5.x0 ≠ 0#64 ∧ rA5.x0.toNat % 16 = 0 ∧
                            rA5.x0.toNat + bobSd.pqRatchetState.length ≤ Arm64.USER_VA_LIMIT ∧
                            rA5.x0.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64)
                          (by sep_cancel) fun ⟨ho5_ne, _, _, ho5_bnd⟩ => ?_
                        sym_branch hoom5
                        · exact False.elim (ho5_ne (beq_iff_eq.mp hoom5))
                        · sym_steps
                          have hmc5_len : bobSd.pqRatchetState.length =
                              (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have hmc5_dst : rA5.x0.toNat +
                              (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ 2 ^ 64 := by
                            rw [← hmc5_len]; exact ho5_bnd
                          have hmc5_src : b5.toNat +
                              (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ 2 ^ 64 := by
                            rw [← hmc5_len]; omega
                          sym_call (liftBug33MdpSymOk bug33MdpWin_19cc 0x19cc
                            (bug33_memcpy_uninit_ok .full bobSd.pqRatchetState hpl hrt))
                          sym_bind_regs rM5; have hcsM5 := ‹CalleeSavedPreserved _ _›
                          have hsimdM5 : SimdV10To15Eq rb0 rM5 :=
                            simdV10To15Eq_upd (simdV10To15Eq_step hsimdA5 hcsM5)
                          sym_steps; sym_bind_regs r1a78
                          exit_mdp4_to ctx 0x1a78#64
                          -- Step 1e: 0x1a78..0x1b70 (pack cloned bobSd at spF+0xa80 + version check)
                          sep_rw [Entails.of_eq (bug33_split_uninit_a80 spF)]
                          refine reaches_materialize_uninit (spF + 8#64) 16
                            (by sep_frame; exact Entails.rfl) fun u08 hu08 => ?_
                          refine reaches_materialize_uninit (spF + 0x1c#64) 4
                            (by sep_frame; exact Entails.rfl) fun u1c hu1c => ?_
                          refine reaches_materialize_uninit (spF + 0x20#64) 8
                            (by sep_frame; exact Entails.rfl) fun u20 hu20 => ?_
                          refine reaches_materialize_uninit (spF + 0x2c#64) 4
                            (by sep_frame; exact Entails.rfl) fun u2c hu2c => ?_
                          refine reaches_materialize_uninit (spF + 0x30#64) 8
                            (by sep_frame; exact Entails.rfl) fun u30 hu30 => ?_
                          refine reaches_materialize_uninit (spF + 0xba4#64) 4
                            (by sep_frame; exact Entails.rfl) fun pPpk huPpk => ?_
                          refine reaches_materialize_uninit (spF + 0xbc4#64) 4
                            (by sep_frame; exact Entails.rfl) fun pPkp huPkp => ?_
                          have hp40 := ptsToU64_pair_eq (spF + 0x40#64) scW rA3.x0
                          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp40
                          sep_rw [Entails.of_eq hp40]
                          refine reaches_with_bug33Mdp bug33MdpWin_1a78 0x1a78 0 hven hctx
                            (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] hcode6 _ => ?_
                          have _ := hcode6
                          sym_steps to 0xf4; sym_branch hver_ne
                          · exfalso
                            exact ver_check_contra bobSd.sessionVersion pm.message.messageVersion
                              hver_eq hver_ne
                          · sym_bind_regs rC
                            exit_mdp4_to ctx 0x1b70#64
                            -- Pack cloned SessionStructureOwn at spF + 0xa80
                            have hsc_out := (hsc_w (spF + 0xb10#64)).symm
                            dsimp only [ptsToU64, ptsToU128] at hsc_out
                            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_out
                            have hpack_clone :
                                (ptsTo (spF + 0xa80#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.localIdentityPublic.length)) ∗
                                 ptsTo (spF + 0xa88#64) .full (leBytes64 rA1.x0) ∗
                                 ptsTo (spF + 0xa90#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.localIdentityPublic.length)) ∗
                                 ptsTo rA1.x0 .full bobSd.localIdentityPublic ∗ m.Block rA1.x0 bobSd.localIdentityPublic.length ∗
                                 ptsTo (spF + 0xa98#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
                                 ptsTo (spF + 0xaa0#64) .full (leBytes64 rA2.x0) ∗
                                 ptsTo (spF + 0xaa8#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
                                 ptsTo rA2.x0 .full bobSd.remoteIdentityPublic ∗ m.Block rA2.x0 bobSd.remoteIdentityPublic.length ∗
                                 ptsTo (spF + 0xab0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length)) ∗
                                 ptsTo (spF + 0xab8#64) .full (leBytes64 rA3.x0) ∗
                                 ptsTo (spF + 0xac0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length)) ∗
                                 ptsTo rA3.x0 .full bobSd.rootKey ∗ m.Block rA3.x0 bobSd.rootKey.length ∗
                                 ptsTo (spF + 0xac8#64) .full (leBytes64 0#64) ∗
                                 ptsTo (spF + 0xad0#64) .full (leBytes64 8#64) ∗
                                 ptsTo (spF + 0xad8#64) .full (leBytes64 0#64) ∗
                                 ptsTo (spF + 0xae0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.aliceBaseKey.length)) ∗
                                 ptsTo (spF + 0xae8#64) .full (leBytes64 rA4.x0) ∗
                                 ptsTo (spF + 0xaf0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.aliceBaseKey.length)) ∗
                                 ptsTo rA4.x0 .full bobSd.aliceBaseKey ∗ m.Block rA4.x0 bobSd.aliceBaseKey.length ∗
                                 ptsTo (spF + 0xaf8#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.pqRatchetState.length)) ∗
                                 ptsTo (spF + 0xb00#64) .full (leBytes64 rA5.x0) ∗
                                 ptsTo (spF + 0xb08#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.pqRatchetState.length)) ∗
                                 ptsTo rA5.x0 .full bobSd.pqRatchetState ∗ m.Block rA5.x0 bobSd.pqRatchetState.length ∗
                                 ptsTo (spF + 0xb10#64) .full bsSc ∗
                                 (ptsTo (spF + 0xb10#64) .full bsSc -∗ ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) ∗
                                 ptsTo (spF + 0xb78#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xb80#64) .full (leBytes64 (word64OfBytesLE u08 8)) ∗
                                 ptsTo (spF + 0xb88#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xb90#64) .full (leBytes32 (word32OfBytesLE u30 0)) ∗
                                 ptsTo (spF + 0xb94#64) .full (leBytes32 (word32OfBytesLE u30 4)) ∗
                                 ptsTo (spF + 0xb98#64) .full (leBytes64 (word64OfBytesLE u20 0)) ∗
                                 ptsTo (spF + 0xba0#64) .full (leBytes32 (word32OfBytesLE u2c 0)) ∗
                                 ptsTo (spF + 0xba4#64) .full pPpk ∗
                                 ptsTo (spF + 0xba8#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xbb0#64) .full (leBytes64 (word64OfBytesLE u08 0)) ∗
                                 ptsTo (spF + 0xbb8#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xbc0#64) .full (leBytes32 (word32OfBytesLE u1c 0)) ∗
                                 ptsTo (spF + 0xbc4#64) .full pPkp ∗
                                 ptsTo (spF + 0xbc8#64) .full (leBytes32 bobSd.sessionVersion) ∗
                                 ptsTo (spF + 0xbcc#64) .full (leBytes32 bobSd.previousCounter) ∗
                                 ptsTo (spF + 0xbd0#64) .full (leBytes64 (regIdWord bobSd))) ⊢
                                SessionStructureOwn m.Block (spF + 0xa80#64) .full bobSd := by
                              unfold SessionStructureOwn
                              rw [pure_eq_emp (by bv_omega), emp_sepConj, hsc_s, hrc_n, hppk_n, hpkp_n]
                              have hreg_out := ptsToU32_regIds_eq ((spF + 0xa80#64) + 0x150#64) bobSd
                              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_out ⊢
                              rw [hreg_out]
                              have hv1 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xa80#64) (bufPtr := rA1.x0)
                                (by bv_omega) h1_lo (by omega) ho1_ne ho1_bnd
                              have hv2 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xa98#64) (bufPtr := rA2.x0)
                                (by bv_omega) h2_lo (by omega) ho2_ne ho2_bnd
                              have hv3 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xab0#64) (bufPtr := rA3.x0)
                                (by bv_omega) h3_lo (by omega) ho3_ne ho3_bnd
                              have hrc := pack_vecProtoChain_nil (block := m.Block)
                                (hdrPtr := spF + 0xac8#64) (by bv_omega)
                              have hv4 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xae0#64) (bufPtr := rA4.x0)
                                (by bv_omega) h4_lo (by omega) ho4_ne ho4_bnd
                              have hv5 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xaf8#64) (bufPtr := rA5.x0)
                                (by bv_omega) h5_lo (by omega) ho5_ne ho5_bnd
                              have hsc := sepImp_mp_swap
                                (ptsTo (spF + 0xb10#64) .full bsSc)
                                (ProtoChainOwn m.Block (spF + 0xb10#64) .full sc)
                              have hppk := pack_optPendingPreKey_none (block := m.Block)
                                (p := spF + 0xb78#64)
                                (w8 := word64OfBytesLE u08 8) (w16 := -1#64)
                                (w24 := word32OfBytesLE u30 0) (w28 := word32OfBytesLE u30 4)
                                (w32 := word64OfBytesLE u20 0) (w40 := word32OfBytesLE u2c 0)
                                (pad4 := pPpk) (by bv_omega) huPpk
                              have hpkp := pack_optPendingKyber_none (block := m.Block)
                                (p := spF + 0xba8#64)
                                (w8 := word64OfBytesLE u08 0) (w16 := -1#64)
                                (w24 := word32OfBytesLE u1c 0) (pad4 := pPkp) (by bv_omega) huPkp
                              dsimp only [ptsToU64, ptsToU32, ptsToU128, vecNoneNicheWord, OptProtoChainOwn]
                                at hv1 hv2 hv3 hrc hv4 hv5 hsc hppk hpkp ⊢
                              simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                at hv1 hv2 hv3 hrc hv4 hv5 hsc hppk hpkp ⊢
                              sep_rw [hv1, hv2, hv3, hrc, hv4, hv5, hsc, hppk, hpkp]; sep_perm
                            have hd8_eq : rM5.simd.v8.truncate 64 = regIdWord bobSd := by
                              rw [hcsM5.d8_eq, hcsA5.d8_eq, hcsS5.d8_eq, hcsM4.d8_eq,
                                hcsA4.d8_eq, hcsS4.d8_eq]
                              simp
                            rw [hd8_eq]
                            sep_rw [Entails.of_eq hsc_out]
                            refine reaches_apply_sub hpack_clone (by sep_frame; exact Entails.rfl) ?_
                            -- Repack original SessionRecordRawOwn at a.futPtr + 0xe0
                            have hrepack_rec :
                                (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
                                 ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c1) ∗
                                 ptsToU64 (a.futPtr + 0x100#64) .full b1 ∗
                                 ptsToU64 (a.futPtr + 0x108#64) .full (BitVec.ofNat 64 bobSd.localIdentityPublic.length) ∗
                                 ptsTo b1 .full bobSd.localIdentityPublic ∗
                                 ptsToUninit (b1 + BitVec.ofNat 64 bobSd.localIdentityPublic.length)
                                   (c1 - bobSd.localIdentityPublic.length) ∗ m.Block b1 c1 ∗
                                 ptsToU64 (a.futPtr + 0x110#64) .full (BitVec.ofNat 64 c2) ∗
                                 ptsToU64 (a.futPtr + 0x118#64) .full b2 ∗
                                 ptsToU64 (a.futPtr + 0x120#64) .full (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length) ∗
                                 ptsTo b2 .full bobSd.remoteIdentityPublic ∗
                                 ptsToUninit (b2 + BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)
                                   (c2 - bobSd.remoteIdentityPublic.length) ∗ m.Block b2 c2 ∗
                                 ptsToU64 (a.futPtr + 0x128#64) .full (BitVec.ofNat 64 c3) ∗
                                 ptsToU64 (a.futPtr + 0x130#64) .full b3 ∗
                                 ptsToU64 (a.futPtr + 0x138#64) .full (BitVec.ofNat 64 bobSd.rootKey.length) ∗
                                 ptsTo b3 .full bobSd.rootKey ∗
                                 ptsToUninit (b3 + BitVec.ofNat 64 bobSd.rootKey.length)
                                   (c3 - bobSd.rootKey.length) ∗ m.Block b3 c3 ∗
                                 ptsToU64 (a.futPtr + 0x140#64) .full (BitVec.ofNat 64 cRc) ∗
                                 ptsToU64 (a.futPtr + 0x148#64) .full bRc ∗
                                 ptsToU64 (a.futPtr + 0x150#64) .full 0#64 ∗
                                 (if cRc = 0 then emp else
                                   LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn m.Block bRc .full [] ∗
                                   ptsToUninit (bRc + 0#64) (104 * (cRc - 0)) ∗ m.Block bRc (104 * cRc)) ∗
                                 ptsToU64 (a.futPtr + 0x158#64) .full (BitVec.ofNat 64 c4) ∗
                                 ptsToU64 (a.futPtr + 0x160#64) .full b4 ∗
                                 ptsToU64 (a.futPtr + 0x168#64) .full (BitVec.ofNat 64 bobSd.aliceBaseKey.length) ∗
                                 ptsTo b4 .full bobSd.aliceBaseKey ∗
                                 ptsToUninit (b4 + BitVec.ofNat 64 bobSd.aliceBaseKey.length)
                                   (c4 - bobSd.aliceBaseKey.length) ∗ m.Block b4 c4 ∗
                                 ptsToU64 (a.futPtr + 0x170#64) .full (BitVec.ofNat 64 c5) ∗
                                 ptsToU64 (a.futPtr + 0x178#64) .full b5 ∗
                                 ptsToU64 (a.futPtr + 0x180#64) .full (BitVec.ofNat 64 bobSd.pqRatchetState.length) ∗
                                 ptsTo b5 .full bobSd.pqRatchetState ∗
                                 ptsToUninit (b5 + BitVec.ofNat 64 bobSd.pqRatchetState.length)
                                   (c5 - bobSd.pqRatchetState.length) ∗ m.Block b5 c5 ∗
                                 ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
                                 ptsToU64 (a.futPtr + 0x1f0#64) .full (-1#64) ∗
                                 ptsTo (a.futPtr + 0x1f8#64) .full ppkT40 ∗
                                 ptsToU64 (a.futPtr + 0x220#64) .full (-1#64) ∗
                                 ptsTo (a.futPtr + 0x228#64) .full pkpT24 ∗
                                 ptsToU32 (a.futPtr + 0x240#64) .full bobSd.sessionVersion ∗
                                 ptsToU32 (a.futPtr + 0x244#64) .full bobSd.previousCounter ∗
                                 ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord bobSd)) ⊢
                                SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) := by
                              dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
                              rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
                                pure_eq_emp hrec_bnd, emp_sepConj, pure_eq_emp hss_bnd,
                                hsc_s, hrc_n, hppk_n, hpkp_n]
                              simp only [emp_sepConj, OptProtoChainOwn]
                              have hrg := ptsToU32_regIds_eq ((a.futPtr + 0xf8#64) + 0x150#64) bobSd
                              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrg ⊢; rw [hrg]
                              have hr1 := pack_rustVecU8_orig (block := m.Block)
                                hb1_h h1_le h1_63 hb1_ne hb1_bnd hc1_nz
                              have hr2 := pack_rustVecU8_orig (block := m.Block)
                                hb2_h h2_le h2_63 hb2_ne hb2_bnd hc2_nz
                              have hr3 := pack_rustVecU8_orig (block := m.Block)
                                hb3_h h3_le h3_63 hb3_ne hb3_bnd hc3_nz
                              have hrRc := pack_vecProtoChain_nil_orig (block := m.Block)
                                hbRc_h hRc_le hRc_63 hRc_104 hbRc_ne hbRc_al hbRc_bnd
                              have hr4 := pack_rustVecU8_orig (block := m.Block)
                                hb4_h h4_le h4_63 hb4_ne hb4_bnd hc4_nz
                              have hr5 := pack_rustVecU8_orig (block := m.Block)
                                hb5_h h5_le h5_63 hb5_ne hb5_bnd hc5_nz
                              have hrPpk := pack_optPendingPreKey_none_orig (block := m.Block)
                                hppk_bnd hppk_40
                              have hrPkp := pack_optPendingKyber_none_orig (block := m.Block)
                                hpkp_bnd hpkp_24
                              simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                at hr1 hr2 hr3 hrRc hr4 hr5 hrPpk hrPkp ⊢
                              sep_rw [hr1, hr2, hr3, hrRc, hr4, hr5, hrPpk, hrPkp]; sep_perm
                            refine reaches_apply_sub hrepack_rec
                              (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            -- Repack PreKeySignalMessageOwn and MdpArgsBlock
                            have hrepack_pm :
                                (RustVecU8Own m.Block a.ctPtr dqCt pm.message.pqRatchet ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x18#64) dqCt pm.message.ciphertext ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x28#64) dqCt pm.message.serialized ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0x38#64) dqCt pm.message.senderRatchetKey ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.OptBoxSliceOwn m.Block (a.ctPtr + 0x58#64) dqCt innerAddrs ∗
                                 ptsToU32 (a.ctPtr + 0x68#64) dqCt pm.message.counter ∗
                                 ptsToU32 (a.ctPtr + 0x6c#64) dqCt pm.message.previousCounter ∗
                                 ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion ∗
                                 ptsTo (a.ctPtr + 0x71#64) dqCt pad7Sm ∗
                                 LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
                                 LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
                                 ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
                                 ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
                                 ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
                                 ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
                                PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
                              unfold PreKeySignalMessageOwn
                              have hsm : (RustVecU8Own m.Block a.ctPtr dqCt pm.message.pqRatchet ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x18#64) dqCt pm.message.ciphertext ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x28#64) dqCt pm.message.serialized ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0x38#64) dqCt pm.message.senderRatchetKey ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.OptBoxSliceOwn m.Block (a.ctPtr + 0x58#64) dqCt innerAddrs ∗
                                  ptsToU32 (a.ctPtr + 0x68#64) dqCt pm.message.counter ∗
                                  ptsToU32 (a.ctPtr + 0x6c#64) dqCt pm.message.previousCounter ∗
                                  ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion ∗
                                  ptsTo (a.ctPtr + 0x71#64) dqCt pad7Sm) ⊢
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs := by
                                unfold LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn
                                refine Entails.trans ?_ (sepExists_intro _ pad7Sm)
                                rw [pure_eq_emp ⟨hsm_bnd, hpad7Sm⟩, emp_sepConj]; exact Entails.rfl
                              refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
                              rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]
                              sep_rw [hsm]; sep_perm
                            refine reaches_apply_sub hrepack_pm
                              (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
                            sep_rw [Entails.of_eq hmb_pair.symm]
                            -- Forget scratch stack slots and merge into Bug33PostCloneStack
                            sep_rw [Entails.of_eq hp40.symm]
                            refine reaches_forget_u64 spF _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 8#64) 16 hu08 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x1c#64) 4 hu1c (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x20#64) 8 hu20 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x2c#64) 4 hu2c (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x30#64) 8 hu30 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x38#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x40#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x48#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u32 (spF + 0x54#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x58#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u32 (spF + 0x64#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x80#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0xa0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0xd8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0xe0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len' (spF + 0x920#64) 32 (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
                            refine reaches_forget_ptsTo_len' (spF + 0x940#64) 32 (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
                            refine reaches_forget_ptsTo_len' (spF + 0x960#64) 32 (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x258#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u32 (a.futPtr + 0x260#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 16 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 20 0x34 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 40 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 44 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 64 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 80 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 84 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 96 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 100 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x80#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0xa0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0xd8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0xd8#64) 16 0x2a8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3d0#64) 0x550 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3d0#64) 0x570 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3d0#64) 0x590 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3d0#64) 0x5b0 0x100 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            rw [show (a.futPtr + 0xf8#64) - 24#64 = a.futPtr + 0xe0#64 by bv_omega]
                            have h68_sp := (ptsToU64_pair_eq (spF + 0x68#64) (a.futPtr + 0xf8#64) (a.futPtr + 0xe0#64)).symm
                            have hb0_sp := (ptsToU64_pair_eq (spF + 0xb0#64) a.ctPtr a.cxPtr).symm
                            have hc8_sp := (ptsToU64_pair_eq (spF + 0xc8#64) a.pollSretPtr a.remoteAddrPtr).symm
                            simp only [BitVec.add_assoc, BitVec.reduceAdd] at h68_sp hb0_sp hc8_sp
                            sep_rw [Entails.of_eq h68_sp]; sep_rw [Entails.of_eq hb0_sp]
                            sep_rw [Entails.of_eq hc8_sp]
                            exact Reaches.mono_pre
                              (by dsimp only [MdpArgsBlock, Bug33PostCloneStack, ptsToU8, ptsToU32, ptsToU64, spF]
                                  sep_cancel)
                              (hk (pa4 - mallocPhysCost bobSd.pqRatchetState.length)
                                (sa4 - mallocSlotsCost bobSd.pqRatchetState.length) rC
                                (by omega) (by omega) rfl rfl rfl (simdV10To15Eq_upd hsimdM5))

/-! ## 3. Stage B Part 2: `try_decrypt_with_state` -> `save_identity` (`+0x1b70 -> +0x01e0`) -/

set_option maxHeartbeats 800000 in
theorem bug33_stageb_try_decrypt_1b70 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rC : MachineRegs} {rem paC saC : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)} {bobSd sd'' : ProtoSessionData}
    {pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (_hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr
          receiverPtr smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 208 + tryDecryptStackNeed m pops + pops.callStack + m.mallocStackNeed +
      m.freeStackNeed ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape)
    (htry_pred : pops.tryDecryptPred bobSd pm.message .preKey rName rDev lName lDev tape)
    (hset_allow : pops.allowSetSessionState)
    (htry_ok : evalTryDecryptWithState F K pops bobSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hpaC : tryDecryptPhysCost pops pm.message.ciphertext.length +
      pops.callPhys + mallocPhysCost 32 ≤ paC)
    (hsaC : tryDecryptSlotsCost pops pm.message.ciphertext.length +
      pops.callSlots + mallocSlotsCost 32 ≤ saC)
    (hspC : rC.sp = rb0.sp - 0xcd0#64) (hx19 : rC.x19 = a.futPtr)
    (hx29 : rC.x29 = rb0.sp - 0x60#64) (hsimdC : SimdV10To15Eq rb0 rC)
    (hk : ∀ (saveFut nextPtr' : BitVec 64) (tape' : List (BitVec 8))
      paD saD (rD : MachineRegs),
      paC - tryDecryptPhysCost pops pm.message.ciphertext.length -
        pops.callPhys - mallocPhysCost 32 ≤ paD →
      saC - tryDecryptSlotsCost pops pm.message.ciphertext.length -
        pops.callSlots - mallocSlotsCost 32 ≤ saD →
      rD.sp = rb0.sp - 0xcd0#64 → rD.x0 = saveFut →
      rD.x1 = pl.atomAddr saveIdentityFutVtAtom.id →
      rD.x19 = a.futPtr → rD.x24 = a.cxPtr →
      rD.x26 = (rb0.sp - 0xcd0#64) + 0x230#64 →
      rD.x27 = a.pollSretPtr → rD.x28 = (rb0.sp - 0xcd0#64) + 0x360#64 →
      rD.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rD →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x01e0#64)
        (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
         RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
         ptsToU64 (a.futPtr + 0x298#64) .full
           (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
         ptsToU32 (a.futPtr + 0x2a0#64) .full pm.signedPreKeyId ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         ptsToU64 (a.futPtr + 0x2a8#64) .full saveFut ∗
         ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x2b8#64) 0x500 ∗
         LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture32Ptr3Own
           m.Block saveFut a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         CoinsState pl dqTape nextPtr' tape' ∗ CliHwStorageInv pl ∗
         ptsToUninit spF 0xc60 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b70#64)
      (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
       ptsToU64 (a.futPtr + 0x298#64) .full
         (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       ptsToU32 (a.futPtr + 0x2a0#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
       Bug33PostCloneStack m spF a pm bobSd ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paC saC ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  dsimp only [Bug33PostCloneStack]
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h290_nz : spF + 0x290#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h290_al : (spF + 0x290#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h290_48 : (spF + 0x290#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha80_nz : spF + 0xa80#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, _⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sep_rw [← uninit_merge_off spF 0xd8 0x1b8 0x100 0x290 0x2b8,
    ← uninit_merge_off spF 0x290 48 0xd0 0x2c0 0x100]
  have heval_eq := evalTryDecryptWithState_dev32_eq F K pops bobSd pm.message .preKey
    rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  have htry_ok' : evalTryDecryptWithState F K pops bobSd pm.message .preKey
      rName rDev32 lName lDev32 tape = .ok (pt, sd'') := by
    rw [heval_eq]; exact htry_ok
  have hpan_f : (evalTryDecryptWithState F K pops bobSd pm.message .preKey
      rName rDev32 lName lDev32 tape).isPanic = false := by
    rw [htry_ok']; rfl
  refine reaches_pers_extract (bug33_maxLog_of_ctx bug33MdpWin_1a78 0x1a78 hlog) (hk := ?_)
  refine reaches_with_bug33Mdp bug33MdpWin_1a78 0x1a78 0xf8 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 hven0 => ?_
  have _ := hcode0; have _ := hven0 bug33MdpWin_1a78.id 0x114
  have hc8_pair := ptsToU64_pair_eq (spF + 0xc8#64) a.pollSretPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc8_pair
  sep_rw [Entails.of_eq hc8_pair]
  rw [regs_eq_of_fields rC
    { rC with sp := spF, x19 := a.futPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspC) (h19 := hx19) (h29 := hx29)]
  sym_steps 7
  have htrp : pops.tryDecryptPred bobSd pm.message .preKey rName
      (BitVec.truncate 8 rDev32) lName (BitVec.truncate 8 lDev32) tape := by
    simpa [hr32, hl32] using htry_pred
  have hpure_try : (spF + 0x290#64) ≠ 0#64 ∧ (spF + 0x290#64).toNat % 8 = 0 ∧
      (spF + 0x290#64).toNat + 48 ≤ 2 ^ 64 ∧
      (spF + 0xa80#64) ≠ 0#64 ∧ (spF + 0xa80#64).toNat % 8 = 0 ∧
      a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧
      a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
      a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧
      innerAddrs = pm.message.addresses ∧
      TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape ∧
      pops.tryDecryptPred bobSd pm.message .preKey rName
        (BitVec.truncate 8 rDev32) lName (BitVec.truncate 8 lDev32) tape ∧
      tryDecryptPhysCost pops pm.message.ciphertext.length ≤ paC ∧
      tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ saC :=
    ⟨h290_nz, h290_al, h290_48, ha80_nz, ha80_al, hrem_nz, hrem_al, hloc_nz, hloc_al,
     hct_nz, hct_al, hsm_addrs, htry_bnd, htrp, by omega, by omega⟩
  have hcall_try := htry (spF + 0x290#64) (spF + 0xa80#64) a.remoteAddrPtr a.localAddrPtr
    a.ctPtr nextPtr dqR dqL dqCt dqTape bobSd pm.message innerAddrs .preKey 0#64
    rName rDev32 lName lDev32 tape paC saC
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [hpan_f, htry_ok'] at hcall_try
  simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp] at hcall_try
  sym_call (liftBug33MdpAtomOk bug33MdpWin_1a78 0x1a78 (by decide) hcall_try)
  sym_bind_regs rT; have hcsT := ‹CalleeSavedPreserved _ _›
  have hsimdT : SimdV10To15Eq rb0 rT :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdC) hcsT)
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  -- Repack PreKeySignalMessageOwn and CliAddressOwn
  have hrepack_env :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32 ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.localAddrPtr dqL lName lDev32) ⊢
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev) := by
    have hrA := hr32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32
    have hlA := hl32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqL lName lDev32
    have hpm :
        (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
         LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
         LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
         ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
         ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
         ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
         ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      dsimp only [PreKeySignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      exact pure_sepConj_intro_left ⟨hct_248, hpad7Pm⟩ (by sep_perm)
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hpm)
        (sepConj_mono_right _ (sepConj_mono hrA hlA)))
  refine reaches_apply_sub hrepack_env (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word, MaxLogOffCtx]
  rw [show (spF + 0x290#64) + 8#64 = spF + 0x298#64 by bv_omega,
    show (spF + 0x290#64) + 32#64 = spF + 0x2b0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 11; sym_bind_regs r1ca0
  exit_mdp4_to ctx 0x1ca0#64
  -- 0x1ca0..0x1cc4 (memcpy + set_session_state)
  sep_rw [← uninit_merge_off spF 0x3d0 344 0x558 0x528 0x6b0,
    (relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
      (spF + 0xa80#64) (spF + 0x3d0#64) (by bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_bug33Mdp bug33MdpWin_1ca0 0x1ca0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 bug33MdpWin_1ca0.id 0x10; have _ := hven1 bug33MdpWin_1ca0.id 0x1c
  sym_steps 4
  have hmc_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have hmc_dst : (spF + 0x3d0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  have hmc_src : (spF + 0xa80#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftBug33MdpSymOk bug33MdpWin_1ca0 0x1ca0
    (bug33_memcpy_uninit_ok .full ssBs344 hpl hrt))
  sym_bind_regs rMc; have hcsMc := ‹CalleeSavedPreserved _ _›
  have hpack_ss : (ptsTo (spF + 0x3d0#64) .full ssBs344 ∗
      (ptsTo (spF + 0x3d0#64) .full ssBs344 -∗
        SessionStructureOwn m.Block (spF + 0x3d0#64) .full sd'')) ⊢
      SessionStructureOwn m.Block (spF + 0x3d0#64) .full sd'' := sepImp_mp_swap _ _
  refine reaches_apply_sub hpack_ss (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  sym_call (liftBug33MdpSymOk bug33MdpWin_1ca0 0x1ca0
    (hp.session_record_set_state_ok hset_allow (a.futPtr + 0xe0#64) (spF + 0x3d0#64)
      [] (some bobSd) sd'' pa1 sa1))
  sym_bind_regs rSet; have hcsSet := ‹CalleeSavedPreserved _ _›
  have hsimdSet : SimdV10To15Eq rb0 rSet :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdT) hcsMc)) hcsSet)
  sym_steps 2; sym_bind_regs r3410
  exit_mdp4_to ctx 0x3410#64
  -- 0x3410..0x34a4 (skip empty errs, store pt at a.futPtr + 0x280, call save_identity)
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x298#64) (a.futPtr + 0x280#64) (by bv_omega),
    ← uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48,
    ← uninit_merge_off a.futPtr 0x280 4 20 0x284 24,
    ← uninit_merge_off a.futPtr 0x284 16 4 0x294 20,
    ← uninit_merge_off a.futPtr 0x2a5 3 0x510 0x2a8 0x513,
    ← uninit_merge_off a.futPtr 0x2a8 8 0x508 0x2b0 0x510,
    ← uninit_merge_off a.futPtr 0x2b0 8 0x500 0x2b8 0x508,
    ← uninit_merge_off spF 0xd8 0x198 0x20 0x270 0x1b8,
    ← uninit_merge_off spF 0x270 16 16 0x280 0x20,
    ← uninit_merge_off spF 0x280 4 12 0x284 16]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 (spF + 0x298#64) hvec24]
  dsimp only [MdpArgsBlock]
  have hid_pair := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr
    (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.identityStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid_pair ⊢
  sep_rw [Entails.of_eq hid_pair]
  refine reaches_pers_extract (vt_slot_save_id_of_vt hvt) (hk := ?_)
  refine reaches_with_bug33Mdp bug33MdpWin_3410 0x3410 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2
  sym_steps 22; sym_step; sym_bind_regs rCallS
  have hpack_pt :
      (ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
       ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
       ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
       (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
         RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt)) ⊢
      RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt := by
    have hv := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.of_eq hv) Entails.rfl) (sepImp_mp_swap _ _))
  refine reaches_apply_sub hpack_pt
    (by dsimp only [ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdSet)
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_3410.id 0x3410).atomAddr bug33MdpWin_3410.id + 0x88#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa1 sa1))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with
      sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
      x19 := a.futPtr, x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq)
    (h26 := hcsS1.x26_eq) (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq)
    (h29 := hcsS1.x29_eq)]
  sym_steps 4; sym_bind_regs r01e0
  exit_mdp4_to ctx 0x01e0#64
  sep_rw [Entails.of_eq hid_pair.symm]; sep_rw [Entails.of_eq hc8_pair.symm]
  -- Clean up entire spF stack back to ptsToUninit spF 0xc60
  refine reaches_forget_u64 (spF + 0x68#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x270#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x280#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x290#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x298#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x29c#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x2ac#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x2b0#64) 16 htail16Ok (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x390#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x39c#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3a0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3a8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3b0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3b8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa80#64) 344 hss344 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x80 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa0 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xb8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc0 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc4 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xd8 0x198 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x270 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x280 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x284 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x290 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x298 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x29c 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2ac 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2b0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2c0 0xd0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x390 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x398 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x39c 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x39d 3 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3a0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3a8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3b0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3b8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3c0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3c8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3d0 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x528 0x558 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa80 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xbd8 0x88 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, ptsToU64, spF]; sep_cancel)
    (hk rS1.x0 np' tp' (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32) r01e0
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdS1))

/-! ## 4. Stage B Part 3: Commit (`save_id` / `mark_kpk` / `store_sess`) & Return (`+0x01e0 -> rb0.x30`) -/

/-- `7`-instruction non-empty-capacity `prev` dealloc tail (`+0x0420..+0x043c`)
in `Bug33`'s `message_decrypt_prekey<Coins>` closure. -/
def bug33MdpWin_0420 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x420 }, align := 4,
    bytes := [
      0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37df101#32,
      0x94000000#32, 0x92800037#32, 0x14000c3b#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x10, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

private theorem bug33_exit_at_3524 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {tail40 : List (BitVec 8)}
    {pt : List (BitVec 8)} {Frame Out : SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (ht40 : tail40.length = 40)
    (hsp : rb.sp = rb0.sp - 0xcd0#64) (hx19 : rb.x19 = a.futPtr)
    (hx23 : rb.x23 = -2#64) (hx26 : rb.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hx27 : rb.x27 = a.pollSretPtr)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE tail40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2a4 ∗ ptsToU8 (a.futPtr + 0x2a4#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3524#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x2a4 ∗ ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       ptsToUninit spF 0x360 ∗
       ptsTo (spF + 0x360#64) .full
         (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
          leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
       ptsToU32 (spF + 0x380#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
       ptsToUninit (spF + 0x384#64) 0x8dc ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
       ((ptsToU64 a.pollSretPtr .full (-2#64) ∗
         ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
         PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hsret_al : a.pollSretPtr.toNat % 8 = 0 := ha.2.1
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hsret_al; have _ := hsret_48; have _ := hfut_lt; have _ := hspF_al
  have hsret_sp : ptsToUninit a.pollSretPtr 48 =
      (ptsToUninit a.pollSretPtr 8 ∗ ptsToUninit (a.pollSretPtr + 8#64) 4 ∗
       ptsToUninit (a.pollSretPtr + 12#64) 16 ∗ ptsToUninit (a.pollSretPtr + 28#64) 16 ∗
       ptsToUninit (a.pollSretPtr + 44#64) 4) := by
    rw [split_uninit a.pollSretPtr 8 40 48,
      split_uninit (a.pollSretPtr + 8#64) 4 36 40,
      show (a.pollSretPtr + 8#64) + 4#64 = a.pollSretPtr + 12#64 by bv_omega,
      split_uninit (a.pollSretPtr + 12#64) 16 20 36,
      show (a.pollSretPtr + 12#64) + 16#64 = a.pollSretPtr + 28#64 by bv_omega,
      split_uninit (a.pollSretPtr + 28#64) 16 4 20,
      show (a.pollSretPtr + 28#64) + 16#64 = a.pollSretPtr + 44#64 by bv_omega]
  sep_rw [Entails.of_eq hsret_sp]
  refine reaches_with_bug33Mdp bug33MdpWin_3524 0x3524 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  dsimp only [MdpSavedRegs]
  rw [show rb0.sp - 0x70#64 = spF + 0xc60#64 by dsimp only [spF]; bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rb
    { rb with
      sp := spF, x19 := a.futPtr, x23 := -2#64,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr }
    (hsp := hsp) (h19 := hx19) (h23 := hx23) (h26 := hx26) (h27 := hx27)]
  sym_steps to 0x44
  -- Reassemble PollReadyVecResultOwn at a.pollSretPtr
  have hsret_pack :
      (ptsToU64 a.pollSretPtr .full (-2#64) ∗
       ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
       ptsToU128 (a.pollSretPtr + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
       ptsToU128 (a.pollSretPtr + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
       ptsToU32 (a.pollSretPtr + 44#64) .full (word32OfBytesLE (tail40.drop 36) 0)) ⊢
      (ptsToU64 a.pollSretPtr .full (-2#64) ∗
       ptsTo (a.pollSretPtr + 8#64) .full tail40) := by
    rw [hw22, split_tail40_4_16_16_4 (a.pollSretPtr + 8#64) ht40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hout :
      ((ptsToU64 a.pollSretPtr .full (-2#64) ∗
        ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 44#64) .full (word32OfBytesLE (tail40.drop 36) 0)) ∗
       ((ptsToU64 a.pollSretPtr .full (-2#64) ∗
         ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
         PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) ∗
       ptsToUninit a.futPtr 0x2a4 ∗ ptsToU8 (a.futPtr + 0x2a4#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗ Frame) ⊢ Out := by
    refine Entails.trans (sepConj_mono_left _ hsret_pack) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) ?_
    exact Entails.trans (by sep_perm) hwand
  refine reaches_apply_sub hout
    (by dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
        sep_frame; exact Entails.rfl) ?_
  -- Forget spF stack + saved regs and free 3280-byte frame
  refine reaches_forget_ptsTo_len (spF + 0x360#64) 32 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc60#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc70#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc80#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc90#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xca0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xcb0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xcc0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x360 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x380 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x384 0x8dc (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc60 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc70 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc80 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc90 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xca0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xcb0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xcc0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3280) hf_le
  have hsp_free : (StackBelow spF rem ∗ ptsToUninit spF 3280) ⊢
      StackBelow rb0.sp (rem + 3280) := by
    dsimp only [spF]; rw [show (3280#64 : BitVec 64) = 0xcd0#64 from rfl] at hfree
    exact Entails.of_eq hfree
  refine reaches_apply_sub hsp_free (by sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨h10, h11, h12, h13, h14, h15⟩
    exact {
      x19_eq := by dsimp [rbFin], x20_eq := by dsimp [rbFin],
      x21_eq := by dsimp [rbFin], x22_eq := by dsimp [rbFin],
      x23_eq := by dsimp [rbFin], x24_eq := by dsimp [rbFin],
      x25_eq := by dsimp [rbFin], x26_eq := by dsimp [rbFin],
      x27_eq := by dsimp [rbFin], x28_eq := by dsimp [rbFin],
      x29_eq := by dsimp [rbFin],
      sp_eq := by dsimp [rbFin, spF]; bv_omega,
      d8_eq := by dsimp [rbFin]; simp, d9_eq := by dsimp [rbFin]; simp,
      d10_eq := h10, d11_eq := h11, d12_eq := h12, d13_eq := h13,
      d14_eq := h14, d15_eq := h15 }
  have hpc_eq : rbFin.x30 = rb0.x30 := by dsimp [rbFin]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rbFin)
  exact pure_sepConj_intro_left hcs (by sep_cancel)

private inductive Bug33FutSite
  | saveId
  | markKpk
  | storeSess

private def Bug33FutSite.localOff : Bug33FutSite → Nat
  | .saveId => 0x0
  | .markKpk => 0x7c
  | .storeSess => 0x110

private def Bug33FutSite.dstOff : Bug33FutSite → BitVec 64
  | .saveId => 0x2d0#64
  | .markKpk => 0x300#64
  | .storeSess => 0x330#64

private def Bug33FutSite.vtAtom : Bug33FutSite → AtomSep.ObjLink.ObjDataAtom
  | .saveId => saveIdentityFutVtAtom
  | .markKpk => markKyberPreKeyUsedFutVtAtom
  | .storeSess => storeSessionFutVtAtom

private def Bug33FutSite.pollAtom : Bug33FutSite → CodeAtom
  | .saveId => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom
  | .markKpk => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.markKyberPreKeyUsedPollAtom
  | .storeSess => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionPollAtom

private theorem Bug33FutSite.vtLoaded {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    (s : Bug33FutSite) →
    ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DynFutureVtableLoaded
      pl s.vtAtom s.pollAtom 32
  | .saveId => hs.vt_save_identity
  | .markKpk => hs.vt_mark_kpk
  | .storeSess => hs.vt_store_session

set_option maxHeartbeats 600000 in
private theorem bug33_fut_drop_ok (site : Bug33FutSite)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r : MachineRegs} {spF futPtr : BitVec 64}
    {rem pa sa : Nat} {tail40 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.freeStackNeed ≤ rem) (ht40 : tail40.length = 40)
    (hsp : r.sp = spF) (hx19 : r.x19 = a.futPtr) (hx23 : r.x23 = -2#64)
    (hx24 : r.x24 = a.cxPtr) (hx26 : r.x26 = spF + 0x230#64)
    (hx27 : r.x27 = a.pollSretPtr) (hx28 : r.x28 = spF + 0x360#64)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = spF → rOut.x19 = a.futPtr → rOut.x23 = -2#64 →
      rOut.x24 = a.cxPtr → rOut.x26 = spF + 0x230#64 →
      rOut.x27 = a.pollSretPtr → rOut.x28 = spF + 0x360#64 →
      rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
          BitVec.ofNat 64 (0x218 + site.localOff + 0x4c))
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToUninit (a.futPtr + 0x2a8#64) 8 ∗
         ptsToUninit (a.futPtr + 0x2b0#64) 8 ∗
         ptsToUninit (spF + site.dstOff) 36 ∗
         ptsToUninit (spF + 0x3d0#64) 48 ∗ m.Heap pa sa ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
        BitVec.ofNat 64 (0x218 + site.localOff))
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToU64 (a.futPtr + 0x2a8#64) .full futPtr ∗
       ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr site.vtAtom.id) ∗
       BoxedFutRawOwn m.Block futPtr 32 ∗
       ptsToUninit (spF + site.dstOff) 36 ∗
       ptsToU64 (spF + 0x3d0#64) .full (-2#64) ∗
       ptsTo (spF + 0x3d8#64) .full tail40 ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hfut_lt; have _ := hsp_lt; have _ := hspF_al
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_ne, hfp_al, hfp_bnd⟩
  have _ := hfp_ne; have _ := hfp_al; have _ := hfp_bnd
  have hsp40 := split_tail40_4_16_16_4 (spF + 0x3d8#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40
  sep_rw [hsp40]
  refine reaches_with_fut_vt (site.vtLoaded hs) (hk := ?_); dsimp only
  have hdst_sp : ptsToUninit (spF + site.dstOff) 36 =
      (ptsToUninit (spF + site.dstOff) 32 ∗
       ptsToUninit ((spF + site.dstOff) + 32#64) 4) := by
    rw [split_uninit (spF + site.dstOff) 32 4 36]
  sep_rw [Entails.of_eq hdst_sp]
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x19 := a.futPtr, x23 := -2#64, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr, x28 := spF + 0x360#64,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h23 := hx23) (h24 := hx24)
    (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  cases site with
  | saveId =>
    dsimp only [Bug33FutSite.localOff, Bug33FutSite.dstOff,
      Bug33FutSite.vtAtom, Bug33FutSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode
    have _ := hven1 bug33MdpWin_0218.id 0x40
    sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0x30#64)
          ((CodeAtomLoaded bug33MdpWin_0218
              (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0218.id 0x218) ∗ ctx) ∗
           regsOwn rD ∗ StackBelow spF rem ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id) ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
           ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 24#64) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom.id) ∗
           ptsToU64 (a.futPtr + 0x2a8#64) .full futPtr ∗
           ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
           ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
           ptsTo (spF + 0x2d0#64) .full
             (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
           ptsToU32 (spF + 0x2f0#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           ptsToU64 (spF + 0x3d0#64) .full (-2#64) ∗
           ptsToU32 (spF + 0x3d8#64) .full (word32OfBytesLE tail40 0) ∗
           ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
           ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
           ptsToU32 (spF + 0x3fc#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with
          sp := spF, x19 := a.futPtr, x20 := pl.atomAddr saveIdentityFutVtAtom.id,
          x21 := futPtr, x23 := -2#64, x24 := a.cxPtr, x26 := spF + 0x230#64,
          x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
        (h21 := hcsD.x21_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq)
        (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)
        (h29 := hcsD.x29_eq)]
      sym_steps 4
      sym_call (liftBug33MdpSymOk bug33MdpWin_0218 0x218
        (ptsTo_drop_future_dealloc m futPtr 32 pa sa hpl hrt hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
      have hsimdF : SimdV10To15Eq rb0 rF :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdD) hcsF)
      sym_steps 2; sym_bind_regs rOut
      exit_mdp4_to ctx 0x264#64
      refine reaches_forget_u64 (a.futPtr + 0x2a8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x2d0#64) 32 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x2f0#64) _
        (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3dc#64) _
        (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3ec#64) _
        (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3fc#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x2d0#64) 32 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 8 4 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 12 16 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 28 16 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 44 4 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    sym_branch hcbz
    · exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rPre (CalleeSavedPreserved.refl rPre))
    · sym_steps 1; sym_step; sym_bind_regs rCallD
      refine reaches_blr_call (rb := rCallD) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0x30#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rD (CalleeSavedPreserved.trans (by
          exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }) hcsD))
  | markKpk =>
    dsimp only [Bug33FutSite.localOff, Bug33FutSite.dstOff,
      Bug33FutSite.vtAtom, Bug33FutSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x7c hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode
    have _ := hven1 bug33MdpWin_0218.id 0xbc
    sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0xac#64)
          ((CodeAtomLoaded bug33MdpWin_0218
              (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0218.id 0x218) ∗ ctx) ∗
           regsOwn rD ∗ StackBelow spF rem ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id) ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 8#64) .discarded 32#64 ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 16#64) .discarded 8#64 ∗
           ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 24#64) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.markKyberPreKeyUsedPollAtom.id) ∗
           ptsToU64 (a.futPtr + 0x2a8#64) .full futPtr ∗
           ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
           ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
           ptsTo (spF + 0x300#64) .full
             (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
           ptsToU32 (spF + 0x320#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           ptsToU64 (spF + 0x3d0#64) .full (-2#64) ∗
           ptsToU32 (spF + 0x3d8#64) .full (word32OfBytesLE tail40 0) ∗
           ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
           ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
           ptsToU32 (spF + 0x3fc#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with
          sp := spF, x19 := a.futPtr, x20 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
          x21 := futPtr, x23 := -2#64, x24 := a.cxPtr, x26 := spF + 0x230#64,
          x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
        (h21 := hcsD.x21_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq)
        (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)
        (h29 := hcsD.x29_eq)]
      sym_steps 4
      sym_call (liftBug33MdpSymOk bug33MdpWin_0218 0x218
        (ptsTo_drop_future_dealloc m futPtr 32 pa sa hpl hrt hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
      have hsimdF : SimdV10To15Eq rb0 rF :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdD) hcsF)
      sym_steps 2; sym_bind_regs rOut
      exit_mdp4_to ctx 0x2e0#64
      refine reaches_forget_u64 (a.futPtr + 0x2a8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x300#64) 32 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x320#64) _
        (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3dc#64) _
        (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3ec#64) _
        (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3fc#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x300#64) 32 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 8 4 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 12 16 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 28 16 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 44 4 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    sym_branch hcbz
    · exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rPre (CalleeSavedPreserved.refl rPre))
    · sym_steps 1; sym_step; sym_bind_regs rCallD
      refine reaches_blr_call (rb := rCallD) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0xac#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rD (CalleeSavedPreserved.trans (by
          exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }) hcsD))
  | storeSess =>
    dsimp only [Bug33FutSite.localOff, Bug33FutSite.dstOff,
      Bug33FutSite.vtAtom, Bug33FutSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x110 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode
    have _ := hven1 bug33MdpWin_0218.id 0x150
    sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0x140#64)
          ((CodeAtomLoaded bug33MdpWin_0218
              (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0218.id 0x218) ∗ ctx) ∗
           regsOwn rD ∗ StackBelow spF rem ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id) ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
           ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionPollAtom.id) ∗
           ptsToU64 (a.futPtr + 0x2a8#64) .full futPtr ∗
           ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
           ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
           ptsTo (spF + 0x330#64) .full
             (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
           ptsToU32 (spF + 0x350#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           ptsToU64 (spF + 0x3d0#64) .full (-2#64) ∗
           ptsToU32 (spF + 0x3d8#64) .full (word32OfBytesLE tail40 0) ∗
           ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
           ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
           ptsToU32 (spF + 0x3fc#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
           m.Heap pa sa ∗ Keep) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with
          sp := spF, x19 := a.futPtr, x20 := pl.atomAddr storeSessionFutVtAtom.id,
          x21 := futPtr, x23 := -2#64, x24 := a.cxPtr, x26 := spF + 0x230#64,
          x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
        (h21 := hcsD.x21_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq)
        (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)
        (h29 := hcsD.x29_eq)]
      sym_steps 4
      sym_call (liftBug33MdpSymOk bug33MdpWin_0218 0x218
        (ptsTo_drop_future_dealloc m futPtr 32 pa sa hpl hrt hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
      have hsimdF : SimdV10To15Eq rb0 rF :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdD) hcsF)
      sym_steps 2; sym_bind_regs rOut
      exit_mdp4_to ctx 0x374#64
      refine reaches_forget_u64 (a.futPtr + 0x2a8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x330#64) 32 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x350#64) _
        (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3dc#64) _
        (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u128 (spF + 0x3ec#64) _
        (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x3fc#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x330#64) 32 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 8 4 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 12 16 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 28 16 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 44 4 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    sym_branch hcbz
    · exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rPre (CalleeSavedPreserved.refl rPre))
    · sym_steps 1; sym_step; sym_bind_regs rCallD
      refine reaches_blr_call (rb := rCallD) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0x140#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_cancel)
        (hjoin rD (CalleeSavedPreserved.trans (by
          exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }) hcsD))

set_option maxHeartbeats 1200000 in
theorem bug33_stageb_commit_01e0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rD : MachineRegs} {rem paD saD : Nat} {saveFut : BitVec 64}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chSess : DirChanges}
    {chOt' chLr' : DirChanges} {serBs : List (BitVec 8)}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)}
    {Out : SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (h420 : ctx ⊢ CodeAtomLoaded bug33MdpWin_0420
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420))
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_ot : chKpkOt.length ≤ 64)
    (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmk_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr'))
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hser_ok : sops.sessEnc [] (some sd'') = some serBs)
    (hpaD : 2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
      sops.sessPollPhys ≤ paD)
    (hsaD : 2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
      sops.sessPollSlots ≤ saD)
    (hspD : rD.sp = rb0.sp - 0xcd0#64) (hx0 : rD.x0 = saveFut)
    (hx1 : rD.x1 = pl.atomAddr saveIdentityFutVtAtom.id)
    (hx19 : rD.x19 = a.futPtr) (hx24 : rD.x24 = a.cxPtr)
    (hx26 : rD.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hx27 : rD.x27 = a.pollSretPtr)
    (hx28 : rD.x28 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hx29 : rD.x29 = rb0.sp - 0x60#64) (hsimdD : SimdV10To15Eq rb0 rD)
    (hwand : ∀ paE saE,
      paD - 2 * mallocPhysCost 32 - sops.pollPhys - sops.keyPollPhys -
        sops.sessPollPhys ≤ paE →
      saD - 2 * mallocSlotsCost 32 - sops.pollSlots - sops.keyPollSlots -
        sops.sessPollSlots ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
       ptsToUninit a.futPtr 0x2a4 ∗ ptsToU8 (a.futPtr + 0x2a4#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
         (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
         (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paE saE ∗ Keep) ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x01e0#64)
      (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
       RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
       ptsToU64 (a.futPtr + 0x298#64) .full
         (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       ptsToU32 (a.futPtr + 0x2a0#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       ptsToU64 (a.futPtr + 0x2a8#64) .full saveFut ∗
       ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x2b8#64) 0x500 ∗
       LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture32Ptr3Own
         m.Block saveFut a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0xc60 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hsret_al : a.pollSretPtr.toNat % 8 = 0 := ha.2.1
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_al : a.futPtr.toNat % 16 = 0 := ha.2.2.2.2.1
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by bv_omega
  have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by bv_omega
  -- Split spF stack into the 5 fixed scratch regions used across commit + epilogue
  have hsp_sp : ptsToUninit spF 0xc60 =
      (ptsToUninit spF 0x2d0 ∗ ptsToUninit (spF + 0x2d0#64) 36 ∗
       ptsToUninit (spF + 0x2f4#64) 12 ∗ ptsToUninit (spF + 0x300#64) 36 ∗
       ptsToUninit (spF + 0x324#64) 12 ∗ ptsToUninit (spF + 0x330#64) 36 ∗
       ptsToUninit (spF + 0x354#64) 12 ∗ ptsToUninit (spF + 0x360#64) 16 ∗
       ptsToUninit (spF + 0x370#64) 4 ∗ ptsToUninit (spF + 0x374#64) 12 ∗
       ptsToUninit (spF + 0x380#64) 4 ∗ ptsToUninit (spF + 0x384#64) 0x4c ∗
       ptsToUninit (spF + 0x3d0#64) 48 ∗ ptsToUninit (spF + 0x400#64) 0x860) := by
    rw [split_uninit spF 0x2d0 0x990 0xc60,
      split_uninit (spF + 0x2d0#64) 36 0x96c 0x990,
      show (spF + 0x2d0#64) + 36#64 = spF + 0x2f4#64 by bv_omega,
      split_uninit (spF + 0x2f4#64) 12 0x960 0x96c,
      show (spF + 0x2f4#64) + 12#64 = spF + 0x300#64 by bv_omega,
      split_uninit (spF + 0x300#64) 36 0x93c 0x960,
      show (spF + 0x300#64) + 36#64 = spF + 0x324#64 by bv_omega,
      split_uninit (spF + 0x324#64) 12 0x930 0x93c,
      show (spF + 0x324#64) + 12#64 = spF + 0x330#64 by bv_omega,
      split_uninit (spF + 0x330#64) 36 0x90c 0x930,
      show (spF + 0x330#64) + 36#64 = spF + 0x354#64 by bv_omega,
      split_uninit (spF + 0x354#64) 12 0x900 0x90c,
      show (spF + 0x354#64) + 12#64 = spF + 0x360#64 by bv_omega,
      split_uninit (spF + 0x360#64) 16 0x8f0 0x900,
      show (spF + 0x360#64) + 16#64 = spF + 0x370#64 by bv_omega,
      split_uninit (spF + 0x370#64) 4 0x8ec 0x8f0,
      show (spF + 0x370#64) + 4#64 = spF + 0x374#64 by bv_omega,
      split_uninit (spF + 0x374#64) 12 0x8e0 0x8ec,
      show (spF + 0x374#64) + 12#64 = spF + 0x380#64 by bv_omega,
      split_uninit (spF + 0x380#64) 4 0x8dc 0x8e0,
      show (spF + 0x380#64) + 4#64 = spF + 0x384#64 by bv_omega,
      split_uninit (spF + 0x384#64) 0x4c 0x890 0x8dc,
      show (spF + 0x384#64) + 0x4c#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 48 0x860 0x890,
      show (spF + 0x3d0#64) + 48#64 = spF + 0x400#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_sp]
  -- 1. Poll save_identity at 0x01e0 -> 0x0218
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248, hpad7Pm⟩
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt hs.vt_save_identity (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_01e0 0x1e0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rD
    { rD with
      sp := spF, x0 := saveFut, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
      x19 := a.futPtr, x24 := a.cxPtr, x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hspD) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h24 := hx24)
    (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimdD
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_01e0.id 0x1e0).atomAddr bug33MdpWin_01e0.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_save_identity_ok (spF + 0x3d0#64) saveFut a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers
        rName rDev pm.identityKey paD saD))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hid_80, hrn_len, hch_peers,
          hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec, CliAddressRef]
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1, _⟩
  rcases hpeer_some with ⟨peerOpt, hpeer_eq⟩
  rw [hpeer_eq]; dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40S : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40S : bs40S.length = 40 := by simp [bs40S, hl39]
  have hjoin40S : (ptsToU8 ((spF + 0x3d0#64) + 8#64) .full (if replaced then 1#8 else 0#8) ∗
      ptsTo ((spF + 0x3d0#64) + 9#64) .full tail39) =
      ptsTo (spF + 0x3d8#64) .full bs40S := by
    dsimp only [ptsToU8, bs40S]
    have h := ptsTo_append (addr := spF + 0x3d8#64) (dq := .full)
      (bs1 := [if replaced then 1#8 else 0#8]) (bs2 := tail39) (by simp [hl39])
    rw [List.singleton_append,
      show BitVec.ofNat 64 ([if replaced then 1#8 else 0#8] : List (BitVec 8)).length = 1#64 from rfl] at h
    rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega,
      show (spF + 0x3d0#64) + 9#64 = (spF + 0x3d8#64) + 1#64 by bv_omega]
    exact h.symm
  dsimp only [replaced] at hjoin40S; sep_rw [hjoin40S]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block saveFut a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [regs_eq_of_fields rS2
    { rS2 with
      sp := spF, x19 := a.futPtr, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h24 := hcsS2.x24_eq)
    (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq) (h28 := hcsS2.x28_eq)
    (h29 := hcsS2.x29_eq)]
  dsimp only [resultOkNeg2Word]; sym_steps 3; sym_bind_regs r0218
  exit_mdp4_to ctx 0x0218#64
  -- 2. Drop save_identity future (0x0218 -> 0x0264)
  refine Reaches.mono_pre
    (by dsimp only [Bug33FutSite.dstOff, Bug33FutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (bug33_fut_drop_ok .saveId m a hs (r := r0218) (rem := rem) hpl hven hctx hrt hm hfut_lt hsp_lt hspF_al
      (by omega) hbs40S rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdS2)
      (fun r0264 f_sp f_19 _ f_24 f_26 f_27 f_28 f_29 f_simd => ?_))
  dsimp only [Bug33FutSite.localOff, Bug33FutSite.dstOff] at *
  -- 3. Check pko tag = 1 (0x0264), call mark_kyber_pre_key_used -> 0x007c
  have hpko_sp := ptsTo_pair32_eq_u64 (a.futPtr + 0x298#64) 1#32 kp.preKeyId
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_sp
  sep_rw [Entails.of_eq hpko_sp]
  dsimp only [MdpArgsBlock]
  have hkpk_pair := ptsToU64_pair_eq (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr
    (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.kyberPreKeyStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkpk_pair ⊢
  sep_rw [Entails.of_eq hkpk_pair]
  refine reaches_pers_extract (vt_slot_mark_kpk_of_vt hvt) (hk := ?_)
  refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x4c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 _ => ?_
  have _ := hcode1
  rw [regs_eq_of_fields r0264
    { r0264 with
      sp := spF, x19 := a.futPtr, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := f_sp) (h19 := f_19) (h24 := f_24) (h26 := f_26)
    (h27 := f_27) (h28 := f_28) (h29 := f_29)]
  sym_steps 8; sym_step; sym_bind_regs rCallK
  have hsimdCK : SimdV10To15Eq rb0 rCallK := simdV10To15Eq_upd f_simd
  refine reaches_blr_call (rb := rCallK) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0x70#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
        kp.preKeyId pm.signedPreKeyId pa1 sa1))
    hspF_al rfl (by dsimp [markKyberPreKeyUsedSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedSpec]
        rw [pure_eq_emp ⟨rfl, by dsimp only [rCallK]; simp,
          by dsimp only [rCallK]; simp, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK1 hcsK1 => ?_
  dsimp only [markKyberPreKeyUsedSpec]; sym_open_inv as ⟨hvt_k1⟩
  have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdCK hcsK1
  rw [regs_eq_of_fields rK1
    { rK1 with
      sp := spF, x1 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
      x19 := a.futPtr, x24 := a.cxPtr, x26 := spF + 0x230#64,
      x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK1.sp_eq) (h1 := hvt_k1) (h19 := hcsK1.x19_eq)
    (h24 := hcsK1.x24_eq) (h26 := hcsK1.x26_eq) (h27 := hcsK1.x27_eq)
    (h28 := hcsK1.x28_eq) (h29 := hcsK1.x29_eq)]
  sym_steps 3; sym_bind_regs r007c
  exit_mdp4_to ctx 0x007c#64
  sep_rw [Entails.of_eq hkpk_pair.symm]
  -- 4. Poll mark_kyber_pre_key_used at 0x007c -> 0x0294
  refine reaches_with_fut_vt hs.vt_mark_kpk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_007c 0x7c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2
  sym_steps 3; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK1)
  refine reaches_blr_call (rb := rPollK) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_007c.id 0x7c).atomAddr bug33MdpWin_007c.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_mark_kpk_ok (spF + 0x3d0#64) rK1.x0 a.kyberPreKeyStorePtr
        (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId dqCt dqFs entries
        chKpkOt chKpkLr pm.baseKey (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hkpk_80, hch_ot, hch_lr,
          hv_ot, hv_lr, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
  dsimp only [markKyberPreKeyUsedPollSpec]; rw [hmk_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, tail40K, _, ht40K⟩
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
  have hpm_repack :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    exact pure_sepConj_intro_left ⟨hct248, hpad7Pm⟩ Entails.rfl
  refine reaches_apply_sub hpm_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32MarkKyber_to_raw m.Block rK1.x0 a.kyberPreKeyStorePtr
      (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  rw [regs_eq_of_fields rK2
    { rK2 with
      sp := spF, x19 := a.futPtr, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h24 := hcsK2.x24_eq)
    (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq) (h28 := hcsK2.x28_eq)
    (h29 := hcsK2.x29_eq)]
  sym_steps 3; sym_bind_regs r0294
  exit_mdp4_to ctx 0x0294#64
  -- 5. Drop mark_kyber_used future (0x0294 -> 0x02e0) — ZERO remove_pre_key!
  refine Reaches.mono_pre
    (by dsimp only [Bug33FutSite.dstOff, Bug33FutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (bug33_fut_drop_ok .markKpk m a hs (r := r0294) (rem := rem) hpl hven hctx hrt hm hfut_lt hsp_lt hspF_al
      (by omega) ht40K rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdK2)
      (fun r02e0 k_sp k_19 _ k_24 k_26 k_27 k_28 k_29 k_simd => ?_))
  dsimp only [Bug33FutSite.localOff, Bug33FutSite.dstOff] at *
  -- 6. Call & poll store_session (0x02e0 -> 0x0328)
  have hsess_pair := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr
    (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsess_pair ⊢
  sep_rw [Entails.of_eq hsess_pair]
  refine reaches_pers_extract (vt_slot_store_session_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_store_session (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0xc8 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
  have _ := hcode3
  rw [regs_eq_of_fields r02e0
    { r02e0 with
      sp := spF, x19 := a.futPtr, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := k_sp) (h19 := k_19) (h24 := k_24) (h26 := k_26)
    (h27 := k_27) (h28 := k_28) (h29 := k_29)]
  sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd k_simd
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0xdc#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa2 sa2))
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with
      sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id,
      x19 := a.futPtr, x24 := a.cxPtr, x26 := spF + 0x230#64,
      x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq)
    (h24 := hcsT1.x24_eq) (h26 := hcsT1.x26_eq) (h27 := hcsT1.x27_eq)
    (h28 := hcsT1.x28_eq) (h29 := hcsT1.x29_eq)]
  sym_steps 5; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0218.id 0x218).atomAddr bug33MdpWin_0218.id + 0xf4#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_store_session_ok (spF + 0x3d0#64) rT1.x0 a.sessionStorePtr
        a.remoteAddrPtr (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
        (pa2 - mallocPhysCost 32) (sa2 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hrn_len, hch_sess, hser_bnd,
          by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec, CliAddressRef]; rw [hser_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa3, sa3, hpa3, hsa3, tail40T, _, ht40T⟩
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
  have hadr_repack : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
      ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
    exact pure_sepConj_intro_left ⟨hrem32, hl7R⟩ Entails.rfl
  refine reaches_apply_sub hadr_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr
      (a.futPtr + 0xe0#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  rw [regs_eq_of_fields rT2
    { rT2 with
      sp := spF, x19 := a.futPtr, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h24 := hcsT2.x24_eq)
    (h26 := hcsT2.x26_eq) (h27 := hcsT2.x27_eq) (h28 := hcsT2.x28_eq)
    (h29 := hcsT2.x29_eq)]
  sym_steps 3; sym_bind_regs r0328
  exit_mdp4_to ctx 0x0328#64
  sep_rw [Entails.of_eq hsess_pair.symm]
  -- 7. Drop store_session future (0x0328 -> 0x0374)
  refine Reaches.mono_pre
    (by dsimp only [Bug33FutSite.dstOff, Bug33FutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (bug33_fut_drop_ok .storeSess m a hs (r := r0328) (rem := rem) hpl hven hctx hrt hm hfut_lt hsp_lt hspF_al
      (by omega) ht40T rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdT2)
      (fun r0374 t_sp t_19 _ t_24 t_26 t_27 t_28 t_29 t_simd => ?_))
  dsimp only [Bug33FutSite.localOff, Bug33FutSite.dstOff] at *
  -- 8. Copy pt to stack, drop SessionStructure, check empty prev (0x0374 -> 0x0418 -> 0x06d4 -> 0x3524 -> ret)
  sep_rw [reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64) (by bv_omega)]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨_⟩
  sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevPtr, hprev_h, _, hprevCap63, hprev24_63,
    hprev_ne, hprev_al, hprev_bnd⟩
  have hprev_pair := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevPtr 0#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hprev_pair ⊢
  sep_rw [Entails.of_eq hprev_pair]
  -- 0x0374..0x03a4 (copy pt to stack, drop SessionStructure, check prev.len = 0 -> 0x0418)
  refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x15c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode4 hven4 => ?_
  have _ := hcode4; have _ := hven4 bug33MdpWin_0218.id 0x184
  rw [regs_eq_of_fields r0374
    { r0374 with
      sp := spF, x19 := a.futPtr, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := t_sp) (h19 := t_19) (h24 := t_24) (h26 := t_26)
    (h27 := t_27) (h28 := t_28) (h29 := t_29)]
  sym_steps 9; sym_branch hcmn_ss
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
  · have hrestore_ss :
        (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
         ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'')) ⊢
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'' := by
      rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrestore_ss (by sep_frame; exact Entails.rfl) ?_
    have hdrop_rem : m.freeStackNeed ≤ rem := by omega
    sym_call (liftBug33MdpAtomOk bug33MdpWin_0218 0x218 (by decide)
      (bug33_drop_glue_session_structure_ok m (a.futPtr + 0xf8#64) sd'' pa3 sa3
        hpl hven hctx hrt hm))
    sym_bind_regs rDrop; have hcsDrop := ‹CalleeSavedPreserved _ _›
    have hsimdDrop : SimdV10To15Eq rb0 rDrop :=
      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd t_simd) hcsDrop)
    have hw22_drop : rDrop.x22.truncate 32 = word32OfBytesLE vecBs24 0 := by
      dsimp only [rDrop]; simp
    sym_steps 2; sym_bind_regs r0418
    exit_mdp4_to ctx 0x0418#64
    -- Merge all spF stack except 0x360..0x384, materialize tail16 for PollReadyVecResultOwn
    refine reaches_materialize_uninit (spF + 0x374#64) 12 (by sep_frame; exact Entails.rfl)
      fun t12 ht12 => ?_
    refine reaches_materialize_uninit (spF + 0x380#64) 4 (by sep_frame; exact Entails.rfl)
      fun t4 ht4 => ?_
    let tail16 : List (BitVec 8) := t12 ++ t4
    let tail40 : List (BitVec 8) := vecBs24 ++ tail16
    have ht16 : tail16.length = 16 := by simp [tail16, ht12, ht4]
    have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
    have hw0_eq : word32OfBytesLE vecBs24 0 = word32OfBytesLE tail40 0 := by
      have e1 : leBytes32 (word32OfBytesLE vecBs24 0) = vecBs24.take 4 := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
      have e2 : leBytes32 (word32OfBytesLE tail40 0) = tail40.take 4 := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
      have et : vecBs24.take 4 = tail40.take 4 := by
        dsimp only [tail40]; rw [List.take_append_of_le_length (by omega)]
      simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
        congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))
    have h360_32 :
        (ptsTo (spF + 0x360#64) .full (leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0)) ∗
         ptsTo (spF + 0x370#64) .full (leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0)) ∗
         ptsTo (spF + 0x374#64) .full t12 ∗ ptsTo (spF + 0x380#64) .full t4) =
        (ptsTo (spF + 0x360#64) .full
           (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
            leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
         ptsToU32 (spF + 0x380#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
      have h4_eq : leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0) =
          leBytes128 (word128OfBytesLE (tail40.drop 4) 0) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hvec24]),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]),
          List.drop_zero, List.drop_zero]
        dsimp only [tail40]
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hvec24])]
      have h20_eq : leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) ++ t12 =
          leBytes128 (word128OfBytesLE (tail40.drop 20) 0) := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hvec24]),
          AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]),
          List.drop_zero, List.drop_zero]
        dsimp only [tail40, tail16]
        rw [List.drop_append_of_le_length (by omega),
          List.take_of_length_le (by simp [hvec24]),
          List.take_append, List.take_of_length_le (by simp [hvec24]),
          show (vecBs24.drop 20).length = 4 by simp [hvec24],
          show 16 - 4 = 12 from rfl, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have h36_eq : t4 = leBytes32 (word32OfBytesLE (tail40.drop 36) 0) := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [ht40]), List.drop_zero]
        dsimp only [tail40, tail16]
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 36 - vecBs24.length - t12.length = 0 by omega, List.drop_zero,
          List.take_of_length_le (by omega)]
      dsimp only [ptsToU32]
      rw [← h36_eq, ← h4_eq, ← h20_eq]
      have ha1 := ptsTo_append (addr := spF + 0x360#64) (dq := .full)
        (bs1 := leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0))
        (bs2 := leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) ++ t12)
        (by simp [ht12])
      have ha2 := ptsTo_append (addr := spF + 0x370#64) (dq := .full)
        (bs1 := leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0)) (bs2 := t12)
        (by simp [ht12])
      simp only [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes32_length,
        BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
      rw [ha1, ha2]; simp only [sepConj_assoc]
    sep_rw [Entails.of_eq h360_32]
    have hwand_poll :
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ⊢
        ((ptsToU64 a.pollSretPtr .full (-2#64) ∗
          ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) := by
      refine AtomSep.sepImp_intro ?_
      have hsp40 := ptsTo_append (addr := a.pollSretPtr + 8#64) (dq := .full)
        (bs1 := vecBs24) (bs2 := tail16) (by simp [hvec24, ht16])
      rw [hvec24, show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega] at hsp40
      dsimp only [tail40]; rw [hsp40]
      unfold PollReadyVecResultOwn
      refine Entails.trans ?_ (sepExists_intro _ tail16)
      rw [pure_eq_emp ⟨hsret_48, ht16⟩, emp_sepConj]
      dsimp only [resultOkNeg2Word]
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
           RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ∗
         ptsToU64 a.pollSretPtr .full (-2#64) ∗
         ptsTo (a.pollSretPtr + 32#64) .full tail16)) ?_
      refine Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) (by sep_perm)
    refine reaches_apply_sub hwand_poll (by sep_frame; exact Entails.rfl) ?_
    -- Merge all remaining stack pieces + futPtr pieces (except 0xe0..0xf8)
    refine reaches_forget_u32 (a.futPtr + 0x280#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u128 (a.futPtr + 0x284#64) _ (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x294#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x298#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x29c#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x2a0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x90 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xb8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xc0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xc8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0xf8#64) 344 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0xf8#64) 0x188 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0xf8#64) 0x18c 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0xf8#64) 0x19c 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0xf8#64) 0x1a0 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0xf8#64) 0x1a4 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0xf8#64) 0x1a8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 3 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 11 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 19 0x500 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2d0 36 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2f4 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x300 36 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x324 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x330 36 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x354 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x384#64) 0x4c 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x384#64) 0x7c 0x860 (by decide) (by sep_frame; exact Entails.rfl) ?_
    -- 0x0418: check prevCap = 0 vs ≠ 0 -> 0x3524
    refine reaches_with_bug33Mdp bug33MdpWin_0418 0x418 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode5 _ => ?_
    have _ := hcode5
    sym_steps 1; sym_branch hcbzC
    · have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzC
      subst hc0; simp only [↓reduceIte]; sym_bind_regs r06d4
      exit_mdp4_to ctx 0x06d4#64
      refine reaches_with_bug33Mdp bug33MdpWin_06d4 0x6d4 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcode6 _ => ?_
      have _ := hcode6; sym_steps 2; sym_bind_regs r3524
      exit_mdp4_to ctx 0x3524#64
      sep_rw [Entails.of_eq hprev_pair.symm]
      refine reaches_forget_u64 (a.futPtr + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0xe8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0xf0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xf8 0x1ac (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (bug33_exit_at_3524 m a hven hctx ha hsp0 hf_le ht40 rfl rfl rfl rfl rfl
          (by rw [← hw0_eq]; exact hw22_drop) (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdDrop))
          (hwand pa3 sa3 (by omega) (by omega)))
    · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbzC
      simp only [hc_ne, ↓reduceIte, List.length_nil, Nat.mul_zero, BitVec.add_zero,
        Nat.sub_zero, LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn, emp_sepConj]
      sym_bind_regs r0420
      exit_mdp4_to ctx 0x0420#64
      refine BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.reaches_with_subWindow
        bug33MdpWin_0420 0x420 0 hven h420 rfl (by sep_frame; exact Entails.rfl)
        fun [_] hcode6 hven6 => ?_
      have _ := hcode6; have _ := hven6 bug33MdpWin_0420.id 0x10
      sym_steps 3; sym_step
      sym_call (liftBug33MdpSymOk bug33MdpWin_0420 0x420
        (ptsTo_drop_future_dealloc m prevPtr (24 * prevCap) pa3 sa3 hpl hrt hm))
      sym_bind_regs rFv; have hcsFv := ‹CalleeSavedPreserved _ _›
      have hsimdFv : SimdV10To15Eq rb0 rFv :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdDrop) hcsFv)
      sym_steps 2; sym_bind_regs r3524
      exit_mdp4_to ctx 0x3524#64
      sep_rw [Entails.of_eq hprev_pair.symm]
      refine reaches_forget_u64 (a.futPtr + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0xe8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0xf0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit a.futPtr 0xf8 0x1ac (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (bug33_exit_at_3524 m a hven hctx ha hsp0 hf_le ht40 rfl rfl rfl rfl rfl
          (by rw [← hw0_eq]; exact hw22_drop) (simdV10To15Eq_upd hsimdFv)
          (hwand pa3 sa3 (by omega) (by omega)))

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
