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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3c
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::decrypt_signal` Sub-Atoms, Post Bundle, & `SessionNotFound` (`Cli.RatchetDecrypt4a`)

Proves `decWin0000Atom_ok`, `decWin0690Atom_ok`, `DecSignalPost`, `dec_load_copy_and_drop_from_0090`,
and `dec_session_not_found_at_0298` (`+0x0298 -> +0x2344`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent
  SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsToUninit_add ptsTo_append pure_sepConj_elim_left regsOwn sepConj_assoc
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro)
open Carbon.ObjLink (CodeAtom LinkPlacement)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptBoxSliceOwn OptSessionStructureOwn
  ProtocolAddressOwn ProtoSessionData PublicKeyAt RustBoxSliceOwn RustVecU8Own RustVecVecU8Own
  SessionStructureOwn SignalMessageOwn SignalProtocolErrorAnyOwn resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef DirOwn
  PollReadyVecResultOwn addressTextBytes CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DynFutureVtableLoaded
  dirUpsert evalPeerIdentity loadSessionFutVtAtom noopRetSpec noopRetSpec_frameX16
  noopRetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl
  shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ite_true_of memcpy_in_hrm pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord reaches_blr_call
  reaches_materialize_uninit relocHead_speAny relocHead_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_boxed24 reaches_forget_ptsTo_len
  reaches_forget_u64 spe_sessionNotFound_some_own stringCloneVecSpec_frameX16
  stringCloneVecSpec_frameX30 string_clone_vec_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_clean_ctx reaches_pers_extract)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecArgSlots DecSavedRegs DecWakerCtx SimdV10To15Eq
  decWin0200Atom decWin0200Atom_ok liftDecSymOk ptsToU32_pair_u64 readSlice16_leBytes64_pair
  reaches_exit_decSub reaches_with_decSub sepImp_mp_swap simdV10To15Eq_step simdV10To15Eq_upd
  split_ptsTo_word32 word64_leBytes64_pair_0 word64_leBytes64_pair_8)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (DecExitPost Words36At dec_exit_at_2344
  evalBfiW32 evalBitfield_bfi8_lsr8 ptsTo_40_eq_u32_words36 ptsTo_eq_words36)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (DecSpeVecOwn evalBfiW32_ubfm_lsr8)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3c (decSub_ret_eq reaches_forget_words36)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  noopRetSpec_frameX16 noopRetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30

/-! ## 1. Sub-Atom Windows (`0x0000`, `0x0690`), Post Bundle, & Peek Lemmas -/

@[expose] def decWin0000Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x0000 }, align := 4,
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32, 0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13a83ff#32, 0x90000009#32, 0x91000129#32, 0xf90003ff#32,
      0xf90183e9#32, 0xaa0803fb#32, 0xd10087a8#32, 0xf90187e9#32, 0xf9400c89#32, 0xa90c07e0#32, 0xa91007e0#32, 0xaa0303e0#32, 0xa90d0fe2#32, 0xa90e17e4#32, 0xa90f23e6#32, 0x390ba3ff#32,
      0xf9018bff#32, 0xa9110fe2#32, 0xa91217e4#32, 0xa91323e6#32, 0xd63f0120#32, 0xf9017be0#32, 0x911843e8#32, 0x911843f3#32, 0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32,
      0xf9430bf4#32, 0xb1000e9f#32, 0x54000221#32, 0x52800068#32, 0xf9417ff4#32, 0xf9417bf3#32, 0x390ba3e8#32, 0x92800049#32, 0xf9400288#32, 0xf9000369#32, 0xb4000068#32, 0xaa1303e0#32,
      0xd63f0100#32, 0xf9400681#32, 0xb4012321#32, 0xf9400a82#32, 0xaa1303e0#32, 0x94000000#32, 0x14000915#32, 0x911843f7#32, 0xb94647e8#32, 0xb94623f5#32, 0x3cc142e0#32, 0x3cc242e1#32,
      0x910d23e0#32, 0xf9430ff9#32, 0x9100e261#32, 0x52802702#32, 0x3d8123e0#32, 0x3d8127e1#32, 0xb904a3e8#32, 0x94000000#32, 0xf9417ff6#32, 0xf9417bf3#32, 0xf94002c8#32, 0xb4000068#32,
      0xaa1303e0#32, 0xd63f0100#32, 0xf94006c1#32, 0xb4000081#32, 0xf9400ac2#32, 0xaa1303e0#32, 0x94000000#32, 0xb1000a9f#32, 0x54000121#32, 0x3dc123e0#32, 0x3dc127e1#32, 0x53087eb4#32,
      0xb944a3e8#32, 0x3d816be0#32, 0x3d816fe1#32, 0xb905c3e8#32, 0x14000879#32, 0xf94087f3#32, 0xb100069f#32, 0x54000960#32, 0x3dc123e0#32, 0x3dc127e1#32, 0x910303e9#32, 0xb944a3e8#32,
      0x910d23e1#32, 0x52802702#32, 0x3c894120#32, 0x3c8a4121#32, 0x910303e9#32, 0x9102e120#32, 0xa91467f4#32, 0xb90153f5#32, 0xb90177e8#32, 0x94000000#32, 0x52800048#32, 0x911773e9#32,
      0xf94083ea#32, 0x391773e8#32, 0x911743e8#32, 0xf9408beb#32, 0xf902f3e9#32, 0xf940afe9#32, 0xf902fbe8#32, 0x52800108#32, 0xf90303e8#32, 0x3941c148#32, 0xb100053f#32, 0xf902ebf3#32,
      0xf902ffff#32, 0xf9003feb#32, 0xb900a7e8#32, 0xf9004fea#32, 0xf902f7ea#32, 0xf90307ff#32, 0xf9002ffb#32, 0x540032e0#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x24, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId 0, addend := 0 },
      { offset := 0x28, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId 0, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x10c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x138, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1a4, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin0000Atom_ok : checkSubCodeAtom decryptSignalAtom decWin0000Atom 0x0000 = true := by decide

@[expose] def decWin0690Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x0690 }, align := 4,
    bytes := [
      0xf942ebe2#32, 0x395773e5#32, 0x911343e0#32, 0xf9403fe3#32, 0xf9404fe4#32, 0x913303e1#32, 0x2a1f03e6#32, 0x94000000#32, 0xf9426be8#32, 0xb100091f#32, 0x540085e1#32, 0x90000008#32,
      0x910303fc#32, 0xf9400108#32, 0xf9402ffb#32, 0xf1000d1f#32, 0x54000763#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x1c, kind := .call26, target := .atom rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x34, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin0690Atom_ok : checkSubCodeAtom decryptSignalAtom decWin0690Atom 0x0690 = true := by decide

@[expose] def DecSignalPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (paOrig saOrig : Nat)
    (res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)) : SepProp :=
  match res with
  | .panic => ⌜False⌝
  | .err =>
    ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa
  | .ok (pt, c1, c2, c3) =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def ratchetDecAfterTryEval (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (tryRes : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match tryRes with
  | .panic => .panic
  | .err => .err
  | .ok (pt, sd'', remoteIk) =>
    match evalPeerIdentity entries chIdPeers rName with
    | none => .err
    | some peerOpt =>
      let trusted := match peerOpt with | none => true | some known => known == remoteIk
      if !trusted then .err
      else match sops.sessEnc [] (some sd'') with
        | none => .err
        | some serBs =>
          .ok (pt, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize,
               dirUpsert chSess (addressTextBytes rName rDev) serBs)

@[expose] def ratchetDecLoadedEval (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (curr : Option ProtoSessionData) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match curr with
  | none => .err
  | some sd =>
    let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
    if sessVer != sm.messageVersion.zeroExtend 32 then .err
    else ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess
      (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape)

theorem ratchetDecAfterTryEval_isPanic (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (tryRes : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)) :
    (ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess tryRes).isPanic =
      tryRes.isPanic := by
  cases tryRes with
  | panic => rfl
  | err => rfl
  | ok v =>
    rcases v with ⟨_, _, _⟩; dsimp only [ratchetDecAfterTryEval]
    cases evalPeerIdentity entries chIdPeers rName with
    | none => rfl
    | some po =>
      dsimp only; cases (!(match po with | none => true | some known => known == _)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> (try rfl); cases sops.sessEnc [] _ <;> rfl

theorem signalMessage_peek_ver (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block ptr dq sm addrs ⊢
      ⌜ptr.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗
      (ptsToU8 (ptr + 0x70#64) dq sm.messageVersion -∗ SignalMessageOwn block ptr dq sm addrs) := by
  unfold SignalMessageOwn; refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hbnd, hpad⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Rest := RustVecU8Own block ptr dq sm.pqRatchet ∗
    RustBoxSliceOwn block (ptr + 0x18#64) dq sm.ciphertext ∗
    RustBoxSliceOwn block (ptr + 0x28#64) dq sm.serialized ∗
    PublicKeyAt (ptr + 0x38#64) dq sm.senderRatchetKey ∗
    OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗
    ptsToU32 (ptr + 0x68#64) dq sm.counter ∗ ptsToU32 (ptr + 0x6c#64) dq sm.previousCounter ∗
    ptsTo (ptr + 0x71#64) dq pad
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗ Rest)
    (sepConj_mono_right _ (sepImp_intro ?_))
  dsimp only [Rest]; refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]; sep_perm

theorem peek_pollReadyVec_some (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (pt : List (BitVec 8)) :
    PollReadyVecResultOwn block p (some pt) ⊢
      ptsToU64 p .full resultOkNeg2Word ∗
      (ptsToU64 p .full resultOkNeg2Word -∗ PollReadyVecResultOwn block p (some pt)) := by
  unfold PollReadyVecResultOwn; refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨hbnd, htl⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 p .full resultOkNeg2Word ∗
      (RustVecU8Own block (p + 8#64) .full pt ∗ ptsTo (p + 32#64) .full tail16))
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hbnd, htl⟩, emp_sepConj]; sep_perm

theorem split_u64_zero_u32_pair (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) :=
  (ptsToU32_pair_u64 p 0#64).symm

theorem isVecCapWord_ne_neg123 {w : BitVec 64} (hw : IsVecCapWord w) :
    w ≠ (-3#64 : BitVec 64) ∧ w ≠ resultOkNeg2Word ∧ w + 1#64 ≠ 0#64 := by
  rcases hw with ⟨hne1, hne2, hne3⟩
  refine ⟨hne3, hne2, fun h1 => hne1 ?_⟩
  dsimp only [vecNoneNicheWord]; bv_omega

private theorem opt_drop_at_011c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0128#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x011c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_with_decSub decWin0000Atom 0x0000 0x011c hpl hctx decWin0000Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch _hdz
  · exit_dec_sub pl ctx 0x0128#64; sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps 1; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr decryptSignalAtom.id + 0x0128#64) hdrop hsp
      (by dsimp only [rC]; exact decSub_ret_eq pl decWin0000Atom 0x0000 0x0128 0x0128) (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

/-! ## 2. Shared `load_session` Copy/Drop (`+0x0090..+0x013c`) & `SessionNotFound` (`+0x0298`) -/

section
attribute [local irreducible] RustVecU8Own SessionStructureOwn OptSessionStructureOwn CliHwStorageInv
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CoinsState SignalProtocolErrorAnyOwn
  PollReadyVecResultOwn DecSpeVecOwn

theorem decSignalPost_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa sa : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (herr : res = .err) (hpa : paOrig ≤ pa) (hsa : saOrig ≤ sa) :
    PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
      m.Heap pa sa ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  dsimp only [DecSignalPost]; rw [herr]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ c3); refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

theorem decSignalPost_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {pt : List (BitVec 8)} {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa sa : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (hok : res = .ok (pt, c1, c2, c3)) (hpa : paOrig ≤ pa) (hsa : saOrig ≤ sa) :
    PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
      m.Heap pa sa ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  dsimp only [DecSignalPost]; rw [hok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

set_option maxHeartbeats 400000 in
theorem dec_load_copy_and_drop_from_0090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {spF futPtr sessPtr remotePtr sretPtr w610 w618 : BitVec 64}
    {w620 : BitVec 32} {rem pa sa : Nat} {mid36 tail312 : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : 32 + m.freeStackNeed ≤ rem) (hne3 : w610 ≠ (-3#64 : BitVec 64))
    (hmid : mid36.length = 36) (htl : tail312.length = 312)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x610#64) (hx27 : rb.x27 = sretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x20 = w610 →
      rOut.x21 = w620.zeroExtend 64 → rOut.x23 = spF + 0x610#64 → rOut.x25 = w618 →
      rOut.x27 = sretPtr → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x013c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2f0#64) 16 ∗
          ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full tail312 ∗
          Words36At (spF + 0x480#64) mid36 ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
          ptsToUninit (spF + 0x610#64) 368 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0090#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
        ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
        ptsToUninit (spF + 0x320#64) 0x2f0 ∗
        ptsToU64 (spF + 0x610#64) .full w610 ∗ ptsToU64 (spF + 0x618#64) .full w618 ∗
        ptsToU32 (spF + 0x620#64) .full w620 ∗ Words36At (spF + 0x624#64) mid36 ∗
        ptsTo (spF + 0x648#64) .full tail312 ∗
        BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hf_bnd; have _ := hrem
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  have h320_sp : ptsToUninit (spF + 0x320#64) 0x2f0 =
      (ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsToUninit (spF + 0x348#64) 312 ∗
        ptsToUninit (spF + 0x480#64) 16 ∗ ptsToUninit (spF + 0x490#64) 16 ∗
        ptsToUninit (spF + 0x4a0#64) 4 ∗ ptsToUninit (spF + 0x4a4#64) 0x16c) := by
    rw [ptsToUninit_add (m := 0x28) (n := 0x2c8) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 0x28#64) (m := 312) (n := 0x190) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 0x28#64) + 312#64) (m := 16) (n := 0x180) (by decide),
        ptsToUninit_add (addr := (((spF + 0x320#64) + 0x28#64) + 312#64) + 16#64) (m := 16) (n := 0x170) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x320#64) + 0x28#64) + 312#64) + 16#64) + 16#64) (m := 4) (n := 0x16c) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin0000Atom 0x0000 0x0090 hpl hctx decWin0000Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0000Atom.id 0x10c
  have hr : rb = { rb with sp := spF, x19 := spF + 0x610#64, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 hx27 ⊢; rw [hsp, hx19, hx27]
  rw [hr]; sym_steps 2; sym_branch hbr3
  · sym_steps 12
    have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
    have _ : spF + 0x648#64 ≠ 0#64 := by bv_omega
    have _ : (spF + 0x348#64).toNat + 312 ≤ (spF + 0x648#64).toNat := by bv_omega
    have _ := hsp_al
    sym_call (liftDecSymOk decWin0000Atom 0x0000 (memcpy_in_hrm .full tail312 hpl hctx))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    sym_steps 3; exit_dec_sub pl ctx 0x011c#64; sym_bind_regs rPreD
    refine opt_drop_at_011c (rb := rPreD) (rem := rem) hpl hctx hs.fut_drop_noop_ok hsp_al rfl
      (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
    rw [show rPreD.sp = spF from rfl]
    refine reaches_forget_boxed24 futPtr sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
    have _ := hfut_ne
    refine reaches_with_decSub decWin0000Atom 0x0000 0x0128 hpl hctx decWin0000Atom_ok rfl fun hsub2 hven2 => ?_
    have _ := hsub2; have _ := hven2 decWin0000Atom.id 0x138
    have hrD : rD = { rD with
        sp := spF, x19 := futPtr, x20 := w610, x21 := w620.zeroExtend 64,
        x22 := pl.atomAddr loadSessionFutVtAtom.id, x23 := spF + 0x610#64, x25 := w618, x27 := sretPtr } := by
      have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq
      have p21 := hcsD.x21_eq; have p22 := hcsD.x22_eq; have p23 := hcsD.x23_eq
      have p25 := hcsD.x25_eq; have p27 := hcsD.x27_eq
      cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p23 p25 p27 ⊢
      rw [p0, p19, p20, p21, p22, p23, p25, p27]
    rw [hrD]; sym_steps 1; sym_branch _hsz24; sym_steps 2
    sym_call (liftDecSymOk decWin0000Atom 0x0000 (dealloc_no_refund_in_hrm_ctx m futPtr 24 pa sa hpl hs.runtimeCtx hm))
    have hs2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step hs1 hcsD)) ‹CalleeSavedPreserved _ _›
    exit_dec_sub pl ctx 0x013c#64; sym_bind_regs rOut
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_forget_u64 (spF + 0x2f0#64) futPtr (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_forget_u64 (spF + 0x610#64) w610 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x618#64) w618 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x620#64) 4 (bs := leBytes32 w620) rfl
          (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_))
    refine reaches_forget_words36 (spF + 0x624#64) (bs := mid36) hmid
      (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x648#64) 312 htl (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_merge_uninit (spF + 0x2f0#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x610#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spF + 0x610#64) 16 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x610#64) 20 36 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x610#64) 56 312 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))
    exact Reaches.mono_pre
      (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_perm)
      (hk rOut rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))
  · exfalso; apply hne3; have heq : w610 + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hbr3; bv_omega

set_option maxHeartbeats 400000 in
theorem dec_session_not_found_at_0298 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR : Dfrac}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx19 : rb.x19 = remotePtr)
    (hx23 : rb.x23 = (rb0.sp - 3856#64) + 0x610#64) (hx27 : rb.x27 = sretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost rName.length ≤ pa' → sa - mallocSlotsCost rName.length ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0298#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_ne : spF + 0x610#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_24 : (spF + 0x610#64).toNat + 24 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hrName_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
  have _ := hspF_al; have _ := hs610_ne; have _ := hs610_al; have _ := hs610_24; have _ := hrName_max; have _ := hrem
  have _ := hrem_ne; have _ := hrem_al
  have h320_sp : ptsToUninit (spF + 0x320#64) 0xb80 =
      (ptsToUninit (spF + 0x320#64) 0x280 ∗ ptsToUninit (spF + 0x5a0#64) 16 ∗
        ptsToUninit (spF + 0x5b0#64) 16 ∗ ptsToUninit (spF + 0x5c0#64) 4 ∗
        ptsToUninit (spF + 0x5c4#64) 0x4c ∗ ptsToUninit (spF + 0x610#64) 24 ∗
        ptsToUninit (spF + 0x628#64) 1 ∗ ptsToUninit (spF + 0x629#64) 7 ∗
        ptsToUninit (spF + 0x630#64) 8 ∗ ptsToUninit (spF + 0x638#64) 8 ∗
        ptsToUninit (spF + 0x640#64) 0x860) := by
    rw [ptsToUninit_add (m := 0x280) (n := 0x900) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 0x280#64) (m := 16) (n := 0x8f0) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 0x280#64) + 16#64) (m := 16) (n := 0x8e0) (by decide),
        ptsToUninit_add (addr := (((spF + 0x320#64) + 0x280#64) + 16#64) + 16#64) (m := 4) (n := 0x8dc) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x320#64) + 0x280#64) + 16#64) + 16#64) + 4#64) (m := 0x4c) (n := 0x890) (by decide),
        ptsToUninit_add (addr := (((((spF + 0x320#64) + 0x280#64) + 16#64) + 16#64) + 4#64) + 0x4c#64) (m := 24) (n := 0x878) (by decide),
        ptsToUninit_add (addr := ((((((spF + 0x320#64) + 0x280#64) + 16#64) + 16#64) + 4#64) + 0x4c#64) + 24#64) (m := 1) (n := 0x877) (by decide),
        ptsToUninit_add (addr := (((((((spF + 0x320#64) + 0x280#64) + 16#64) + 16#64) + 4#64) + 0x4c#64) + 24#64) + 1#64) (m := 7) (n := 0x870) (by decide),
        ptsToUninit_add (addr := ((((((((spF + 0x320#64) + 0x280#64) + 16#64) + 16#64) + 4#64) + 0x4c#64) + 24#64) + 1#64) + 7#64) (m := 8) (n := 0x868) (by decide),
        ptsToUninit_add (addr := (((((((((spF + 0x320#64) + 0x280#64) + 16#64) + 16#64) + 4#64) + 0x4c#64) + 24#64) + 1#64) + 7#64) + 8#64) (m := 8) (n := 0x860) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp]
  refine reaches_materialize_uninit (spF + 0x629#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  dsimp only [CliAddressRef]; sym_open_inv as ⟨hrem_32⟩
  have _ : (remotePtr + 24#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  refine reaches_with_decSub decWin0200Atom 0x0200 0x098 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0200Atom.id 0xa0
  have hr : rb = { rb with sp := spF, x19 := remotePtr, x23 := spF + 0x610#64, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 hx23 hx27 ⊢; rw [hsp, hx19, hx23, hx27]
  rw [hr]; sym_steps 2
  sym_call (liftDecSymOk decWin0200Atom 0x0200
    (string_clone_vec_ok m remotePtr (spF + 0x610#64) dqR rName pa sa hs.runtime hs.runtimeCtx hm))
  have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sep_rw [relocHead_vecU8 m.Block rName (spF + 0x610#64) sretPtr (by bv_omega)]
  sym_open_inv as ⟨wVec, bsVec16, hwVec, hlVec16⟩
  have h618_sp : ptsTo ((spF + 0x610#64) + 8#64) .full bsVec16 =
      (ptsToU32 (spF + 0x618#64) .full (word32OfBytesLE bsVec16 0) ∗
        ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_word32 (spF + 0x618#64) (n := 12) hlVec16
  rw [h618_sp]; sym_steps 10
  let w630 := (shiftAtomPl pl decryptSignalAtom.id decWin0200Atom.id 0x0200).atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId
  let tail24 := (rDev :: pad7) ++ leBytes64 w630 ++ leBytes64 22#64
  have htl24 : tail24.length = 24 := by dsimp only [tail24]; simp [hpad7]
  let bs40 := bsVec16 ++ tail24
  have hl40 : bs40.length = 40 := by dsimp only [bs40]; simp [hlVec16, htl24]
  have h61c_pack : (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗
      ptsToU8 (spF + 0x628#64) .full ((BitVec.zeroExtend 64 rDev).truncate 8) ∗
      ptsTo (spF + 0x629#64) .full pad7 ∗
      ptsToU64 (spF + 0x630#64) .full w630 ∗ ptsToU64 (spF + 0x638#64) .full 22#64) =
      Words36At (spF + 0x61c#64) (bs40.drop 4) := by
    have htr : (BitVec.zeroExtend 64 rDev).truncate 8 = rDev := by bv_omega
    dsimp only [ptsToU8, ptsToU64]; rw [htr]
    have ha1 := (ptsTo_append (addr := spF + 0x628#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
    have ha2 := (ptsTo_append (addr := spF + 0x630#64) (dq := .full) (bs1 := leBytes64 w630) (bs2 := leBytes64 22#64) (by simp)).symm
    simp only [List.singleton_append, List.length_singleton, show (leBytes64 w630).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
    have ha3 := (ptsTo_append (addr := spF + 0x628#64) (dq := .full) (bs1 := rDev :: pad7) (bs2 := leBytes64 w630 ++ leBytes64 22#64) (by simp [hpad7])).symm
    simp only [List.length_cons, hpad7, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, ← List.append_assoc] at ha3
    have ha4 := (ptsTo_append (addr := spF + 0x61c#64) (dq := .full) (bs1 := bsVec16.drop 4) (bs2 := tail24) (by simp [hlVec16, htl24])).symm
    simp only [List.length_drop, hlVec16, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd] at ha4
    have hd4 : bs40.drop 4 = bsVec16.drop 4 ++ tail24 := by dsimp only [bs40]; rw [List.drop_append_of_le_length (by simp [hlVec16])]
    trans (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ (ptsTo (spF + 0x628#64) .full [rDev] ∗ ptsTo (spF + 0x629#64) .full pad7) ∗
      (ptsTo (spF + 0x630#64) .full (leBytes64 w630) ∗ ptsTo (spF + 0x638#64) .full (leBytes64 22#64)))
    · sep_perm
    · rw [ha1, ha2, show (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ ptsTo (spF + 0x628#64) .full (rDev :: pad7) ∗ ptsTo (spF + 0x630#64) .full (leBytes64 w630 ++ leBytes64 22#64)) =
          (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ (ptsTo (spF + 0x628#64) .full (rDev :: pad7) ∗ ptsTo (spF + 0x630#64) .full (leBytes64 w630 ++ leBytes64 22#64))) by sep_perm,
        ha3]; change ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ ptsTo (spF + 0x628#64) .full tail24 = _
      rw [ha4, ← hd4, ptsTo_eq_words36 (spF + 0x61c#64) (by simp [hl40])]
  refine reaches_apply_sub (Entails.of_eq h61c_pack) (by dsimp only [ptsToU8, ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 6; exit_dec_sub pl ctx 0x2344#64; sym_bind_regs rExit
  have hw5c0 : (0#32 : BitVec 32) = word32OfBytesLE ((bs40.drop 4).drop 32) 0 := by
    have hd36 : (bs40.drop 4).drop 32 = (leBytes64 22#64).drop 4 := by
      rw [List.drop_drop]; dsimp only [bs40, tail24]
      have hpre : (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630).length = 32 := by simp [hlVec16, hpad7]
      have hdl : (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630).drop 36 = [] := List.drop_eq_nil_of_le (by omega)
      rw [show bsVec16 ++ ((rDev :: pad7) ++ leBytes64 w630 ++ leBytes64 22#64) =
          (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630) ++ leBytes64 22#64 by simp [List.append_assoc],
        List.drop_append, hdl, hpre]; rfl
    rw [hd36]; decide
  conv in (ptsTo (spF + 1472#64) .full _) =>
    arg 3
    change leBytes32 0#32
    rw [hw5c0]
  refine reaches_forget_u64 (spF + 0x610#64) wVec (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE bsVec16 0)) rfl
      (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
      (reaches_forget_words36 (spF + 0x61c#64) (bs := bs40.drop 4) (by simp [hl40])
        (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
  refine reaches_merge_uninit (spF + 0x5c4#64) 0x4c 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (spF + 0x5c4#64) 0x54 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spF + 0x5c4#64) 0x58 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x5c4#64) 0x7c 0x860 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))
  have hrem_fold : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressRef]; rw [pure_eq_emp hrem_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrem_fold (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  have hw0_bs40 : word32OfBytesLE bsVec16 0 = word32OfBytesLE bs40 0 := by
    have hle : leBytes32 (word32OfBytesLE bsVec16 0) = leBytes32 (word32OfBytesLE bs40 0) := by
      dsimp only [bs40]
      rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hlVec16]),
          Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hlVec16, htl24])]
      simp [List.take_append_of_le_length (by simp [hlVec16] : 4 ≤ bsVec16.length)]
    simpa [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  have hbfi : evalBfiW32 rExit.x21 rExit.x20 = word32OfBytesLE bs40 0 := by
    rw [← hw0_bs40]
    refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bsVec16 0) rfl ?_
    dsimp only [rExit]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_true_of rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h24 : 8 + i < 32
    · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
        show i < 64 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
    · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
        show i < 64 by omega, show 8 + i < 64 by omega,
        BitVec.getLsbD_of_ge (word32OfBytesLE bsVec16 0) (8 + i) (by omega),
        decide_true, Bool.true_and]
  exact Reaches.mono_pre
    (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (dec_exit_at_2344 (rb := rExit) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (bs40 := bs40)
      (Frame := ((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) -∗
          RustVecU8Own m.Block sretPtr .full rName) ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)
      hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hwVec.2.2 hbfi (simdV10To15Eq_upd hs1)
      (by rw [show rExit.x25 = wVec from rfl]
          have happ := ptsTo_append (addr := sretPtr + 8#64) (dq := .full) (bs1 := bsVec16) (bs2 := tail24) (by simp [hlVec16, htl24])
          rw [show (bsVec16 : List (BitVec 8)).length = 16 from hlVec16,
              show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by bv_omega] at happ
          change (ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full (bsVec16 ++ tail24)) ∗ _ ⊢ Out
          rw [happ]
          let rest := CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame
          refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
            (((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) ∗
              ((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) -∗
                RustVecU8Own m.Block sretPtr .full rName)) ∗ ptsTo (sretPtr + 24#64) .full tail24) ∗ rest) ?_
          refine Entails.trans (sepConj_mono_left rest (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _))
            (spe_sessionNotFound_some_own m.Block sretPtr rName tail24 hsret_48 htl24))) ?_
          have hw := hwand pa1 sa1 hpa1 hsa1; unfold PollReadyVecResultOwn at hw
          exact Entails.trans (by dsimp only [rest]; sep_perm) hw))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt4a
