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
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetDecrypt2
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3b
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3c
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3

/-!
# `libsignal_cli_ratchet::decrypt_signal` Loaded Session & `try_decrypt` Dispatch (`Cli.RatchetDecrypt4b`)

Proves `dec_try_and_tail_from_0690` (`+0x0690 -> +0x1774 / +0x07bc`) and `dec_loaded_some_from_013c`
(`+0x013c -> +0x0858 / +0x0200 -> +0x07e0 / +0x0690`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent
  SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsToUninit_add ptsTo_append regsOwn sepConj_assoc sepConj_comm sepConj_emp
  sepConj_mono_left sepExists_intro)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptSessionStructureOwn ProtocolAddressOwn
  ProtoSessionData RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionStructureOwn
  SignalMessageOwn SignalProtocolErrorAnyOwn resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef DirOwn
  PollReadyVecResultOwn addressTextBytes CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (DirValidRead dirUpsert evalPeerIdentity
  identitiesDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self
  shiftAtomPl_symAddr_apply)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (SessionStructureCloneBounded
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost decryptSignalAtom
  evalTryDecryptWithState mallocPhysCost_le_linear mallocSlotsCost_le_const tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (memcpy_in_hrm ptsToU64_pair_eq pure_eq_emp
  reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq reaches_apply_sub
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref reaches_clean_ctx
  reaches_pers_extract)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (TryDecryptWithStateBounded
  cliAddressOwn_as_protocolAddr evalTryDecryptWithStateGen_whisper_eq
  evalTryDecryptWithState_ok_trExtract tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecArgSlots DecClosureEnv DecSavedRegs
  DecWakerCtx RatchetSmallPool SimdV10To15Eq liftDecAtomOk liftDecSymOk readSlice16_leBytes64_pair
  reaches_exit_decSub reaches_with_decSub sepImp_mp_swap simdV10To15Eq_step simdV10To15Eq_upd
  word64_leBytes64_pair_0 word64_leBytes64_pair_8)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (DecExitPost Words36At ptsTo_eq_words36)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (dec_inline_session_clone)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (DecSpeVecOwn DecSpillSlots)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3b (dec_fail_from_0858 dec_try_err_at_1774
  dec_ver_mismatch_at_07e0 peek_speAny_word0)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3c (decArgSlots_u64 reaches_forget_words36)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3 (dec_store_tail_from_07bc)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (DecSignalPost decSignalPost_err decSignalPost_ok
  decWin0000Atom decWin0000Atom_ok decWin0690Atom decWin0690Atom_ok isVecCapWord_ne_neg123
  peek_pollReadyVec_some ratchetDecAfterTryEval ratchetDecAfterTryEval_isPanic ratchetDecLoadedEval
  signalMessage_peek_ver split_u64_zero_u32_pair)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30

section
attribute [local irreducible] RustVecU8Own SessionStructureOwn OptSessionStructureOwn CliHwStorageInv
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef DirOwn CoinsState
  SignalProtocolErrorAnyOwn PollReadyVecResultOwn DecSpeVecOwn DecSignalPost

private theorem dec_restore_remote_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa2 sa2 : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (herr : res = .err) (hpa2 : paOrig ≤ pa2) (hsa2 : saOrig ≤ sa2) :
    PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗
      (CliAddressRef m.Block remotePtr dqR rName rDev -∗
          CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  let rest := PollReadyVecResultOwn m.Block sretPtr none ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 .full c1 ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
    CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2
  refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
    (CliAddressRef m.Block remotePtr dqR rName rDev ∗
      (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
  exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
    (Entails.trans (by dsimp only [rest]; sep_perm)
      (decSignalPost_err (c1 := c1) (c2 := c2) (c3 := c3) (np' := np') (tp' := tp') herr hpa2 hsa2))

/-! ## 3. `try_decrypt_with_state` Call (`+0x0690`) & Loaded Session Record (`+0x013c`) -/

set_option maxHeartbeats 400000 in
theorem dec_try_and_tail_from_0690 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortEnv abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64} {msgVer32 : BitVec 32}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd : ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (tryDecryptStackNeed m pops)
      (max 384 (max (160 + m.freeStackNeed)
        (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack)))) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsm_ne : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm_addrs : smAddrs = sm.addresses)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hloc_ne : localPtr ≠ 0#64) (hloc_al : localPtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_all : ∀ pt sd'' rik,
      evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', rik) →
      sops.sessSerBounded [] (some sd''))
    (htry_bnd : TryDecryptWithStateBounded F K pops sd sm rName lName tape)
    (hrik_all : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      ¬ sd.remoteIdentityPublic.isEmpty ∧ decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey)
    (hpanic_fs : (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape).isPanic = true → dqFs = .full)
    (hpa : tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa)
    (hsa : tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa)
    (hpa_orig : paOrig ≤ pa - (tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys)))
    (hsa_orig : saOrig ≤ sa - (tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots)))
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb) :
    let spF := rb0.sp - 3856#64
    let tryRes := evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape
    let subRes := ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess tryRes
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0690#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd) ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries dqFs entries ∗ m.Heap pa sa ∗ (if tryRes.isPanic then abortEnv else emp))
      (DecExitPost rb0 rem (DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig subRes)) := by
  intro spF tryRes subRes
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs4d0_ne : spF + 0x4d0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs4d0_al : (spF + 0x4d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hscc0_ne : spF + 0xcc0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hscc0_al : (spF + 0xcc0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hs4d0_ne; have _ := hs4d0_al; have _ := hs4d0_48
  have _ := hscc0_ne; have _ := hscc0_al; have _ := hsm_ne; have _ := hsm_al; have _ := hsm_addrs
  have _ := hrem_ne; have _ := hrem_al; have _ := hloc_ne; have _ := hloc_al
  have _ : tryDecryptStackNeed m pops ≤ rem := by omega
  have _ : tryDecryptPhysCost pops sm.ciphertext.length ≤ pa := by omega
  have _ : tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa := by omega
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  have h320_sp : ptsToUninit (spF + 0x320#64) 0x2b0 =
      (ptsToUninit (spF + 0x320#64) 0x1b0 ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x500#64) 0xd0) := by
    rw [ptsToUninit_add (m := 0x1b0) (n := 0x100) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 0x1b0#64) (m := 48) (n := 0xd0) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp]
  sep_rw [cliAddressOwn_as_protocolAddr m.Block remotePtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hrDev32⟩
  sep_rw [cliAddressOwn_as_protocolAddr m.Block localPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hlDev32⟩
  have hgen_eq := evalTryDecryptWithStateGen_whisper_eq F K pops sd sm
    rName rDev32 rDev lName lDev32 lDev tape hrDev32 hlDev32
  have hfold_abort :
      (fsEntries dqFs entries ∗ (if tryRes.isPanic then abortEnv else emp)) ⊢
      ((if tryRes.isPanic then abortPre else emp) ∗
        (if tryRes.isPanic then emp else fsEntries dqFs entries)) := by
    cases hp : tryRes.isPanic
    · simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp, emp_sepConj]; exact Entails.rfl
    · simp only [↓reduceIte, sepConj_emp]; rw [hpanic_fs hp, sepConj_comm]; exact habort entries
  refine reaches_apply_sub hfold_abort (by sep_frame; exact Entails.rfl) ?_
  dsimp only [tryRes]; rw [congrArg HrmEval.isPanic hgen_eq.symm]
  dsimp only [DecSpillSlots, DecClosureEnv]
  refine reaches_with_decSub decWin0690Atom 0x0690 0x000 hpl hctx decWin0690Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0690Atom.id 0x1c
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]; sym_steps 7
  sym_call (liftDecAtomOk decWin0690Atom 0x0690
    (htry (spF + 0x4d0#64) (spF + 0xcc0#64) remotePtr localPtr smPtr nextPtr
      dqR dqL dqSm dqTape sd sm smAddrs .whisper 0#64 rName rDev32 lName lDev32 tape pa sa))
  have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
  simp only [hgen_eq]
  cases htd : evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape with
  | panic =>
    dsimp only; exact reaches_contradict_false (by sep_cancel)
  | err =>
    have hsub_err : subRes = .err := by dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd]
    simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym_open_inv as ⟨pa1, sa1, sdErr, np', tp', hpa1, hsa1⟩
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block remotePtr dqR rName rDev32)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)]
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block localPtr dqL lName lDev32)
      (CliAddressOwn m.Block localPtr dqL lName lDev)]
    conv in (PollReadyVecResultOwn m.Block (spF + 0x4d0#64) none) =>
      unfold PollReadyVecResultOwn; dsimp only
    sep_rw [peek_speAny_word0 m.Block (spF + 0x4d0#64) hs4d0_48]
    sym_open_inv as ⟨w0, bs40, hw0, hl40⟩
    sym_steps 2; sym_branch hne2
    · exit_dec_sub pl ctx 0x1774#64; sym_bind_regs r1774
      (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
      exact Reaches.mono_pre
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [DecSpillSlots, DecClosureEnv, spF]; sep_perm)
        (dec_try_err_at_1774 m hproto (rb := r1774) (pa := pa1) (sa := sa1)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (w0 := w0) (msgVer32 := msgVer32) (curr := some sd) (sdErr := sdErr) (bs40 := bs40)
          (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries)
          hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48 (by omega) (by omega)
          hw0 hl40 rfl rfl (simdV10To15Eq_upd hs1)
          fun pa2 sa2 hpa2 hsa2 =>
            Entails.trans (by sep_perm)
              (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := np') (tp' := tp')
                (pa := pa2) (sa := sa2) hsub_err (by omega) (by omega)))
    · exfalso; apply hw0.1; have heq : w0 + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne2
      dsimp only [resultOkNeg2Word]; bv_omega
  | ok val =>
    rcases val with ⟨pt, sd'', remoteIk⟩
    simp only [show (HrmEval.ok (pt, sd'', remoteIk)).isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
    obtain ⟨tr, htr_ok, rfl, hrik_eq⟩ := evalTryDecryptWithState_ok_trExtract htd
    obtain ⟨hrik_ne0, hrik_dec0⟩ := hrik_all _ _ htr_ok
    have hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty := by rw [hrik_eq]; exact hrik_ne0
    have hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok tr.remoteIdentityKey := by
      rw [hrik_eq]; exact hrik_dec0
    have hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63 := by rw [hrik_eq]; exact htry_bnd.2.1
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block remotePtr dqR rName rDev32)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)]
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block localPtr dqL lName lDev32)
      (CliAddressOwn m.Block localPtr dqL lName lDev)]
    sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
    sep_rw [peek_pollReadyVec_some m.Block (spF + 0x4d0#64) pt]
    rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id)
      (subId := decWin0690Atom.id) (startOff := 0x0690) (sym := maxLogLevelFilterSym)]
    dsimp only [maxLogLevelFilterSym]
    sym_steps 2; sym_branch _hne2; sym_steps 5; sym_branch _hlog_lo
    exit_dec_sub pl ctx 0x07bc#64; sym_bind_regs r07bc
    sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x4d0#64) .full resultOkNeg2Word)
      (PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt))]
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    exact Reaches.mono_pre
      (by dsimp only [DecSpillSlots, DecClosureEnv, spF]; sep_perm)
      (dec_store_tail_from_07bc m hproto hs (rb := r07bc) (pa := pa1) (sa := sa1) (paOrig := paOrig) (saOrig := saOrig)
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (msgVer32 := msgVer32) (dqR := dqR) (dqFs := dqFs) (entries := entries)
        (rName := rName) (rDev := rDev) (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSess := chSess)
        (sd := sd) (sd'' := sd'') (pt := pt) (remoteIk := tr.remoteIdentityKey)
        (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗
            CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl)
        hpl hctx hm hsp0 hf_le (by omega) hsret_al hsret_48 hrem_ne hrem_al hid_80 hrName_le
        hdvr_id hch_peers hch_sess (hser_all pt sd'' _ htd) hrik_ne hrik_dec hrik_63 (by omega) (by omega) (by omega) (by omega)
        rfl rfl rfl (simdV10To15Eq_upd hs1)
        (by cases hpeer : evalPeerIdentity entries chIdPeers rName with
            | none =>
              have hsub_err : subRes = .err := by dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]
              intro pa2 sa2 hpa2 hsa2; exact dec_restore_remote_err hsub_err hpa2 hsa2
            | some peerOpt =>
              let trusted := match peerOpt with | none => true | some known => known == tr.remoteIdentityKey
              change (if (!trusted) = true then _ else _)
              cases htr : trusted with
              | false =>
                have hnt : (!trusted) = true := by rw [htr]; rfl
                have hsub_err : subRes = .err := by
                  dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]; dsimp only
                  change (if (!trusted) = true then _ else _) = _; rw [hnt]; rfl
                simp only [Bool.not_false, ↓reduceIte]
                intro pa2 sa2 hpa2 hsa2; exact dec_restore_remote_err hsub_err hpa2 hsa2
              | true =>
                have hnt : (!trusted) = false := by rw [htr]; rfl
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hsess : sops.sessEnc [] (some sd'') with
                | none =>
                  have hsub_err : subRes = .err := by
                    dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]; dsimp only
                    change (if (!trusted) = true then _ else _) = _; rw [hnt]
                    simp only [Bool.false_eq_true, ↓reduceIte, hsess]
                  intro pa2 sa2 _ _ hpa2 hsa2; exact dec_restore_remote_err hsub_err hpa2 hsa2
                | some serBs =>
                  have hsub_ok : subRes = .ok (pt, chIdOwn,
                      dirUpsert chIdPeers rName tr.remoteIdentityKey.publicKey.serialize,
                      dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
                    dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]; dsimp only
                    change (if (!trusted) = true then _ else _) = _; rw [hnt]
                    simp only [Bool.false_eq_true, ↓reduceIte, hsess]
                  intro pa2 sa2 hpa2 hsa2
                  let rest := PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
                    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                    CliAddressOwn m.Block localPtr dqL lName lDev ∗
                    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                      (dirUpsert chIdPeers rName tr.remoteIdentityKey.publicKey.serialize) ∗
                    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
                      (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                    CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2
                  refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                    (CliAddressRef m.Block remotePtr dqR rName rDev ∗
                      (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
                  exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
                    (Entails.trans (by dsimp only [rest]; sep_perm)
                      (decSignalPost_ok (np' := np') (tp' := tp') (pa := pa2) (sa := sa2) hsub_ok hpa2 hsa2))))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt4b
