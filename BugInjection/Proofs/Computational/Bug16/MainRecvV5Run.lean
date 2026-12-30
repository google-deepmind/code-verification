/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5.Arm64Bridge
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.MainRun1a
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta

/-!
# ProofLib V5 `libsignal_cli::run` `Call::Recv` Dirty-Session Error Path (`Bug16.MainRecvV5Run`)

Verifies clean `libsignal_cli::run` (`cliRunAtom`) on the `Call::Recv` `3#8 :: body` prekey path
against an abstract `handshakeDecryptPrekeySym` contract that eagerly writes `dirtyTree` to disk
and updates `sessions` to `[(addressTextBytes rName rDev, serBytes)]` before returning `Err`.
Reuses `MainRun1a`, `MainRun1b`, `MainRun1`, and `MainRunRecv1`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug16.MainRecvV5Run

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Qp Entails AbiSpec AbiCallOk MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  fdCredit fsTreeOwn stdoutStream stderrStream
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Pure (leBytes128_word128OfBytesLE leBytes64_word64OfBytesLE)
open VerifiedLibraries.Mallocng (MallocngIface)
open ProofLib.V4 (AllocaId Val wpOps V4CallSpec)
open ProofLib.Arm64.V5
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap utf8Validate)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt)
open LibsignalBinary.Proofs.Cli.StoresDropRec (cli_drop_glue_pre_key_signal_message_atom_ok)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes parseCliAddress CliAddressOwn DirOwn StoresOwn CliCallOwn CliRunResultOwn
  PreKeySignalMessageOwn PreKeySignalMessageOptOwn PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (pksmTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (pksmTryFromSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes resolveOwnAddress? CliMainRunLeafDeps VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (storesOwn_split7 storesOwn_unsplit7)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (
  leBytes64_readSlice0 ptsTo_join_slice128 pksmOwn_detach pksmOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunHintsSplit runSymAddr runSymAddr_callee runSymAddr_sym runWpBlock runWpOps RunAbOk
  abiCallOk_of_run_wpBlock runRegsOfGprs runRegsOfSret runRegsOfSretAtSp
  run_wp_abi_0 run_wp_abi_sret run_wp_abi_sret_atSp run_ab0_add_ne_zero)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l exists_intro_r bupd_elim_l bupd_elim_2 bupd_elim_3 bupd_elim_5
  elimBupd_runWpBlock_of_head_ok bupd_forget_bytes bupd_forget_u64
  cliAddressOwn_split_w128 cliAddressOwn_of_w128 bupd_cliAddressOwn_to_drop_hdr
  dqHalf cliAddressOwn_borrow_half bupd_cliAddressOwn_rejoin_half word64_readSlice0_eq)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  hrm_to_main_data1 run_b0_entry_ok run_b22_dispatch_recv_ok)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (run_b102_ok)
open GeneratedLean.VDec.CliV5MainRunDecomp (cliRun_cc)

/-! ## 1. Abstract Dirty-Prekey & `cliRun` Specifications -/

/-- Generic `AbiSpec` for a mutated `libsignal_cli_handshake::decrypt_prekey` that eagerly writes
`dirtyTree` and appends `(addressTextBytes rName rDev, serBytes)` to `sessions` before returning
`Poll::Ready(Err)`. -/
@[expose] def dirtyDecryptPrekeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr : BitVec 64)
    (dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (tree dirtyTree : FsTree) (serBytes outBs errBs : List (BitVec 8))
    (decPhys decSlots decStack physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := decStack
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
      rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧ rb.x7 = opkPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧
      idPtr.toNat + 80 ≤ 2 ^ 64 ∧ opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧
      spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧ kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧
      kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      decPhys ≤ physAvail ∧ decSlots ≤ slotsAvail⌝ ∗
    ptsTo rb.sp .full
      (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
    ptsToUninit sretPtr 48 ∗
    PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 dqIdOwn [] ∗
    DirOwn m.Block (idPtr + 40#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id)
      10 dqIdPeers [] ∗
    DirOwn m.Block spkPtr
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
      15 dqSpk [] ∗
    DirOwn m.Block kpkPtr
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      23 dqOt [] ∗
    DirOwn m.Block (kpkPtr + 40#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
      26 dqLr [] ∗
    DirOwn m.Block sessPtr (pl.atomAddr LibsignalBinary.Generated.Cli.cst8Atom.id) 8 .full [] ∗
    openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
    fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail
  post := fun rb _ =>
    let addrTxt := addressTextBytes rName rDev
    ∃ₛ paF saF : Nat,
      ⌜physAvail - decPhys ≤ paF ∧ slotsAvail - decSlots ≤ saF⌝ ∗
      ptsTo rb.sp .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
          leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
          leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
      PollReadyVecResultOwn m.Block sretPtr none ∗
      PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 dqIdOwn [] ∗
      DirOwn m.Block (idPtr + 40#64)
        (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id)
        10 dqIdPeers [] ∗
      DirOwn m.Block spkPtr
        (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
        15 dqSpk [] ∗
      DirOwn m.Block kpkPtr
        (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
        23 dqOt [] ∗
      DirOwn m.Block (kpkPtr + 40#64)
        (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
        26 dqLr [] ∗
      DirOwn m.Block sessPtr (pl.atomAddr LibsignalBinary.Generated.Cli.cst8Atom.id) 8 .full
        [(addrTxt, serBytes)] ∗
      openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
      fsTreeOwn .full dirtyTree ∗ m.Heap paF saF

/-- Stack budget for `dirtyCliRunRecvSpec`. -/
@[expose] def dirtyCliRunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (tryFromStack decStack : Nat) : Nat :=
  10832 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    tryFromStack + decStack

/-- Physical heap budget for `dirtyCliRunRecvSpec`. -/
@[expose] def dirtyCliRunPhys (tryFromPhys decPhys : Nat) : Nat :=
  DIR_GET_PHYS + 1200040 + tryFromPhys + decPhys

/-- VA-slot budget for `dirtyCliRunRecvSpec`. -/
@[expose] def dirtyCliRunSlots (tryFromSlots decSlots : Nat) : Nat :=
  DIR_GET_SLOTS + 32 + tryFromSlots + decSlots

/-- `AbiSpec` for clean `cliRunAtom` on the `Call::Recv` `3#8 :: body` dirty-session error path. -/
@[expose] def dirtyCliRunRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (tryFromPhys tryFromSlots tryFromStack : Nat)
    (decPhys decSlots decStack : Nat)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqTape : Dfrac) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (tree dirtyTree : FsTree) (body tape outBs errBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := dirtyCliRunStack m tryFromStack decStack
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = callPtr ∧ rb.x2 = storesPtr ∧
      rb.x3 = inputPtr ∧ rb.x4 = BitVec.ofNat 64 (3#8 :: body).length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
      storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
      inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
      (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
      dirtyCliRunPhys tryFromPhys decPhys ≤ physAvail ∧
      dirtyCliRunSlots tryFromSlots decSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
    StoresOwn pl m.Block storesPtr .full {} ∗
    ptsTo inputPtr dqIn (3#8 :: body) ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
    fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - dirtyCliRunPhys tryFromPhys decPhys ≤ pa ∧
        slotsAvail - dirtyCliRunSlots tryFromSlots decSlots ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr none ∗
      ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inputPtr dqIn (3#8 :: body) ∗
      CoinsState pl dqTape nextPtr tape ∗
      CliHwStorageInv pl ∗
      openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
      fsTreeOwn .full dirtyTree ∗ m.Heap pa sa

#derive_abi_frames dirtyCliRunRecvSpec

/-! ## 2. Pure Byte-Layout Helpers for `B77`, `B78`, and `B80` -/

private theorem bupd_forget_u128 (p : BitVec 64) (w : BitVec 128) :
    ptsToU128 p .full w ⊢ |==> ptsToUninit p 16 :=
  bupd_forget_bytes p (leBytes128 w) (by simp)

private theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h1 := leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (by omega : bs.length ≤ 16)] using h1

private theorem ptsTo_u64_slice {p : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hlen : off + 8 ≤ bs.length) :
    ptsTo p .full (AtomSep.Pure.readSlice bs off 8) =
      ptsToU64 p .full (word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0) := by
  unfold ptsToU64
  have h8 : (AtomSep.Pure.readSlice bs off 8).length = 8 := by
    unfold AtomSep.Pure.readSlice; simp [List.length_take]; omega
  have h := leBytes64_word64OfBytesLE (xs := AtomSep.Pure.readSlice bs off 8) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (by omega : (AtomSep.Pure.readSlice bs off 8).length ≤ 8)] at h
  rw [h]

private theorem ptsTo_u128_slice {p : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hlen : off + 16 ≤ bs.length) :
    ptsTo p .full (AtomSep.Pure.readSlice bs off 16) =
      ptsToU128 p .full (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) := by
  unfold ptsToU128
  have h16 : (AtomSep.Pure.readSlice bs off 16).length = 16 := by
    unfold AtomSep.Pure.readSlice; simp [List.length_take]; omega
  rw [leBytes128_word128_exact h16]

private theorem ptsTo_split_seg {p : BitVec 64} {bs : List (BitVec 8)} {off k n : Nat}
    (hbnd : p.toNat + (k + n) ≤ 2 ^ 64) (hlen : off + k + n ≤ bs.length) :
    ptsTo p .full (AtomSep.Pure.readSlice bs off (k + n)) =
      (ptsTo p .full (AtomSep.Pure.readSlice bs off k) ∗
        ptsTo (p + BitVec.ofNat 64 k) .full (AtomSep.Pure.readSlice bs (off + k) n)) := by
  have happ : AtomSep.Pure.readSlice bs off (k + n) =
      AtomSep.Pure.readSlice bs off k ++ AtomSep.Pure.readSlice bs (off + k) n := by
    unfold AtomSep.Pure.readSlice
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  have hlk : (AtomSep.Pure.readSlice bs off k).length = k := by
    unfold AtomSep.Pure.readSlice; simp [List.length_take]; omega
  have hln : (AtomSep.Pure.readSlice bs (off + k) n).length = n := by
    unfold AtomSep.Pure.readSlice; simp [List.length_take]; omega
  rw [happ, ptsTo_append (by omega), hlk]

/-- Splits 248 bytes at `src` into the exact `B77`/`B78` read layout:
`8, 8, 16, 16, 8, 16×12` (`56 + 192 = 248`). -/
private theorem ptsTo_split_248_b77 {src : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : src.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    ptsTo src .full bs ⊢
      ptsToU64 src .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU64 (src + 8#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0) ∗
      ptsToU128 (src + 16#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) ∗
      ptsToU128 (src + 32#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0) ∗
      ptsToU64 (src + 48#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 48 8) 0) ∗
      ptsToU128 (src + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (src + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (src + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (src + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗
      ptsToU128 (src + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
      ptsToU128 (src + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗
      ptsToU128 (src + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
      ptsToU128 (src + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗
      ptsToU128 (src + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
      ptsToU128 (src + 200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗
      ptsToU128 (src + 216#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
      ptsToU128 (src + 232#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0) := by
  have hfull : bs = AtomSep.Pure.readSlice bs 0 248 := by
    unfold AtomSep.Pure.readSlice; simp [List.take_of_length_le (by omega : bs.length ≤ 248)]
  conv_lhs => rw [hfull]
  have step : ∀ (o k n : Nat), o + k + n = 248 →
      ptsTo (src + BitVec.ofNat 64 o) .full (AtomSep.Pure.readSlice bs o (k + n)) =
        (ptsTo (src + BitVec.ofNat 64 o) .full (AtomSep.Pure.readSlice bs o k) ∗
         ptsTo (src + BitVec.ofNat 64 (o + k)) .full (AtomSep.Pure.readSlice bs (o + k) n)) := fun o k n heq => by
    rw [ptsTo_split_seg (by bv_omega) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 : ptsTo src .full (AtomSep.Pure.readSlice bs 0 (8 + 240)) =
      (ptsTo src .full (AtomSep.Pure.readSlice bs 0 8) ∗
       ptsTo (src + 8#64) .full (AtomSep.Pure.readSlice bs 8 240)) :=
    ptsTo_split_seg (by omega) (by omega)
  change ptsTo src .full (AtomSep.Pure.readSlice bs 0 (8 + 240)) ⊢ _
  rw [h0, step 8 8 232 rfl, step 16 16 216 rfl, step 32 16 200 rfl, step 48 8 192 rfl,
    step 56 16 176 rfl, step 72 16 160 rfl, step 88 16 144 rfl, step 104 16 128 rfl,
    step 120 16 112 rfl, step 136 16 96 rfl, step 152 16 80 rfl, step 168 16 64 rfl,
    step 184 16 48 rfl, step 200 16 32 rfl, step 216 16 16 rfl]
  rw [ptsTo_u64_slice (by omega), ptsTo_u64_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u64_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega)]
  exact Entails.rfl

/-- Re-chunks `200` bytes at `dst` (`ab 0 + 6000#64`) from `B78`'s store layout (`8, 16×12`)
into `B78`'s load layout (`16×12, 8`). -/
private theorem ptsTo_rechunk_200_b78 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : dst.toNat + 200 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 48 8) 0) ∗
      ptsToU128 (dst + 8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (dst + 24#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (dst + 40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (dst + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗
      ptsToU128 (dst + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
      ptsToU128 (dst + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗
      ptsToU128 (dst + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
      ptsToU128 (dst + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗
      ptsToU128 (dst + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
      ptsToU128 (dst + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗
      ptsToU128 (dst + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
      ptsToU128 (dst + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0)) ⊢
      ptsToU128 dst .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0) ∗
      ptsToU128 (dst + 16#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 16) 0) ∗
      ptsToU128 (dst + 32#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0) ∗
      ptsToU128 (dst + 48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 16) 0) ∗
      ptsToU128 (dst + 64#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 112 16) 0) ∗
      ptsToU128 (dst + 80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 128 16) 0) ∗
      ptsToU128 (dst + 96#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 144 16) 0) ∗
      ptsToU128 (dst + 112#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 160 16) 0) ∗
      ptsToU128 (dst + 128#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 176 16) 0) ∗
      ptsToU128 (dst + 144#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 192 16) 0) ∗
      ptsToU128 (dst + 160#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 208 16) 0) ∗
      ptsToU128 (dst + 176#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 224 16) 0) ∗
      ptsToU64 (dst + 192#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 240 8) 0) := by
  have step : ∀ (o k n : Nat), o + k + n = 200 →
      ptsTo (dst + BitVec.ofNat 64 o) .full (AtomSep.Pure.readSlice bs (48 + o) (k + n)) =
        (ptsTo (dst + BitVec.ofNat 64 o) .full (AtomSep.Pure.readSlice bs (48 + o) k) ∗
         ptsTo (dst + BitVec.ofNat 64 (o + k)) .full (AtomSep.Pure.readSlice bs (48 + o + k) n)) := fun o k n heq => by
    rw [ptsTo_split_seg (by bv_omega) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  have hL : ptsTo dst .full (AtomSep.Pure.readSlice bs 48 200) =
      (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 48 8) 0) ∗
        ptsToU128 (dst + 8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
        ptsToU128 (dst + 24#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
        ptsToU128 (dst + 40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
        ptsToU128 (dst + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗
        ptsToU128 (dst + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
        ptsToU128 (dst + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗
        ptsToU128 (dst + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
        ptsToU128 (dst + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗
        ptsToU128 (dst + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
        ptsToU128 (dst + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗
        ptsToU128 (dst + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
        ptsToU128 (dst + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0)) := by
    have h0 := ptsTo_split_seg (p := dst) (bs := bs) (off := 48) (k := 8) (n := 192) (by omega) (by omega)
    rw [h0, step 8 16 176 rfl, step 24 16 160 rfl, step 40 16 144 rfl, step 56 16 128 rfl,
      step 72 16 112 rfl, step 88 16 96 rfl, step 104 16 80 rfl, step 120 16 64 rfl,
      step 136 16 48 rfl, step 152 16 32 rfl, step 168 16 16 rfl]
    rw [ptsTo_u64_slice (by omega),
      ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
      ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
      ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
      ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega)]
  have hR : ptsTo dst .full (AtomSep.Pure.readSlice bs 48 200) =
      (ptsToU128 dst .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0) ∗
        ptsToU128 (dst + 16#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 16) 0) ∗
        ptsToU128 (dst + 32#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0) ∗
        ptsToU128 (dst + 48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 16) 0) ∗
        ptsToU128 (dst + 64#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 112 16) 0) ∗
        ptsToU128 (dst + 80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 128 16) 0) ∗
        ptsToU128 (dst + 96#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 144 16) 0) ∗
        ptsToU128 (dst + 112#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 160 16) 0) ∗
        ptsToU128 (dst + 128#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 176 16) 0) ∗
        ptsToU128 (dst + 144#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 192 16) 0) ∗
        ptsToU128 (dst + 160#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 208 16) 0) ∗
        ptsToU128 (dst + 176#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 224 16) 0) ∗
        ptsToU64 (dst + 192#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 240 8) 0)) := by
    have h0 := ptsTo_split_seg (p := dst) (bs := bs) (off := 48) (k := 16) (n := 184) (by omega) (by omega)
    rw [h0, step 16 16 168 rfl, step 32 16 152 rfl, step 48 16 136 rfl, step 64 16 120 rfl,
      step 80 16 104 rfl, step 96 16 88 rfl, step 112 16 72 rfl, step 128 16 56 rfl,
      step 144 16 40 rfl, step 160 16 24 rfl, step 176 16 8 rfl]
    rw [ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
      ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
      ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
      ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
      ptsTo_u64_slice (by omega)]
  rw [← hL, hR]
  exact Entails.rfl

/-- Joins `B80`'s store layout (`8, 8, 16×14, 8`) back into `ptsTo dst .full bs` (`248` bytes). -/
private theorem ptsTo_join_248_b80 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : dst.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU64 (dst + 8#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0) ∗
      ptsToU128 (dst + 16#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) ∗
      ptsToU128 (dst + 32#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0) ∗
      ptsToU128 (dst + 48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0) ∗
      ptsToU128 (dst + 64#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 16) 0) ∗
      ptsToU128 (dst + 80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0) ∗
      ptsToU128 (dst + 96#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 16) 0) ∗
      ptsToU128 (dst + 112#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 112 16) 0) ∗
      ptsToU128 (dst + 128#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 128 16) 0) ∗
      ptsToU128 (dst + 144#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 144 16) 0) ∗
      ptsToU128 (dst + 160#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 160 16) 0) ∗
      ptsToU128 (dst + 176#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 176 16) 0) ∗
      ptsToU128 (dst + 192#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 192 16) 0) ∗
      ptsToU128 (dst + 208#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 208 16) 0) ∗
      ptsToU128 (dst + 224#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 224 16) 0) ∗
      ptsToU64 (dst + 240#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 240 8) 0)) ⊢
      ptsTo dst .full bs := by
  have hfull : bs = AtomSep.Pure.readSlice bs 0 248 := by
    unfold AtomSep.Pure.readSlice; simp [List.take_of_length_le (by omega : bs.length ≤ 248)]
  conv_rhs => rw [hfull]
  have step : ∀ (o k n : Nat), o + k + n = 248 →
      ptsTo (dst + BitVec.ofNat 64 o) .full (AtomSep.Pure.readSlice bs o (k + n)) =
        (ptsTo (dst + BitVec.ofNat 64 o) .full (AtomSep.Pure.readSlice bs o k) ∗
         ptsTo (dst + BitVec.ofNat 64 (o + k)) .full (AtomSep.Pure.readSlice bs (o + k) n)) := fun o k n heq => by
    rw [ptsTo_split_seg (by bv_omega) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 := ptsTo_split_seg (p := dst) (bs := bs) (off := 0) (k := 8) (n := 240) (by omega) (by omega)
  change _ ⊢ ptsTo dst .full (AtomSep.Pure.readSlice bs 0 (8 + 240))
  rw [h0, step 8 8 232 rfl, step 16 16 216 rfl, step 32 16 200 rfl, step 48 16 184 rfl,
    step 64 16 168 rfl, step 80 16 152 rfl, step 96 16 136 rfl, step 112 16 120 rfl,
    step 128 16 104 rfl, step 144 16 88 rfl, step 160 16 72 rfl, step 176 16 56 rfl,
    step 192 16 40 rfl, step 208 16 24 rfl, step 224 16 8 rfl]
  rw [ptsTo_u64_slice (by omega), ptsTo_u64_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega),
    ptsTo_u128_slice (by omega), ptsTo_u128_slice (by omega), ptsTo_u64_slice (by omega)]
  exact Entails.rfl

private theorem ptsToU64_five_pack (p w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp [sepConj_assoc]

private theorem uninit_merge_2 {p : BitVec 64} {m n : Nat} (hmn : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) := by
  rw [ptsToUninit_add hmn]; exact Entails.rfl

/-! ## 3. Core `B62 → B63 → B64 → B77 → B78 → B79 → B80 → B102` Proof -/

private def uninitSegs (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit base n
  | n :: ns => ptsToUninit base n ∗ uninitSegs (base + BitVec.ofNat 64 n) ns

private theorem ptsToUninit_split_segs (base : BitVec 64) (tot : Nat) (ns : List Nat)
    (htot : tot < 2 ^ 64) (hsum : ns.sum = tot) (hns : ns ≠ []) :
    ptsToUninit base tot = uninitSegs base ns := by
  induction ns generalizing base tot with
  | nil => exact absurd rfl hns
  | cons n rest ih =>
    cases rest with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      subst hsum; rfl
    | cons m tl =>
      simp only [List.sum_cons] at hsum
      have h1 := ptsToUninit_add (addr := base) (m := n) (n := m + tl.sum) (by omega)
      have h2 := ih (base + BitVec.ofNat 64 n) (m + tl.sum) (by omega) (by simp only [List.sum_cons]) (by simp)
      rw [← hsum, h1, h2]; rfl

private theorem bupd_forget_u128_step {p : BitVec 64} {w : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) : (ptsToU128 p .full w ∗ P) ⊢ |==> (ptsToUninit p 16 ∗ Q) :=
  Entails.trans (sepConj_mono (bupd_forget_u128 p w) h)
    (LibsignalBinary.Proofs.Cli.MainRun1b.bupd_merge _ _)

private theorem bupd_forget_u64_step {p : BitVec 64} {w : BitVec 64} {P Q : SepProp}
    (h : P ⊢ |==> Q) : (ptsToU64 p .full w ∗ P) ⊢ |==> (ptsToUninit p 8 ∗ Q) :=
  Entails.trans (sepConj_mono (bupd_forget_u64 p w) h)
    (LibsignalBinary.Proofs.Cli.MainRun1b.bupd_merge _ _)

private theorem bupd_forget_uninit_step {p : BitVec 64} {n : Nat} {P Q : SepProp}
    (h : P ⊢ |==> Q) : (ptsToUninit p n ∗ P) ⊢ |==> (ptsToUninit p n ∗ Q) :=
  Entails.trans (sepConj_mono (AtomSep.bupd_intro _) h)
    (LibsignalBinary.Proofs.Cli.MainRun1b.bupd_merge _ _)

private theorem bupd_forget_call56 (callPtr : BitVec 64) (w0 : BitVec 64) (w1 w2 : BitVec 128)
    (tail16 : List (BitVec 8)) (htail16 : tail16.length = 16) :
    (ptsToU64 callPtr .full w0 ∗
      ptsToU128 (callPtr + 8#64) .full w1 ∗
      ptsToU128 (callPtr + 24#64) .full w2 ∗ ptsTo (callPtr + 40#64) .full tail16) ⊢
      |==> ptsToUninit callPtr 56 := by
  refine Entails.trans
    (bupd_forget_u64_step (bupd_forget_u128_step (bupd_forget_u128_step
      (bupd_forget_bytes (callPtr + 40#64) tail16 htail16))))
    (AtomSep.bupd_mono ?_)
  have hsp := ptsToUninit_split_segs callPtr 56 [8, 16, 16, 16] (by decide) (by decide) (by decide)
  simp only [uninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp
  rw [hsp]; sep_perm

private theorem bupd_forget_b672 (base : BitVec 64) (w0 w1 : BitVec 128) (w2 : BitVec 64) :
    (ptsToU128 base .full w0 ∗ ptsToU128 (base + 16#64) .full w1 ∗ ptsToU64 (base + 32#64) .full w2) ⊢
      |==> ptsToUninit base 40 := by
  refine Entails.trans
    (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u64 _ _)))
    (AtomSep.bupd_mono ?_)
  have hsp := ptsToUninit_split_segs base 40 [16, 16, 8] (by decide) (by decide) (by decide)
  simp only [uninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp
  rw [hsp]; sep_perm

private theorem bupd_forget_b992 (base : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 : BitVec 128) (w7 : BitVec 64)
    (w9 w10 w11 w12 w13 w14 w15 : BitVec 128) :
    (ptsToU128 base .full w0 ∗ ptsToU128 (base + 16#64) .full w1 ∗
      ptsToU128 (base + 32#64) .full w2 ∗ ptsToU128 (base + 48#64) .full w3 ∗
      ptsToU128 (base + 64#64) .full w4 ∗ ptsToU128 (base + 80#64) .full w5 ∗
      ptsToU128 (base + 96#64) .full w6 ∗ ptsToU64 (base + 112#64) .full w7 ∗
      ptsToUninit (base + 120#64) 8 ∗ ptsToU128 (base + 128#64) .full w9 ∗
      ptsToU128 (base + 144#64) .full w10 ∗ ptsToU128 (base + 160#64) .full w11 ∗
      ptsToU128 (base + 176#64) .full w12 ∗ ptsToU128 (base + 192#64) .full w13 ∗
      ptsToU128 (base + 208#64) .full w14 ∗ ptsToU128 (base + 224#64) .full w15) ⊢
      |==> ptsToUninit base 240 := by
  refine Entails.trans
    (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
      (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
        (bupd_forget_u128_step (bupd_forget_u64_step (bupd_forget_uninit_step
          (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
            (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
              (bupd_forget_u128 _ _))))))))))))))))
    (AtomSep.bupd_mono ?_)
  have hsp := ptsToUninit_split_segs base 240
    [16, 16, 16, 16, 16, 16, 16, 8, 8, 16, 16, 16, 16, 16, 16, 16] (by decide) (by decide) (by decide)
  simp only [uninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp
  rw [hsp]; sep_perm

private theorem bupd_forget_b5968 (base : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : BitVec 128) (w14 : BitVec 64) :
    (ptsToU128 base .full w0 ∗ ptsToU128 (base + 16#64) .full w1 ∗
      ptsToU128 (base + 32#64) .full w2 ∗ ptsToU128 (base + 48#64) .full w3 ∗
      ptsToU128 (base + 64#64) .full w4 ∗ ptsToU128 (base + 80#64) .full w5 ∗
      ptsToU128 (base + 96#64) .full w6 ∗ ptsToU128 (base + 112#64) .full w7 ∗
      ptsToU128 (base + 128#64) .full w8 ∗ ptsToU128 (base + 144#64) .full w9 ∗
      ptsToU128 (base + 160#64) .full w10 ∗ ptsToU128 (base + 176#64) .full w11 ∗
      ptsToU128 (base + 192#64) .full w12 ∗ ptsToU128 (base + 208#64) .full w13 ∗
      ptsToU64 (base + 224#64) .full w14) ⊢
      |==> ptsToUninit base 232 := by
  refine Entails.trans
    (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
      (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
        (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
          (bupd_forget_u128_step (bupd_forget_u128_step (bupd_forget_u128_step
            (bupd_forget_u128_step (bupd_forget_u128_step
              (bupd_forget_u64 _ _)))))))))))))))
    (AtomSep.bupd_mono ?_)
  have hsp := ptsToUninit_split_segs base 232
    [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8] (by decide) (by decide) (by decide)
  simp only [uninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp
  rw [hsp]; sep_perm

private theorem bupd_forget_b1232 (base : BitVec 64) (pkBytes : List (BitVec 8))
    (hbnd : base.toNat + 248 ≤ 2 ^ 64) (hpkLen : pkBytes.length = 248) :
    (ptsToU64 base .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 0 8) 0) ∗
     ptsToU64 (base + 8#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 8 8) 0) ∗
     ptsToU128 (base + 16#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 16 16) 0) ∗
     ptsToU128 (base + 32#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 32 16) 0) ∗
     ptsToU64 (base + 48#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 48 8) 0) ∗
     ptsToU128 (base + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 56 16) 0) ∗
     ptsToU128 (base + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 72 16) 0) ∗
     ptsToU128 (base + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 88 16) 0) ∗
     ptsToU128 (base + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 104 16) 0) ∗
     ptsToU128 (base + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 120 16) 0) ∗
     ptsToU128 (base + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 136 16) 0) ∗
     ptsToU128 (base + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 152 16) 0) ∗
     ptsToU128 (base + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 168 16) 0) ∗
     ptsToU128 (base + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 184 16) 0) ∗
     ptsToU128 (base + 200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 200 16) 0) ∗
     ptsToU128 (base + 216#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 216 16) 0) ∗
     ptsToU128 (base + 232#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 232 16) 0)) ⊢
    |==> ptsToUninit base 248 := by
  have hRe := ptsTo_rechunk_200_b78 (dst := base + 48#64) (bs := pkBytes) (by bv_omega) hpkLen
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hRe)))) ?_
  exact Entails.trans (ptsTo_join_248_b80 (dst := base) hbnd hpkLen) (bupd_forget_bytes base pkBytes hpkLen)

local macro "v5_step1" : tactic =>
  `(tactic| first | prog_pure | prog_load | prog_store)

local macro "v5_step10" : tactic =>
  `(tactic| (v5_step1; v5_step1; v5_step1; v5_step1; v5_step1;
             v5_step1; v5_step1; v5_step1; v5_step1; v5_step1))

set_option maxHeartbeats 600000 in
/-- Isolated `B78 → B79 → B80` byte-copy step with opaque frame `F`:
copies the 232-byte tail of `pkBytes` through `ab 0 + 5968..6200` into `ab 0 + 992..1232`,
forgets scratch slots `672:40`, `1232:248`, `5968:232`, and hands off to `B80`. -/
private theorem run_b78_to_b80_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (p0 p1 p2 p3 w0 w8 : BitVec 64) (pkBytes : List (BitVec 8)) (F : SepProp)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hpkLen : pkBytes.length = 248)
    (hW0Ne : (w0 + 1#64 == 0#64) = false)
    (h80 :
      (ptsToU128 (ab 0 + 992#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 128 16) 0) ∗
       ptsToU128 (ab 0 + 1008#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 144 16) 0) ∗
       ptsToU128 (ab 0 + 1024#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 160 16) 0) ∗
       ptsToU128 (ab 0 + 1040#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 176 16) 0) ∗
       ptsToU128 (ab 0 + 1056#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 192 16) 0) ∗
       ptsToU128 (ab 0 + 1072#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 208 16) 0) ∗
       ptsToU128 (ab 0 + 1088#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 224 16) 0) ∗
       ptsToU64 (ab 0 + 1104#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 240 8) 0) ∗
       ptsToUninit (ab 0 + 1112#64) 8 ∗
       ptsToU128 (ab 0 + 1120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 64 16) 0) ∗
       ptsToU128 (ab 0 + 1136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 80 16) 0) ∗
       ptsToU128 (ab 0 + 1152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 96 16) 0) ∗
       ptsToU128 (ab 0 + 1168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 112 16) 0) ∗
       ptsToU128 (ab 0 + 1184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 16 16) 0) ∗
       ptsToU128 (ab 0 + 1200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 32 16) 0) ∗
       ptsToU128 (ab 0 + 1216#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 48 16) 0) ∗
       ptsToUninit (ab 0 + 672#64) 40 ∗ ptsToUninit (ab 0 + 1232#64) 248 ∗
       ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 80
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3,
         .int .w64 (ab 0 + 1232#64), .int .w64 w0, .int .w64 w8]) :
    (ptsToU128 (ab 0 + 672#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 16 16) 0) ∗
     ptsToU128 (ab 0 + 688#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 32 16) 0) ∗
     ptsToU64 (ab 0 + 704#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 48 8) 0) ∗
     ptsToUninit (ab 0 + 992#64) 240 ∗
     ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 0 8) 0) ∗
     ptsToU64 (ab 0 + 1240#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 8 8) 0) ∗
     ptsToU128 (ab 0 + 1248#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 16 16) 0) ∗
     ptsToU128 (ab 0 + 1264#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 32 16) 0) ∗
     ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 48 8) 0) ∗
     ptsToU128 (ab 0 + 1288#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 56 16) 0) ∗
     ptsToU128 (ab 0 + 1304#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 72 16) 0) ∗
     ptsToU128 (ab 0 + 1320#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 88 16) 0) ∗
     ptsToU128 (ab 0 + 1336#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 104 16) 0) ∗
     ptsToU128 (ab 0 + 1352#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 120 16) 0) ∗
     ptsToU128 (ab 0 + 1368#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 136 16) 0) ∗
     ptsToU128 (ab 0 + 1384#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 152 16) 0) ∗
     ptsToU128 (ab 0 + 1400#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 168 16) 0) ∗
     ptsToU128 (ab 0 + 1416#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 184 16) 0) ∗
     ptsToU128 (ab 0 + 1432#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 200 16) 0) ∗
     ptsToU128 (ab 0 + 1448#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 216 16) 0) ∗
     ptsToU128 (ab 0 + 1464#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 232 16) 0) ∗
     ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 78
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3,
       .int .w64 (ab 0 + 1232#64), .int .w64 (ab 0 + 5968#64), .int .w64 w0, .int .w64 w8] := by
  have hRechunk := ptsTo_rechunk_200_b78 (dst := ab 0 + 6000#64) (bs := pkBytes) (by bv_omega) hpkLen
  have hF1232 := bupd_forget_b1232 (ab 0 + 1232#64) pkBytes (by bv_omega) hpkLen
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRechunk hF1232
  -- Generalize every readSlice word so whnf never unfolds BitVec/List slicing during B78 stepping
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 16 16) 0 = q16 at h80 hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 32 16) 0 = q32 at h80 hF1232 ⊢
  generalize word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 48 8) 0 = w48 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 56 16) 0 = q56 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 72 16) 0 = q72 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 88 16) 0 = q88 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 104 16) 0 = q104 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 120 16) 0 = q120 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 136 16) 0 = q136 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 152 16) 0 = q152 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 168 16) 0 = q168 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 184 16) 0 = q184 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 200 16) 0 = q200 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 216 16) 0 = q216 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 232 16) 0 = q232 at hRechunk hF1232 ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 48 16) 0 = r48 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 64 16) 0 = r64 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 80 16) 0 = r80 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 96 16) 0 = r96 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 112 16) 0 = r112 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 128 16) 0 = r128 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 144 16) 0 = r144 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 160 16) 0 = r160 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 176 16) 0 = r176 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 192 16) 0 = r192 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 208 16) 0 = r208 at h80 hRechunk ⊢
  generalize word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 224 16) 0 = r224 at h80 hRechunk ⊢
  generalize word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 240 8) 0 = r240 at h80 hRechunk ⊢
  -- Split ONLY 5968:232 for B78 half 1 (keep 992:240 whole!)
  v5_split_uninit (ab 0 + 5968#64) into [16, 16, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  unfold ptsToU64 ptsToU128
  dsimp only [runWpBlock]; prog_enter
  -- Step exact 81 ops (lines 3..83 of B78, stopping right before load .w128 at 6032)
  v5_ipm_do (v5_step10; v5_step10; v5_step10; v5_step10;
             v5_step10; v5_step10; v5_step10; v5_step10; v5_step1)
  -- Rechunk ab 0 + 6000..6200 from (8, 16x12) into (16x12, 8)
  dsimp only [Val.encodeLE, Val.as64, Val.as128]
  refine Entails.trans (by unfold ptsToU64 ptsToU128; sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 6000#64) .full w48 ∗
         ptsToU128 (ab 0 + 6008#64) .full q56 ∗
         ptsToU128 (ab 0 + 6024#64) .full q72 ∗
         ptsToU128 (ab 0 + 6040#64) .full q88 ∗
         ptsToU128 (ab 0 + 6056#64) .full q104 ∗
         ptsToU128 (ab 0 + 6072#64) .full q120 ∗
         ptsToU128 (ab 0 + 6088#64) .full q136 ∗
         ptsToU128 (ab 0 + 6104#64) .full q152 ∗
         ptsToU128 (ab 0 + 6120#64) .full q168 ∗
         ptsToU128 (ab 0 + 6136#64) .full q184 ∗
         ptsToU128 (ab 0 + 6152#64) .full q200 ∗
         ptsToU128 (ab 0 + 6168#64) .full q216 ∗
         ptsToU128 (ab 0 + 6184#64) .full q232) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hRechunk) ?_
  -- Now split 992:240 for B78 half 2
  v5_split_uninit (ab 0 + 992#64) into [16, 16, 16, 16, 16, 16, 16, 8, 8, 16, 16, 16, 16, 16, 16, 16]
  unfold ptsToU64 ptsToU128
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  prog_enter
  v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  simp only [hW0Ne, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Val.encodeLE, Val.as64, Val.as128]
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 80 (by decide)
  have hF672 := bupd_forget_b672 (ab 0 + 672#64) q16 q32 w48
  have hF5968 := bupd_forget_b5968 (ab 0 + 5968#64) q16 q32 r48 r64 r80 r96 r112 r128 r144 r160 r176 r192 r208 r224 r240
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hF672 hF5968
  refine Entails.trans (by unfold ptsToU64 ptsToU128; sep_perm)
    (Entails.trans (sepConj_mono hF672 (sepConj_mono hF1232 (sepConj_mono hF5968 Entails.rfl))) ?_)
  refine bupd_elim_l (LibsignalBinary.Proofs.Common.V5Kit.bupd_elim_mid ?_)
  rw [← sepConj_assoc]
  refine LibsignalBinary.Proofs.Common.V5Kit.bupd_elim_mid ?_
  exact Entails.trans (by unfold ptsToU64 ptsToU128; sep_perm) h80

set_option maxHeartbeats 800000 in
private theorem run_b62_dirty_prekey_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (tryFromPhys tryFromSlots tryFromStack : Nat)
    (decPhys decSlots decStack : Nat)
    (hpksm : ∀ sr sl dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sr sl dq bs pa sa tryFromPhys tryFromSlots tryFromStack))
    (sretPtr callPtr storesPtr inPtr lPtr : BitVec 64)
    (lCap paCur saCur : Nat) (padMe7 tail16 : List (BitVec 8))
    (dqIn : Dfrac) (tree dirtyTree : FsTree)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (pm : PreKeySignalMessage) (serBytes body outBs errBs : List (BitVec 8)) (F : SepProp)
    (hdec : ∀ sr ctP rP lP sP iP oP spkP kpkP pa sa,
      AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
        (dirtyDecryptPrekeySpec m sr ctP rP lP sP iP oP spkP kpkP
          .full .full (.own AtomSep.Qp.full.div2) .full .full .full .full .full
          pm pm.message.addresses rName lName rDev lDev tree dirtyTree serBytes outBs errBs
          decPhys decSlots decStack pa sa))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (_hcall56 : callPtr.toNat + 56 ≤ 2 ^ 64) (htail16 : tail16.length = 16)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64)
    (hin_lt : (3#8 :: body).length < 2 ^ 30) (hbody_le : body.length ≤ 2097152)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hStack : 96 + m.freeStackNeed + tryFromStack + decStack ≤ maxCallee)
    (hPa : tryFromPhys + decPhys ≤ paCur) (hSa : tryFromSlots + decSlots ≤ saCur)
    (hparse : pksmParse body = some pm)
    (hRet : ∀ paF saF, paCur - tryFromPhys - decPhys ≤ paF → saCur - tryFromSlots - decSlots ≤ saF →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
        ptsTo inPtr dqIn (3#8 :: body) ∗
        openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full dirtyTree ∗ m.Heap paF saF ∗ F) ⊢ retPost []) :
    (CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
      ptsTo (callPtr + 40#64) .full tail16 ∗
      ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full {} ∗
      ptsTo inPtr dqIn (3#8 :: body) ∗
      openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
      fsTreeOwn .full tree ∗ m.Heap paCur saCur ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 62
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
         Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 (3#8 :: body).length),
         Val.int .w64 lPtr] := by
  have hAbMin : maxCallee ≤ (ab 0).toNat := hAb.2.1
  have hAbAl : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hAb_off : ∀ (k len : Nat), k + len ≤ 10736 → (ab 0 + BitVec.ofNat 64 k).toNat + len ≤ 2 ^ 64 := by
    intro k len hk; bv_omega
  have hAb_al8 : ∀ (k : Nat), k % 8 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 8 = 0 := by
    intro k hk; bv_omega
  have hAb_nz : ∀ (k : Nat), k < 10736 → ab 0 + BitVec.ofNat 64 k ≠ 0#64 := fun k hk =>
    run_ab0_add_ne_zero hAb (by omega) (BitVec.ofNat 64 k) (by bv_omega)
  -- Unpack remote CliAddressOwn at callPtr + 8
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_split_w128 m.Block (callPtr + 8#64) rName rDev)) ?_
  refine sepExists_l fun rCap => sepExists_l fun rPtr => sepExists_l fun padR7 =>
    pure_l fun ⟨_, hrLe, hr63, hrNe, hrBnd, hpadR7⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Convert the 16-byte tail of remote CliAddressOwn into ptsToU128 for B62's w128 load
  have hrHi16 : (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ padR7).length = 16 := by
    simp [hpadR7]
  have hlHi16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).length = 16 := by
    simp [hpadMe7]
  set rHiW := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ padR7) 0
  set lHiW := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0
  have hrHiEq : leBytes128 rHiW = leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ padR7 :=
    leBytes128_word128_exact hrHi16
  have hlHiEq : leBytes128 lHiW = leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7 :=
    leBytes128_word128_exact hlHi16
  rw [← hrHiEq, ← hlHiEq]
  -- Split ab 0 + 480..10736 coarsely (keeping 992:240 and 5968:232 whole until B78!)
  v5_split_uninit (ab 0 + 480#64) into [64, 16, 16, 32, 8, 8, 16, 32, 16, 16, 8, 88, 48, 144,
    240, 248, 4488, 232, 4536]
  v5_split_uninit (ab 0) into [8, 8, 8, 8, 8, 424]
  -- Step B62
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  have hlCapNe : (BitVec.ofNat 64 lCap + 1#64 == 0#64) = false := by
    apply beq_false_of_ne; bv_omega
  simp only [hlCapNe, Bool.false_eq_true, ↓reduceIte]
  -- Step B63
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  have hinLenNe : (BitVec.ofNat 64 (3#8 :: body).length == 0#64) = false := by
    apply beq_false_of_ne; simp only [List.length_cons]; bv_omega
  simp only [hinLenNe, Bool.false_eq_true, ↓reduceIte]
  -- Split head byte 3#8 off ptsTo inPtr dqIn (3#8 :: body)
  have hinSplit : ptsTo inPtr dqIn (3#8 :: body) =
      (ptsToU8 inPtr dqIn 3#8 ∗ ptsTo (inPtr + 1#64) dqIn body) := by
    unfold ptsToU8
    have h := ptsTo_append (addr := inPtr) (dq := dqIn) (bs1 := [3#8]) (bs2 := body)
      (by simp only [List.length_cons, List.length_nil] at hin_lt ⊢; omega)
    simpa only [List.singleton_append, List.length_singleton] using h
  rw [hinSplit]
  -- Step B64 (ground condBr auto-reduces to B77)
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  -- Step B77 up to call 32 (pksmTryFrom)
  prog_enter
  v5_ipm_do (repeat prog_pure)
  have hSub1 : BitVec.ofNat 64 (3#8 :: body).length - 1#64 = BitVec.ofNat 64 body.length := by
    simp only [List.length_cons]; bv_omega
  rw [hSub1]
  have hSym32 : runSymAddr pl 32 = pl.symAddr pksmTryFromSym := by
    have h := runSymAddr_callee pl (d := { sym := 32, target := .sym pksmTryFromSym false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  refine Entails.trans ?_
    (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee)
      (ab := ab) 32 2 2 (by dsimp only [pksmTryFromSpec]; omega)
      (hpksm (ab 0 + 1232#64) (inPtr + 1#64) dqIn body paCur saCur)
      hSym32 (by decide) (sretPtr := ab 0 + 1232#64) (xs := [inPtr + 1#64, BitVec.ofNat 64 body.length])
      rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [pksmTryFromSpec, runRegsOfSret]
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, hbody_le, hAb_al8 1232 (by omega), hAb_off 1232 248 (by omega),
     by simp only [List.length_cons] at hin_bnd hin_lt; bv_omega,
     by clear * - hPa; omega, by clear * - hSa; omega⟩ Entails.rfl))
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  rw [hparse]
  -- Detach PreKeySignalMessageOwn at ab 0 + 1232
  dsimp only [PreKeySignalMessageOptOwn]
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ pa sa : Nat, ⌜paCur - tryFromPhys ≤ pa ∧ saCur - tryFromSlots ≤ sa⌝ ∗
          PreKeySignalMessageOwn m.Block (ab 0 + 1232#64) .full pm pm.message.addresses ∗
          ptsTo (inPtr + 1#64) dqIn body ∗ m.Heap pa sa) ∗ _) ?_
  refine sepExists_l fun paT => sepExists_l fun saT => pure_l fun ⟨hpaT, hsaT⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PreKeySignalMessageOwn m.Block (ab 0 + 1232#64) .full pm pm.message.addresses ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (pksmOwn_detach m.Block (ab 0 + 1232#64) pm pm.message.addresses)) ?_
  refine sepExists_l fun pqCap => sepExists_l fun pkBytes =>
    pure_l fun ⟨_, hpkLen, hpq63, hpkW0⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (ptsTo_split_248_b77 (hAb_off 1232 248 (by omega)) hpkLen))) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step rest of B77
  dsimp only [runWpOps]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  have hW0Ne : (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 0 8) 0 + 1#64 == 0#64) = false := by
    rw [word64_readSlice0_eq, hpkW0]
    apply beq_false_of_ne; bv_omega
  simp only [hW0Ne, Bool.false_eq_true, ↓reduceIte]
  -- Step B78 → B79 → B80 via isolated run_b78_to_b80_ok (keeps context lean!)
  refine Entails.trans (by sep_perm)
    (run_b78_to_b80_ok (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee)
      (ab := ab) (retPost := retPost) (tailPost := tailPost) _ _ _ _ _ _ pkBytes _
      hAbBnd hpkLen hW0Ne ?_)
  v5_split_uninit (ab 0 + 1232#64) into [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8]
  -- Step B80 up to call 36 (decrypt_prekey)
  unfold ptsToU64 ptsToU128
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [Val.encodeLE, Val.as64, Val.as128]
  -- Resolve vtable & callee symbol addresses
  have hSym22 : runSymAddr pl 22 = pl.atomAddr sessionStoreVtAtom.id := by
    have h := runSymAddr_sym pl (d := { sym := 22, target := .atom sessionStoreVtAtom.id 0, addend := 0 }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  have hSym23 : runSymAddr pl 23 = pl.atomAddr identityStoreVtAtom.id := by
    have h := runSymAddr_sym pl (d := { sym := 23, target := .atom identityStoreVtAtom.id 0, addend := 0 }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  have hSym33 : runSymAddr pl 33 = pl.atomAddr kyberPreKeyStoreVtAtom.id := by
    have h := runSymAddr_sym pl (d := { sym := 33, target := .atom kyberPreKeyStoreVtAtom.id 0, addend := 0 }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  have hSym34 : runSymAddr pl 34 = pl.atomAddr preKeyStoreVtAtom.id := by
    have h := runSymAddr_sym pl (d := { sym := 34, target := .atom preKeyStoreVtAtom.id 0, addend := 0 }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  have hSym35 : runSymAddr pl 35 = pl.atomAddr signedPreKeyStoreVtAtom.id := by
    have h := runSymAddr_sym pl (d := { sym := 35, target := .atom signedPreKeyStoreVtAtom.id 0, addend := 0 }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  have hSym36 : runSymAddr pl 36 = pl.symAddr handshakeDecryptPrekeySym := by
    have h := runSymAddr_callee pl (d := { sym := 36, target := .sym handshakeDecryptPrekeySym false, addend := 0, ccId := 14, stackNeed := 0, flavor := .sysv }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  have hSym37 : runSymAddr pl 37 =
      pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom.id := by
    have h := runSymAddr_callee pl (d := { sym := 37, target := .atom LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv }) (by decide)
    simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using h
  -- Reassemble PreKeySignalMessageOwn at ab 0 + 1232, CliAddressOwn at ab 0 + 544, borrow dqHalf at ab 0 + 608
  have hJoinPk := ptsTo_join_248_b80 (dst := ab 0 + 1232#64) (bs := pkBytes) (hAb_off 1232 248 (by omega)) hpkLen
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoinPk
  have hRePk := pksmOwn_reattach m.Block (dst := ab 0 + 1232#64) (pm := pm)
    (innerAddrs := pm.message.addresses) (bs248 := pkBytes) (hAb_off 1232 248 (by omega))
  have hRemAddr : (ptsToU128 (ab 0 + 544#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
      ptsToU128 (ab 0 + 560#64) .full rHiW ∗ ptsTo rPtr .full rName ∗
      VecU8Tail m.Block rCap rPtr .full rName) ⊢
      CliAddressOwn m.Block (ab 0 + 544#64) .full rName rDev := by
    unfold ptsToU128; rw [hrHiEq]
    have h := cliAddressOwn_of_w128 m.Block (dst := ab 0 + 544#64) (dev := rDev)
      (hAb_off 544 32 (by omega)) hrLe hr63 hrNe hrBnd hpadR7
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  have hLocBorrow : (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
      ptsToU64 (ab 0 + 616#64) .full lPtr ∗ ptsToU128 (ab 0 + 624#64) .full lHiW ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ⊢
      CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
      (ptsToU64 (ab 0 + 608#64) dqHalf (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 616#64) dqHalf lPtr ∗
        ptsTo (ab 0 + 624#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
        (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
        VecU8Tail m.Block lCap lPtr .full lName) := by
    unfold ptsToU128; rw [hlHiEq]
    have h := cliAddressOwn_borrow_half m.Block (dst := ab 0 + 608#64) (dev := lDev)
      (hAb_off 608 32 (by omega)) hlLe hl63 hlNe hlBnd hpadMe7
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  -- Pack 5 stack arguments at ab 0 + 0..32
  have hStk5 : (ptsToU64 (ab 0) .full (runSymAddr pl 34) ∗
      ptsToU64 (ab 0 + 8#64) .full (storesPtr + 80#64) ∗
      ptsToU64 (ab 0 + 16#64) .full (runSymAddr pl 35) ∗
      ptsToU64 (ab 0 + 24#64) .full (storesPtr + 120#64) ∗
      ptsToU64 (ab 0 + 32#64) .full (runSymAddr pl 33)) =
      ptsTo (ab 0) .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
          leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
          leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    rw [hSym34, hSym35, hSym33]
    exact ptsToU64_five_pack (ab 0) _ _ _ _ _
  -- Split StoresOwn into 7 dirs
  have hStSplit := storesOwn_split7 pl m.Block storesPtr {}
  -- Call 36 (dirtyDecryptPrekeySpec) via run_wp_abi_sret_atSp
  refine Entails.trans (by unfold ptsToU64 ptsToU128; sep_perm)
    (Entails.trans (sepConj_mono hJoinPk (sepConj_mono hRemAddr (sepConj_mono hLocBorrow (sepConj_mono hStSplit Entails.rfl)))) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hRePk) ?_)
  have hArchSym : ∀ k,
      (LibsignalBinary.Proofs.Cli.MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
        (LibsignalBinary.Proofs.Cli.MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) k =
      runSymAddr pl k := fun _ => rfl
  refine Entails.trans ?_
    (run_wp_abi_sret_atSp (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) 36 14 8
      (by dsimp only [dirtyDecryptPrekeySpec]; omega)
      (hdec (ab 0 + 800#64) (ab 0 + 1232#64) (ab 0 + 544#64) (ab 0 + 608#64)
        (storesPtr + 240#64) storesPtr (storesPtr + 200#64) (storesPtr + 80#64) (storesPtr + 120#64)
        paT saT)
      hSym36 (by decide)
      (sretPtr := ab 0 + 800#64)
      (xs := [ab 0 + 1232#64, ab 0 + 544#64, ab 0 + 608#64, storesPtr + 240#64,
              pl.atomAddr sessionStoreVtAtom.id, storesPtr, pl.atomAddr identityStoreVtAtom.id,
              storesPtr + 200#64])
      (by simp only [hArchSym, hSym22, hSym23]; rfl) rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [dirtyDecryptPrekeySpec, runRegsOfSretAtSp]
  rw [← hStk5]
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hAb_nz 800 (by omega), hAb_al8 800 (by omega), hAb_off 800 48 (by omega),
     hAb_nz 1232 (by omega), hAb_al8 1232 (by omega), hAb_off 1232 248 (by omega),
     hAb_nz 544 (by omega), hAb_al8 544 (by omega),
     hAb_nz 608 (by omega), hAb_al8 608 (by omega),
     by bv_omega, by bv_omega, hstores_nz, hstores_al, by omega,
     by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
     by omega, by omega⟩ Entails.rfl))
  refine Entails.trans (by
    simp only [hArchSym, BitVec.add_assoc, BitVec.reduceAdd]
    unfold ptsToU64; sep_perm) (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  rw [AtomSep.sepConj_comm]
  refine sepExists_l fun paF => sepExists_l fun saF => pure_l fun ⟨hpaF, hsaF⟩ => ?_
  rw [hStk5]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Call 37 (drop_glue<PreKeySignalMessage>)
  dsimp only [runWpOps]
  v5_ipm_do (repeat prog_pure)
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee)
      (ab := ab) 37 7 1
      (by dsimp only [LibsignalBinary.Proofs.Cli.StoresDropRec.dropGluePreKeySignalMessageSpec]; omega)
      (cli_drop_glue_pre_key_signal_message_atom_ok m (ab 0 + 1232#64) pm pm.message.addresses
        paF saF hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
      hSym37 (by decide) (xs := [ab 0 + 1232#64]) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [LibsignalBinary.Proofs.Cli.StoresDropRec.dropGluePreKeySignalMessageSpec, runRegsOfGprs]
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
  refine Entails.trans (by
    have hPkEq : PreKeySignalMessageOwn m.Block (ab 0 + 1232#64) .full pm pm.message.addresses =
        LibsignalBinary.Proofs.Cli.StoresDrop1.PreKeySignalMessageOwn m.Block (ab 0 + 1232#64) .full pm pm.message.addresses := rfl
    rw [hPkEq]; sep_perm)
    (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps, wpOps]; prog_term
  -- Transition into B102: unsplit StoresOwn, rejoin local half, convert remote to drop hdr, forget scratch
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 102 (by decide)
  have hStUnsplit := storesOwn_unsplit7 pl m.Block storesPtr {} [] [] [] [] [] [(addressTextBytes rName rDev, serBytes)]
  have hLocRejoin := bupd_cliAddressOwn_rejoin_half m.Block (dst := ab 0 + 608#64) (dev := lDev) hlLe hl63 hlNe hpadMe7
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hLocRejoin
  have hRemDrop := bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 544#64) rName rDev
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRemDrop
  refine Entails.trans (by unfold ptsToU64; sep_perm)
    (Entails.trans (sepConj_mono hStUnsplit (sepConj_mono hLocRejoin (sepConj_mono hRemDrop Entails.rfl))) ?_)
  refine LibsignalBinary.Proofs.Common.V5Kit.bupd_elim_mid ?_
  rw [← sepConj_assoc]
  refine LibsignalBinary.Proofs.Common.V5Kit.bupd_elim_mid ?_
  rw [AtomSep.sepConj_comm]; simp only [sepConj_assoc]
  refine sepExists_l fun rCap' => sepExists_l fun rPtr' => pure_l fun hr63' => ?_
  -- Forget callPtr (56 B), stack args (40 B), ab 0 + 464 (16 B), 992..1232 (240 B)
  have hFCall := bupd_forget_call56 callPtr (speTagBaseWord + 3#64)
    (rPtr ++ BitVec.ofNat 64 rCap) rHiW tail16 htail16
  have hFStk5 : ptsTo (ab 0) .full
      (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ⊢ |==> ptsToUninit (ab 0) 40 :=
    bupd_forget_bytes (ab 0) _ (by simp)
  have hF464 : ptsToU128 (ab 0 + 464#64) .full lHiW ⊢ |==> ptsToUninit (ab 0 + 464#64) 16 :=
    bupd_forget_u128 _ _
  have hF992 := bupd_forget_b992 (ab 0 + 992#64)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 128 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 144 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 160 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 176 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 192 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 208 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 224 16) 0)
    (word64OfBytesLE (AtomSep.Pure.readSlice pkBytes 240 8) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 64 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 80 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 96 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 112 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 16 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 32 16) 0)
    (word128OfBytesLE (AtomSep.Pure.readSlice pkBytes 48 16) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hF992
  refine Entails.trans (by unfold ptsToU64 ptsToU128; sep_perm)
    (Entails.trans (sepConj_mono hFCall (sepConj_mono hFStk5 (sepConj_mono hF464
      (sepConj_mono hF992 Entails.rfl)))) ?_)
  refine bupd_elim_l (LibsignalBinary.Proofs.Common.V5Kit.bupd_elim_mid ?_)
  rw [← sepConj_assoc]
  refine LibsignalBinary.Proofs.Common.V5Kit.bupd_elim_mid ?_
  rw [← sepConj_assoc]
  refine LibsignalBinary.Proofs.Common.V5Kit.bupd_elim_mid ?_
  -- Re-merge uninit slots into what run_b102_ok expects (520:24, 896:16, 1232:344) + outer frame
  have h1232_344 : (ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsToUninit (ab 0 + 1480#64) 96) ⊢
      ptsToUninit (ab 0 + 1232#64) 344 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 248) (n := 96) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [h]; exact Entails.rfl
  -- Split 4488 at 1480 into 96 + 4392, and split 64 at 480 into 40 + 24 (520:24)
  v5_split_uninit (ab 0 + 1480#64) into [96, 4392]
  v5_split_uninit (ab 0 + 480#64) into [40, 24]
  v5_split_uninit (ab 0 + 848#64) into [48, 16, 80]
  have hinJoin : (ptsToU8 inPtr dqIn 3#8 ∗ ptsTo (inPtr + 1#64) dqIn body) ⊢
      ptsTo inPtr dqIn (3#8 :: body) := by
    rw [hinSplit]; exact Entails.rfl
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono h1232_344 (sepConj_mono hinJoin Entails.rfl)) ?_)
  -- Apply run_b102_ok with optPt := none
  refine Entails.trans (by unfold ptsToU64; sep_perm)
    (run_b102_ok m storesPtr sretPtr lPtr rPtr' lCap rCap' paF saF
      { sessions := [(addressTextBytes rName rDev, serBytes)] } none
      (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 424 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToUninit (ab 0 + 480#64) 40 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗
        ptsToUninit (ab 0 + 576#64) 32 ∗ ptsToUninit (ab 0 + 608#64) 32 ∗
        ptsToUninit (ab 0 + 640#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
        ptsToUninit (ab 0 + 712#64) 88 ∗ ptsToUninit (ab 0 + 848#64) 48 ∗
        ptsToUninit (ab 0 + 912#64) 80 ∗ ptsToUninit (ab 0 + 992#64) 240 ∗
        ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 232 ∗
        ptsToUninit (ab 0 + 6200#64) 4536 ∗
        ptsToUninit callPtr 56 ∗ ptsTo inPtr dqIn (3#8 :: body) ∗
        openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full dirtyTree ∗ F)
      hpl.hrm hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx)
      (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      hrt hm hAbBnd hsret hstores (by omega) hl63 hr63' ?_)
  -- In hRet of run_b102_ok: forget ptsToU64 at 544 & 552, merge full 10736 B at ab 0, apply hRet
  have hF544 : (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap') ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr') ⊢ |==> ptsToUninit (ab 0 + 544#64) 16 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))
      (Entails.trans (LibsignalBinary.Proofs.Cli.MainRun1b.bupd_merge _ _) (AtomSep.bupd_mono ?_))
    have h := ptsToUninit_add (addr := ab 0 + 544#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [h]; exact Entails.rfl
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hF544) (bupd_elim_l ?_))
  refine Entails.trans ?_ (hRet paF saF (by omega) (by omega))
  dsimp only [Option.map]
  have hsp := ptsToUninit_split_segs (ab 0) 10736
    [40, 424, 16, 40, 24, 16, 16, 32, 32, 32, 40, 88, 48, 48, 16, 80, 240, 344, 4392, 232, 4536]
    (by decide) (by decide) (by decide)
  simp only [uninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp
  rw [hsp]; sep_perm

/-! ## 4. Top-Level `AbiCallOk` on Clean `cliRunAtom` -/

theorem cli_run_recv_prekey_dirty_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (tryFromPhys tryFromSlots tryFromStack decPhys decSlots decStack : Nat)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hpksm : ∀ sr sl dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sr sl dq bs pa sa tryFromPhys tryFromSlots tryFromStack))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqTape : Dfrac) (addrBs body tape outBs errBs : List (BitVec 8))
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (pm : PreKeySignalMessage) (serBytes : List (BitVec 8))
    (tree dirtyTree : FsTree) (physAvail slotsAvail : Nat)
    (hdec : ∀ sr ctP rP lP sP iP oP spkP kpkP pa sa,
      AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
        (dirtyDecryptPrekeySpec m sr ctP rP lP sP iP oP spkP kpkP
          .full .full (.own AtomSep.Qp.full.div2) .full .full .full .full .full
          pm pm.message.addresses rName lName rDev lDev tree dirtyTree serBytes outBs errBs
          decPhys decSlots decStack pa sa))
    (hvalid_id : DirValidRead tree [] [] addressFileBytes)
    (hdg : dirGetOpt tree.entries [] [] addressFileBytes = some addrBs)
    (hutf : utf8Validate addrBs = none)
    (haddr : parseCliAddress uuidTryParse addrBs = some (lName, lDev))
    (hparse : pksmParse body = some pm) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (dirtyCliRunRecvSpec m tryFromPhys tryFromSlots tryFromStack decPhys decSlots decStack
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqTape rName rDev
        tree dirtyTree body tape outBs errBs physAvail slotsAvail) := by
  let maxCallee := 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    tryFromStack + decStack
  let vSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ctx ∗
        ⌜args = [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
                 Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (3#8 :: body).length)] ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
          callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
          storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
          inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
          (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
          dirtyCliRunPhys tryFromPhys decPhys ≤ physAvail ∧
          dirtyCliRunSlots tryFromSlots decSlots ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full {} ∗
        ptsTo inputPtr dqIn (3#8 :: body) ∗
        CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗
        openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail
      post := fun _ _ =>
        ∃ₛ pa sa : Nat,
          ⌜physAvail - dirtyCliRunPhys tryFromPhys decPhys ≤ pa ∧
            slotsAvail - dirtyCliRunSlots tryFromSlots decSlots ≤ sa⌝ ∗
          CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
          ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗
          openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
          fsTreeOwn .full dirtyTree ∗ m.Heap pa sa }
  have hcode : ctx ⊢ AtomSep.CodeAtomLoaded cliRunAtom pl :=
    Entails.trans (LibsignalBinary.Proofs.Cli.HrmSpecs.cliAllLoadedCtx_to_mainCore hctx)
      (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx
                 LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliRunAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.hrm.no_veneers cliRunAtom.id))
  have hown : resolveOwnAddress? tree.entries [] = some (lName, lDev) := by
    unfold resolveOwnAddress?; rw [hdg]; dsimp only; rw [hutf]; exact haddr
  have hbase := abiCallOk_of_run_wpBlock (onExit := onExit) (pl := pl) (ctx := ctx)
    maxCallee vSpec hcode hven fun args ab hAb => by
      dsimp only [vSpec]
      refine Entails.trans (by sep_perm :
        (ctx ∗ ⌜args = [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
                        Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (3#8 :: body).length)] ∧
                 sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
                 callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
                 storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
                 inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
                 (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
                 dirtyCliRunPhys tryFromPhys decPhys ≤ physAvail ∧
                 dirtyCliRunSlots tryFromSlots decSlots ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 344 ∗
          CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
          StoresOwn pl m.Block storesPtr .full {} ∗
          ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗
          openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
          fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail) ∗ ptsToUninit (ab 0) 10736 ⊢
        ⌜args = [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
                 Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (3#8 :: body).length)] ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
          callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
          storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
          inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
          (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
          dirtyCliRunPhys tryFromPhys decPhys ≤ physAvail ∧
          dirtyCliRunSlots tryFromSlots decSlots ≤ slotsAvail⌝ ∗
        (ctx ∗ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
          CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
          StoresOwn pl m.Block storesPtr .full {} ∗
          ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗
          openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
          fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail))
        (pure_sepConj_elim_left fun ⟨hargs, hsret_nz, hsret_al, hsret,
          hcall_nz, hcall_al, hcall56, hstores_nz, hstores_al, hstores,
          hin_bnd, hin_lt, hbody_le, hpa, hsa⟩ => ?_)
      subst hargs
      have hpa_b0 : DIR_GET_PHYS + Nat.max (VerifiedLibraries.Mallocng.Pure.mallocPhysCost 14) 1200040 ≤ physAvail := by
        have hm14 : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 14 ≤ 1200040 := by decide
        have hmx : Nat.max (VerifiedLibraries.Mallocng.Pure.mallocPhysCost 14) 1200040 = 1200040 :=
          Nat.max_eq_right hm14
        rw [hmx]; dsimp only [dirtyCliRunPhys] at hpa; clear * - hpa; omega
      have hsa_b0 : DIR_GET_SLOTS + Nat.max (VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 14) 32 ≤ slotsAvail := by
        have hs14 : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 14 ≤ 32 := by decide
        have hmx : Nat.max (VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 14) 32 = 32 :=
          Nat.max_eq_right hs14
        rw [hmx]; dsimp only [dirtyCliRunSlots] at hsa; clear * - hsa; omega
      let F0 := ptsTo inputPtr dqIn (3#8 :: body) ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs
      refine Entails.trans (by dsimp only [F0]; sep_perm)
        (run_b0_entry_ok m deps sretPtr callPtr storesPtr inputPtr .full tree
          (.recv rName rDev) {} (3#8 :: body).length physAvail slotsAvail F0
          hpl hctx hrt hm hAb hsret hstores (by dsimp only [maxCallee]; omega)
          hvalid_id hpa_b0 hsa_b0
          (fun hnone => by rw [hown] at hnone; cases hnone)
          (fun hnone => by rw [hown] at hnone; cases hnone)
          (fun hnone => by rw [hown] at hnone; cases hnone)
          (fun lName' lDev' hsome' lCap lPtr padMe7 pa1 sa1 hlLe hl63 hlNe hlBnd hpadMe7 hpa1 hsa1 => ?_))
      have ⟨hln, hld⟩ : lName' = lName ∧ lDev' = lDev := by
        change resolveOwnAddress? tree.entries [] = some (lName', lDev') at hsome'
        rw [hown] at hsome'; injection hsome' with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩
      subst lName'; subst lDev'
      refine Entails.trans (by sep_perm)
        (run_b22_dispatch_recv_ok m.Block storesPtr sretPtr (BitVec.ofNat 64 lCap) callPtr
          inputPtr (BitVec.ofNat 64 (3#8 :: body).length) lPtr rName rDev
          (ctx ∗ ptsToUninit (ab 0) 464 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 480#64) 10256 ∗
            ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
            ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full {} ∗
            openatCap ∗ fsTreeOwn .full tree ∗ m.Heap pa1 sa1 ∗ F0)
          fun tail16 _ htail16 => ?_)
      refine Entails.trans (by dsimp only [F0]; sep_perm)
        (run_b62_dirty_prekey_err_ok m tryFromPhys tryFromSlots tryFromStack decPhys decSlots decStack
          hpksm sretPtr callPtr storesPtr inputPtr lPtr lCap pa1 sa1 padMe7 tail16
          dqIn tree dirtyTree rName lName rDev lDev pm serBytes body outBs errBs
          (ctx ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl)
          hdec hpl hctx hrt hm hAb hsret hcall56 htail16 hstores_nz hstores_al hstores
          hin_bnd hin_lt hbody_le hlLe hl63 hlNe hlBnd hpadMe7 (by dsimp only [maxCallee]; omega)
          (by dsimp only [dirtyCliRunPhys] at hpa; omega)
          (by dsimp only [dirtyCliRunSlots] at hsa; omega) hparse
          fun paF saF hpaF hsaF => ?_)
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0) 10736 ∗
          (CliRunResultOwn pl m.Block sretPtr none ∗
            ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
            ptsTo inputPtr dqIn (3#8 :: body) ∗
            CoinsState pl dqTape nextPtr tape ∗
            CliHwStorageInv pl ∗
            openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
            fsTreeOwn .full dirtyTree ∗ m.Heap paF saF)) ?_
      refine sepConj_mono_right _ (exists_intro_r paF (exists_intro_r saF
        (pure_sepConj_intro_left
          ⟨by dsimp only [dirtyCliRunPhys] at hpa ⊢; omega,
           by dsimp only [dirtyCliRunSlots] at hsa ⊢; omega⟩ Entails.rfl)))
  -- Eliminate ctx from vSpec.pre using SepPersistent ctx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dirtyCliRunRecvSpec]
  have hstk : (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cliRun_cc (cliRunHintsSplit.frameSize + maxCallee) vSpec).stackNeed ≤
      dirtyCliRunStack m tryFromStack decStack := by
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, cliRunHintsSplit,
      GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints, maxCallee, dirtyCliRunStack]
    omega
  have hcall := hbase rb0 (dirtyCliRunStack m tryFromStack decStack) hsp0 hstk
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, vSpec, cliRun_cc] at hcall
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post ?_ hcall)
  · refine Entails.trans (by sep_perm :
      _ ⊢ ⌜rb0.x0 = sretPtr ∧ rb0.x1 = callPtr ∧ rb0.x2 = storesPtr ∧
            rb0.x3 = inputPtr ∧ rb0.x4 = BitVec.ofNat 64 (3#8 :: body).length ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
            callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
            storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
            inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
            (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
            dirtyCliRunPhys tryFromPhys decPhys ≤ physAvail ∧
            dirtyCliRunSlots tryFromSlots decSlots ≤ slotsAvail⌝ ∗
        (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp (dirtyCliRunStack m tryFromStack decStack) ∗
          ptsToUninit sretPtr 344 ∗
          CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
          StoresOwn pl m.Block storesPtr .full {} ∗
          ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗
          openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
          fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail)) ?_
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, hrest⟩ => ?_
    have hargs : [Val.int .w64 rb0.x0, Val.int .w64 rb0.x1, Val.int .w64 rb0.x2,
        Val.int .w64 rb0.x3, Val.int .w64 rb0.x4] =
        [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
         Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (3#8 :: body).length)] := by
      simp [h0, h1, h2, h3, h4]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hargs, hrest⟩ Entails.rfl)))))
    sep_cancel
  · intro pc'
    exact sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm)

end BugInjection.Proofs.Computational.Bug16.MainRecvV5Run
