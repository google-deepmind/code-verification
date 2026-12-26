/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5HsDecryptPrekeyDecomp

/-!
# Outer `libsignal_cli_handshake::decrypt_prekey` Wrapper (`Cli.HandshakeDecryptPrekeyOuter`)

Defines `messageDecryptPrekeyClosureSpec` (`messageDecryptPrekeyClosureAtom`, `+0x060`) and proves
`handshake_decrypt_prekey_of_closure_ok` (`564` B, ProofLib V5 via `CliV5HsDecryptPrekeyDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp ptsTo ptsToU8 ptsToU64 ptsToU128
  ptsToUninit fsTreeOwn emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers CallSig)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_f338034f43cf1bed19add95adef97012_1Atom)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges CliHrmModelOps handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom
  hrm_ctx_decrypt_prekey ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reloc_pair reloc_vecU8)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeDecPrekeyStack)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word128 RelocHead reloc_ptsTo_len relocHead_speAny)
open ProofLib.V4 (SymId Val V4CallSpec AllocaId)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayoutAt aapcs64CallConv arm64V4Arch
  frameChunksCallerSp arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch midAllocaRes)
open ProofLib.Arm64.V5 (Arm64ExtSoundAtSp arm64ExtSoundAtSp_empty arm64ExtSoundAtSp_withCall_regular
  machEnvCtxAtSp machEnvCtxAtSp_fnSpecAt fnSpecAt_of_abiCallOk_gpr
  abiCallOk_of_wpFnTerm_noTpidrAtSp wpProgOps_call_ext_gpr0)
open GeneratedLean.VDec.CliV5HsDecryptPrekeyDecomp (
  cliHsDecryptPrekey_cc cliHsDecryptPrekey_ccTable cliHsDecryptPrekey_hints
  cliHsDecryptPrekey_l1 cliHsDecryptPrekey_atom_ok)
attribute [local irreducible] CliHwStorageInv

/-! ## 1. Stack-Allocated `message_decrypt_prekey` Future Layout & `AbiSpec` -/

/-- Initial `0x7d8`-byte (`2008` B) state-`0` stack layout of `message_decrypt_prekey::{closure#0}`
prepared at `[sp .. sp + 0x7d8)` by `handshakeDecryptPrekeyAtom` (`+0x000..+0x054`). -/
@[expose] def MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr : BitVec 64) : SepProp :=
  ptsToU64 futPtr .full ctPtr ∗ ptsToU64 (futPtr + 0x08#64) .full remotePtr ∗
  ptsToU64 (futPtr + 0x10#64) .full localPtr ∗ ptsToU64 (futPtr + 0x18#64) .full sessPtr ∗
  ptsToU64 (futPtr + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x28#64) .full idPtr ∗
  ptsToU64 (futPtr + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x38#64) .full opkPtr ∗
  ptsToU64 (futPtr + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x48#64) .full spkPtr ∗
  ptsToU64 (futPtr + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x58#64) .full kpkPtr ∗
  ptsToU64 (futPtr + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x68#64) .full csprngPtr ∗ ptsToUninit (futPtr + 0x70#64) 0x250 ∗
  ptsToU8 (futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (futPtr + 0x2c1#64) 0x517

/-- `24`-byte stack `Context` / `RawWaker` block `[wakerVt, wakerVt, 0]` at `cxPtr`. -/
@[expose] def MdpWakerCtxOwn (cxPtr wakerVt : BitVec 64) : SepProp :=
  ptsToU64 cxPtr .full wakerVt ∗ ptsToU64 (cxPtr + 8#64) .full wakerVt ∗ ptsToU64 (cxPtr + 16#64) .full 0#64

/-- Stack budget for `messageDecryptPrekeyClosureAtom` (`handshakeDecPrekeyStack` minus `2144` B). -/
@[expose] def messageDecryptPrekeyClosureStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  14240 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed

/-- Spatial store/message/heap bundle shared by `messageDecryptPrekeyClosureSpec.pre` and `.post`. -/
@[expose] def MdpEnvOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 chSpk c4 c5 c6 c7 : DirChanges) (tape : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
  CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
  DirOwn m.Block idPtr 1#64 0 .full c1 ∗
  DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
  DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
  DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
  DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
  DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
  DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
  CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa

/-- Post-poll spatial bundle shared by the `.err` and `.ok` arms of `messageDecryptPrekeyClosureSpec`. -/
@[expose] def MdpClosureReadyPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
      spkPtr kpkPtr wakerVt nextPtr' : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs optPt : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 chSpk c4 c5 c6 c7 : DirChanges) (tape' : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  PollReadyVecResultOwn m.Block pollSretPtr optPt ∗
  ptsToUninit futPtr 0x2c0 ∗ ptsToU8 (futPtr + 0x2c0#64) .full 1#8 ∗
  ptsToUninit (futPtr + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn cxPtr wakerVt ∗
  MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr'
    dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tape' pa sa

/-- `AbiSpec` for `messageDecryptPrekeyClosureAtom` (`x0 = pollSretPtr`, `x1 = futPtr`, `x2 = cxPtr`),
polling `message_decrypt_prekey<Coins>` once from initial state `0` to `Poll::Ready` (`1#8` at `+0x2c0`). -/
@[expose] def messageDecryptPrekeyClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := messageDecryptPrekeyClosureStack m pops sops
  pre := fun rb =>
    let res := handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    ⌜rb.x0 = pollSretPtr ∧ rb.x1 = futPtr ∧ rb.x2 = cxPtr ∧
      pollSretPtr ≠ 0#64 ∧ pollSretPtr.toNat % 8 = 0 ∧ pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      futPtr ≠ 0#64 ∧ futPtr.toNat % 16 = 0 ∧ futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
      cxPtr ≠ 0#64 ∧ cxPtr.toNat % 8 = 0 ∧ cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      csprngPtr ≠ 0#64 ∧ wakerVt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
      innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
      handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  post := fun _ _ =>
    match handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
          spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
          rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
          spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt)
          rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa

#derive_abi_frames messageDecryptPrekeyClosureSpec

/-! ## 2. Relocation & Byte-Slice Helpers -/

private theorem pksm_bound_248 {block : BitVec 64 → Nat → SepProp} {ctPtr : BitVec 64} {dq : Dfrac}
    {pm : PreKeySignalMessage} {ia : Option (List (BitVec 8))} :
    PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ PreKeySignalMessageOwn block ctPtr dq pm ia := by
  unfold PreKeySignalMessageOwn; refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
  refine pure_sepConj_intro_left hp.1 (Entails.trans ?_ (sepExists_intro _ pad7))
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem relocHead_pollReadyVecResult (block : BitVec 64 → Nat → SepProp) (optPt : Option (List (BitVec 8))) :
    RelocHead (fun p => PollReadyVecResultOwn block p optPt) 40 (fun w => w ≠ (-3#64 : BitVec 64)) := by
  intro src dst hdst; cases optPt with
  | none =>
    refine Entails.trans (relocHead_speAny block src dst hdst) (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
    exact pure_sepConj_elim_left fun ⟨hw, hl⟩ => pure_sepConj_intro_left ⟨hw.2, hl⟩ Entails.rfl
  | some pt =>
    unfold PollReadyVecResultOwn
    refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hdst40 : (dst + 8#64).toNat + (24 + 16) ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hrel40 := reloc_pair (reloc_vecU8 block .full pt)
      (reloc_ptsTo_len .full tail16 16 ht16) (src + 8#64) (dst + 8#64) hdst40
    dsimp only at hrel40 ⊢
    rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
        show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hrel40
    refine Entails.trans (sepConj_mono_right _ hrel40) ?_
    rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
    refine sepExists_mono fun bs40 => ?_
    let W := ptsTo (dst + 8#64) .full bs40 -∗
      (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full tail16)
    have hp : (ptsToU64 src .full resultOkNeg2Word ∗ (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗ W)) =
        (⌜bs40.length = 40⌝ ∗ ptsToU64 src .full resultOkNeg2Word ∗ ptsTo (src + 8#64) .full bs40 ∗ W) := by
      simp only [Nat.reduceAdd]; sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hl40 => pure_sepConj_intro_left ⟨by decide, hl40⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hp2 : (W ∗ (ptsToU64 dst .full resultOkNeg2Word ∗ ptsTo (dst + 8#64) .full bs40)) =
        (ptsToU64 dst .full resultOkNeg2Word ∗ (W ∗ ptsTo (dst + 8#64) .full bs40)) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; sep_perm

private theorem ptsTo_u64_tail40_eq_u128x3 (p w0 : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl40])).symm
  dsimp only [ptsToU64]
  rw [show (leBytes64 w0).length = 8 from rfl, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) hl48, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl48]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl48]),
      show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ bs40))) = [] by simp [hl48],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- Saved callee-saved registers (`x29, x30, x28, x21, x20, x19`, `48` B) at `fpBase = rb0.sp - 48`. -/
@[expose] def DecryptOuterSavedRegs (fpBase : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo fpBase .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (fpBase + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
  ptsTo (fpBase + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-! ## 3. Outer Wrapper Proof (ProofLib V5) -/

private def decryptPrekeySymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id
  | 1 => pl.atomAddr messageDecryptPrekeyClosureAtom.id
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 3 => pl.atomAddr Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 4 => pl.atomAddr Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | _ => 0#64

private theorem decryptPrekey_resolveTarget_atom (pl : LinkPlacement) (aid : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (TargetRef.atom aid 0) 0 = pl.atomAddr aid := by
  simp [LinkPlacement.resolveTarget]

private theorem split_alloca_2096 (p : BitVec 64) :
    ptsToUninit p 2096 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 16 ∗
       ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 8 ∗
       ptsToUninit (p + 0x70#64) 0x250 ∗ ptsToUninit (p + 0x2c0#64) 1 ∗
       ptsToUninit (p + 0x2c1#64) 0x517 ∗ ptsToUninit (p + 0x7d8#64) 8 ∗
       ptsToUninit (p + 0x7e0#64) 8 ∗ ptsToUninit (p + 0x7e8#64) 8 ∗
       ptsToUninit (p + 0x7f0#64) 8 ∗ ptsToUninit (p + 0x7f8#64) 48 ∗
       ptsToUninit (p + 0x828#64) 8) := by
  have step (q : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    ptsToUninit_add h
  rw [show (2096 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (16 + (16 + (8 + (8 + (0x250 + (1 + (0x517 + (8 + (8 + (8 + (8 + (48 + 8))))))))))))))))))) from rfl]
  repeat (rw [step _ _ _ (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem reclaim_epilogue_2096 (p wakerVt : BitVec 64) (q0 q1 q2 : BitVec 128) :
    (ptsToUninit p 0x2c0 ∗ ptsToU8 (p + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (p + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn (p + 0x7d8#64) wakerVt ∗
      ptsToUninit (p + 0x7f0#64) 8 ∗ ptsToU128 (p + 0x7f8#64) .full q0 ∗
      ptsToU128 (p + 0x808#64) .full q1 ∗ ptsToU128 (p + 0x818#64) .full q2 ∗
      ptsToUninit (p + 0x828#64) 8) ⊢ |==> ptsToUninit p 2096 := by
  have bstep {A B R T : SepProp} (h : A ⊢ |==> B) (hk : B ∗ R ⊢ |==> T) : A ∗ R ⊢ |==> T :=
    Entails.trans (Entails.trans (sepConj_mono_left R h) (AtomSep.bupd_frame_r B R))
      (Entails.trans (AtomSep.bupd_mono hk) (Entails.of_eq (AtomSep.bupd_trans T)))
  have hb (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : bs.length = n) :
      ptsTo a .full bs ⊢ |==> ptsToUninit a n := by
    rw [← hn]; exact AtomSep.ptsTo_uninit_of_full a bs
  dsimp only [MdpWakerCtxOwn, ptsToU8, ptsToU64, ptsToU128]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (p + 0x2c0#64) .full [1#8] ∗ _)
    (bstep (hb _ _ 1 rfl) ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (p + 0x7d8#64) .full (leBytes64 wakerVt) ∗ _)
    (bstep (hb _ _ 8 rfl) ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (p + 0x7e0#64) .full (leBytes64 wakerVt) ∗ _)
    (bstep (hb _ _ 8 rfl) ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (p + 0x7e8#64) .full (leBytes64 0#64) ∗ _)
    (bstep (hb _ _ 8 rfl) ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (p + 0x7f8#64) .full (leBytes128 q0) ∗ _)
    (bstep (hb _ _ 16 rfl) ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (p + 0x808#64) .full (leBytes128 q1) ∗ _)
    (bstep (hb _ _ 16 rfl) ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (p + 0x818#64) .full (leBytes128 q2) ∗ _)
    (bstep (hb _ _ 16 rfl) ?_)
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hmerge : ptsToUninit p 2096 =
      (ptsToUninit p 0x2c0 ∗ ptsToUninit (p + 0x2c0#64) 1 ∗ ptsToUninit (p + 0x2c1#64) 0x517 ∗
       ptsToUninit (p + 0x7d8#64) 8 ∗ ptsToUninit (p + 0x7e0#64) 8 ∗ ptsToUninit (p + 0x7e8#64) 8 ∗
       ptsToUninit (p + 0x7f0#64) 8 ∗ ptsToUninit (p + 0x7f8#64) 16 ∗ ptsToUninit (p + 0x808#64) 16 ∗
       ptsToUninit (p + 0x818#64) 16 ∗ ptsToUninit (p + 0x828#64) 8) := by
    have step (q : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
        ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
      ptsToUninit_add h
    rw [show (2096 : Nat) = 0x2c0 + (1 + (0x517 + (8 + (8 + (8 + (8 + (16 + (16 + (16 + 8))))))))) from rfl]
    repeat (rw [step _ _ _ (by omega)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hmerge]; sep_perm

private theorem decryptPrekey_resolveTarget_sym (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (TargetRef.sym name false) 0 = pl.symAddr name := by
  simp [LinkPlacement.resolveTarget]

set_option maxHeartbeats 400000 in
/-- Verifies `libsignal_cli_handshake::decrypt_prekey` (`564` B, `handshakeDecryptPrekeyAtom`)
against `HrmSpecs.handshakeDecryptPrekeySpec` given `hclosure` for `messageDecryptPrekeyClosureAtom`. -/
theorem handshake_decrypt_prekey_of_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hclosure : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
        (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (hdom : hops.decPrekeyDom = handshakeDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_prekey]
  let wakerVt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id
  let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
    leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
    leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  let res := handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
  let clStack := messageDecryptPrekeyClosureStack m pops sops
  let stackOf : SymId → Nat := fun s => if s == 1 then clStack else 0
  let callerSpOf (ab : AllocaId → BitVec 64) : BitVec 64 :=
    frameChunksCallerSp cliHsDecryptPrekey_hints.frameSize cliHsDecryptPrekey_hints.chunks ab
  let clAbi (ab : AllocaId → BitVec 64) :=
    messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
      (ab 0 + 0x7f8#64) (ab 0) (ab 0 + 0x7d8#64) ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      (ab 0 + 0x82f#64) wakerVt nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
  let clPre (ab : AllocaId → BitVec 64) (xs : List (BitVec 64)) : SepProp :=
    match xs with
    | [x0, x1, x2] => (clAbi ab).pre { (default : MachineRegs) with x0, x1, x2 }
    | _ => ⌜False⌝
  let clPost (ab : AllocaId → BitVec 64) (_ _ : List (BitVec 64)) : SepProp :=
    (clAbi ab).post (default : MachineRegs) (default : MachineRegs)
  let clV4 (ab : AllocaId → BitVec 64) : V4CallSpec SepProp :=
    mkV4GprSpec 1 3 0 (clPre ab) (clPost ab)
  let extFn (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (decryptPrekeySymAddr pl) cliHsDecryptPrekey_ccTable).withCall 1 1 (clV4 ab)
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl := hrm_ctx_decrypt_prekey hctx
  have hven : ctx ⊢ AtomVeneersLoaded handshakeDecryptPrekeyAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeDecryptPrekeyAtom.id))
  have hExt : ∀ sp0 ab, FrameChunksAbLayoutAt sp0 cliHsDecryptPrekey_hints.frameSize cliHsDecryptPrekey_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv := by
    intro _ ab _
    refine arm64ExtSoundAtSp_withCall_regular
      (arm64ExtSoundAtSp_empty (decryptPrekeySymAddr pl) cliHsDecryptPrekey_ccTable stackOf (callerSpOf ab))
      (cc := aapcs64CallConv 3 0 0 0) (sig := CallSig.c 3 0 clStack .sysv) rfl rfl ?_
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 0) (stackNeed := clStack)
      (preFn := clPre ab) (postFn := clPost ab) (Nat.le_refl _)
      (fun rb => by dsimp only [clPre, clAbi, messageDecryptPrekeyClosureSpec, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [clPost, clAbi, messageDecryptPrekeyClosureSpec]; exact Entails.rfl)
      (hclosure (ab 0 + 0x7f8#64) (ab 0) (ab 0 + 0x7d8#64) (ab 0 + 0x82f#64))
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit handshakeDecryptPrekeyAtom pl ctx
    cliHsDecryptPrekey_ccTable cliHsDecryptPrekey_cc cliHsDecryptPrekey_hints cliHsDecryptPrekey_l1
    (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv)
    clStack (fun d => stackOf d.sym)
    rfl (fun _ h => h) hcode hven cliHsDecryptPrekey_atom_ok
    (by
      intro d hd
      simp only [cliHsDecryptPrekey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        (dsimp only [stackOf]; first | exact Nat.le_refl _ | exact Nat.zero_le _))
    (by
      intro ab desc calleeCc sig spec _ _ hmem hLook hSig hCall
      simp only [cliHsDecryptPrekey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (dsimp only [machEnvCtxAtSp, extFn, Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at hLook hSig hCall ⊢
         first | rw [decryptPrekey_resolveTarget_atom] | rw [decryptPrekey_resolveTarget_sym]
         exact ⟨rfl, machEnvCtxAtSp_fnSpecAt hLook hSig hCall⟩))
    (hNoTls := by decide)
    (hTailCalls := fun _ _ _ _ _ _ h => False.elim (ProofLib.Arm64.V4.no_tailCall_of_blocks_all (by decide) h))
    (hIndStackLe := by
      intro d hd
      simp only [cliHsDecryptPrekey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact Nat.zero_le _)
    (hIndCalls := by intro _ _ _ _ _ _ _ _ h; cases h)
    (hSyms := by
      intro ab desc _ hmem
      simp only [cliHsDecryptPrekey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      rw [decryptPrekey_resolveTarget_atom]; rfl)
  let outerPre (sp0 : BitVec 64) : SepProp :=
    ⌜16384 ≤ sp0.toNat ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
      idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
      handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      hops.hrmPhys pm.serialized.length ≤ physAvail ∧
      hops.hrmSlots pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    ptsTo sp0 dqSp stackArgs ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  let outerPost (sp0 : BitVec 64) : SepProp :=
    match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys pm.serialized.length ≤ pa ∧
          slotsAvail - hops.hrmSlots pm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr none ∗
        ptsTo sp0 dqSp stackArgs ∗
        MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr np'
          dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
          c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - hops.hrmPhys pm.serialized.length ≤ pa ∧
          slotsAvail - hops.hrmSlots pm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        ptsTo sp0 dqSp stackArgs ∗
        MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr np'
          dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
          c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
  let expectedArgs : List Val :=
    [sretPtr, ctPtr, remotePtr, localPtr, sessPtr, pl.atomAddr sessionStoreVtAtom.id,
      idPtr, pl.atomAddr identityStoreVtAtom.id, opkPtr].map (Val.int .w64)
  let v4Spec (sp0 : BitVec 64) : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => ⌜args = expectedArgs⌝ ∗ outerPre sp0
      post := fun _ _ => outerPost sp0 }
  have hAbiV5 := abiCallOk_of_wpFnTerm_noTpidrAtSp (spec := v4Spec) hExt hLower ?_
  · intro rb cap hsp hcap
    dsimp only [handshakeDecryptPrekeySpec] at hcap ⊢
    rw [hdom, heval]
    have hsp_ge : 16384 ≤ hops.hrmStack := by dsimp only [handshakeDecPrekeyStack] at hstack; omega
    have hcap_v5 : cliHsDecryptPrekey_hints.frameSize + clStack ≤ cap := by
      dsimp only [cliHsDecryptPrekey_hints, clStack, messageDecryptPrekeyClosureStack]
      dsimp only [handshakeDecPrekeyStack] at hstack; omega
    apply Reaches.assert_pure (φ := cap ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
    intro hcap_le_sp
    have hAbiCall := hAbiV5 rb cap hsp hcap_v5
    refine Reaches.conseq ?_ ?_ hAbiCall
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, outerPre, expectedArgs,
        ProofLib.Arm64.V4.readCallConvArgs, cliHsDecryptPrekey_cc, MdpEnvOwn, stackArgs, res]
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
          rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
          rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧ rb.x7 = opkPtr ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
          localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
          idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
          opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
          kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
          innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
          handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
            chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
          hops.hrmPhys pm.serialized.length ≤ physAvail ∧
          hops.hrmSlots pm.serialized.length ≤ slotsAvail⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hrest⟩ => ?_
      have hargs : ProofLib.Arm64.V4.readCallConvArgs cliHsDecryptPrekey_cc rb = expectedArgs := by
        simp [ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
          MachineRegs.readGpr, cliHsDecryptPrekey_cc, expectedArgs,
          hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]
      have hpre2 : 16384 ≤ rb.sp.toNat ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
          localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
          idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
          opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
          kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
          innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
          handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
            chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
          hops.hrmPhys pm.serialized.length ≤ physAvail ∧
          hops.hrmSlots pm.serialized.length ≤ slotsAvail := ⟨by omega, hrest⟩
      refine Entails.trans (pure_sepConj_intro_left hargs (pure_sepConj_intro_left hpre2 Entails.rfl)) ?_
      dsimp only [ProofLib.Arm64.V4.readCallConvArgs, cliHsDecryptPrekey_cc, expectedArgs, res]
      sep_cancel
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, outerPost, MdpEnvOwn, stackArgs, res]
      cases handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
      | panic => exact Entails.rfl
      | err =>
        refine sepExists_mono fun pa => sepExists_mono fun sa =>
          sepExists_mono fun c1 => sepExists_mono fun c2 => sepExists_mono fun c4 =>
          sepExists_mono fun c5 => sepExists_mono fun c6 => sepExists_mono fun c7 =>
          sepExists_mono fun np' => sepExists_mono fun tp' => by sep_perm
      | ok val =>
        rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
        refine sepExists_mono fun pa => sepExists_mono fun sa =>
          sepExists_mono fun np' => sepExists_mono fun tp' => by sep_perm
  · intro sp0 args ab hAb
    dsimp only [v4Spec, outerPre]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hArgsEq => ?_
    subst hArgsEq
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hsp16k, hsret_ne, hsret_al, hsret_48,
      hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
      hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
      hkpk_ne, hkpk_al, hkpk_80, hinner_addrs, hdqFs_panic, hdom_ok, hpa_in, hsa_in⟩ => ?_
    have hab0_sp : ab 0 + 2144#64 = sp0 := hAb.ab0_add_frameSize_eq_sp0
    have hab0_eq : ab 0 = sp0 - 2144#64 := by bv_omega
    have hsp0_al : sp0.toNat % 16 = 0 := hAb.1
    have hq0 (a b : BitVec 64) : leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
      rw [← (by simp : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
    have hstackArgs_split : ptsTo sp0 dqSp stackArgs =
        (ptsToU128 (ab 0 + 2144#64) dqSp (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ∗
          ptsToU128 (ab 0 + 2160#64) dqSp (kpkPtr ++ pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
          ptsToU64 (ab 0 + 2176#64) dqSp (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
      rw [← hab0_sp]
      have ha1 := ptsTo_append (addr := ab 0 + 2144#64) (dq := dqSp)
        (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr)
        (bs2 := (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr) ++
          leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
      have ha2 := ptsTo_append (addr := ab 0 + 2160#64) (dq := dqSp)
        (bs1 := leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr)
        (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
      dsimp only [stackArgs, ptsToU128, ptsToU64]
      rw [hq0, hq0]
      simp only [List.append_assoc] at ha1 ha2 ⊢
      rw [show (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr).length = 16 from rfl,
          show (ab 0 + 2144#64) + BitVec.ofNat 64 16 = ab 0 + 2160#64 by bv_omega] at ha1
      rw [show (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr).length = 16 from rfl,
          show (ab 0 + 2160#64) + BitVec.ofNat 64 16 = ab 0 + 2176#64 by bv_omega] at ha2
      rw [ha1, ha2]
    sep_rw [Entails.of_eq hstackArgs_split]
    have halloc_eq : midAllocaRes arm64V4Arch.logic cliHsDecryptPrekey_l1.allocas ab =
        ptsToUninit (ab 0) 2096 := by
      dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, cliHsDecryptPrekey_l1, ProofLib.Arm64.V4.arm64V4Arch]
      change ⌜(ab 0).toNat + 2096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2096 ∗ emp = ptsToUninit (ab 0) 2096
      rw [pure_eq_emp (by bv_omega), emp_sepConj, sepConj_emp]
    have hct_ext : MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail ⊢
        ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗
          MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
            dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
            chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail := by
      dsimp only [MdpEnvOwn]
      refine Entails.trans (sepConj_mono_left _ pksm_bound_248) ?_
      rw [sepConj_assoc]
      exact Entails.rfl
    refine Entails.trans (by sep_rw [hct_ext]; sep_perm : _ ⊢ ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hct_248 => ?_
    rw [halloc_eq]
    sep_rw [Entails.of_eq (split_alloca_2096 (ab 0))]
    prog_enter
    prog_steps_block
    have hpa_cl : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail := Nat.le_trans hphys hpa_in
    have hsa_cl : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail := Nat.le_trans hslots hsa_in
    have hfut_bounds :
        (ab 0 + 0x7f8#64) ≠ 0#64 ∧ (ab 0 + 0x7f8#64).toNat % 8 = 0 ∧ (ab 0 + 0x7f8#64).toNat + 48 ≤ 2 ^ 64 ∧
        ab 0 ≠ 0#64 ∧ (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 0x7d8 ≤ 2 ^ 64 ∧
        (ab 0 + 0x7d8#64) ≠ 0#64 ∧ (ab 0 + 0x7d8#64).toNat % 8 = 0 ∧ (ab 0 + 0x7d8#64).toNat + 24 ≤ 2 ^ 64 ∧
        (ab 0 + 0x82f#64) ≠ 0#64 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
    have hsplit128 (p a b : BitVec 64) :
        ptsTo p .full (ProofLib.V4.Val.encodeLE .w128 (Val.v128 (b ++ a))) =
          (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
      dsimp only [ProofLib.V4.Val.encodeLE]
      rw [hq0, ← ptsToU64_pair_eq]
    refine wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 0x7f8#64, ab 0, ab 0 + 0x7d8#64])
      (F := ptsToUninit (ab 0 + 0x7f0#64) 8 ∗ ptsToUninit (ab 0 + 0x828#64) 8 ∗
        ptsToU128 (ab 0 + 2144#64) dqSp (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU128 (ab 0 + 2160#64) dqSp (kpkPtr ++ pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
        ptsToU64 (ab 0 + 2176#64) dqSp (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
        ptsToUninit sretPtr 48)
      rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [clPre, clAbi, messageDecryptPrekeyClosureSpec, MdpFutureInitOwn, MdpWakerCtxOwn,
        ProofLib.V4.Val.encodeLE, res, wakerVt]
      rw [show (progArch arm64V4Arch .erased MidProg.empty (extFn ab) {} (fun o _ => onExit o)).symAddr (extFn ab) 0 =
          pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id from rfl]
      sep_rw [Entails.of_eq (hsplit128 (ab 0 + 64#64) (pl.atomAddr preKeyStoreVtAtom.id) spkPtr)]
      sep_rw [Entails.of_eq (hsplit128 (ab 0 + 80#64) (pl.atomAddr signedPreKeyStoreVtAtom.id) kpkPtr)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rcases hfut_bounds with ⟨hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_bnd, hcx_ne, hcx_al, hcx_24, hcsprng_ne⟩
      have hcl_pure :
          ab 0 + 0x7f8#64 = ab 0 + 0x7f8#64 ∧ ab 0 = ab 0 ∧ ab 0 + 0x7d8#64 = ab 0 + 0x7d8#64 ∧
          ab 0 + 0x7f8#64 ≠ 0#64 ∧ (ab 0 + 0x7f8#64).toNat % 8 = 0 ∧ (ab 0 + 0x7f8#64).toNat + 48 ≤ 2 ^ 64 ∧
          ab 0 ≠ 0#64 ∧ (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 0x7d8 ≤ 2 ^ 64 ∧
          ab 0 + 0x7d8#64 ≠ 0#64 ∧ (ab 0 + 0x7d8#64).toNat % 8 = 0 ∧ (ab 0 + 0x7d8#64).toNat + 24 ≤ 2 ^ 64 ∧
          ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
          remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
          sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
          opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
          kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
          ab 0 + 0x82f#64 ≠ 0#64 ∧ pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id =
            pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
          innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
          handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
            chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
          handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
          handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail :=
        ⟨rfl, rfl, rfl, hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_bnd, hcx_ne, hcx_al, hcx_24,
         hct_ne, hct_al, hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
         hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne, rfl,
         hinner_addrs, hdqFs_panic, hdom_ok, hpa_cl, hsa_cl⟩
      dsimp only [res] at hcl_pure
      simp only [] at hcl_pure
      refine Entails.trans (pure_sepConj_intro_left hcl_pure Entails.rfl) ?_
      dsimp only [ptsToU64, ptsToU8]
      sep_perm
    · dsimp only [clPost, clAbi, messageDecryptPrekeyClosureSpec]
      let P_uni (optPt : Option (List (BitVec 8))) (Frame : SepProp) : SepProp :=
        ⌜PollReadyVecResultOwn m.Block sretPtr optPt ∗ ptsTo sp0 dqSp stackArgs ∗ Frame ⊢ outerPost sp0⌝ ∗
        PollReadyVecResultOwn m.Block (ab 0 + 0x7f8#64) optPt ∗
        ptsToUninit (ab 0) 0x2c0 ∗ ptsToU8 (ab 0 + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (ab 0 + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn (ab 0 + 0x7d8#64) wakerVt ∗ Frame
      have hpost_uni :
          (match handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
              chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
            | .panic => ⌜False⌝
            | .err =>
              ∃ₛ (pa sa : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
                ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
                  slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
                MdpClosureReadyPost m (ab 0 + 0x7f8#64) (ab 0) (ab 0 + 0x7d8#64) ctPtr remotePtr localPtr sessPtr
                  idPtr opkPtr spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
                  rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
            | .ok (pt, c1, c2, c4, c5, c6, c7) =>
              ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
                ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
                  slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
                MdpClosureReadyPost m (ab 0 + 0x7f8#64) (ab 0) (ab 0 + 0x7d8#64) ctPtr remotePtr localPtr sessPtr
                  idPtr opkPtr spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt)
                  rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa) ⊢
          ∃ₛ (optPt : Option (List (BitVec 8))) (Frame : SepProp), P_uni optPt Frame := by
        cases hres : handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
            chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
        | panic =>
          refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
        | err =>
          refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
            sepExists_elim fun c1 => sepExists_elim fun c2 => sepExists_elim fun c4 =>
            sepExists_elim fun c5 => sepExists_elim fun c6 => sepExists_elim fun c7 =>
            sepExists_elim fun np' => sepExists_elim fun tp' =>
            pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
          let F_err := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr np'
            dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa'
          have hOut : PollReadyVecResultOwn m.Block sretPtr none ∗ ptsTo sp0 dqSp stackArgs ∗ F_err ⊢ outerPost sp0 := by
            dsimp only [outerPost, res]; rw [hres]
            refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
            refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
            refine Entails.trans ?_ (sepExists_intro _ c4); refine Entails.trans ?_ (sepExists_intro _ c5)
            refine Entails.trans ?_ (sepExists_intro _ c6); refine Entails.trans ?_ (sepExists_intro _ c7)
            refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
            exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
          have hP : MdpClosureReadyPost m (ab 0 + 0x7f8#64) (ab 0) (ab 0 + 0x7d8#64) ctPtr remotePtr localPtr
              sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
              rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ⊢ P_uni none F_err :=
            pure_sepConj_intro_left hOut (by dsimp only [MdpClosureReadyPost, F_err]; exact Entails.rfl)
          exact Entails.trans hP (Entails.trans (sepExists_intro (P_uni none) F_err)
            (sepExists_intro (fun o => ∃ₛ F, P_uni o F) none))
        | ok val =>
          rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
          refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
            sepExists_elim fun np' => sepExists_elim fun tp' =>
            pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
          let F_ok := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr np'
            dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa'
          have hOut : PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ ptsTo sp0 dqSp stackArgs ∗ F_ok ⊢ outerPost sp0 := by
            dsimp only [outerPost, res]; rw [hres]
            refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
            refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
            exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
          have hP : MdpClosureReadyPost m (ab 0 + 0x7f8#64) (ab 0) (ab 0 + 0x7d8#64) ctPtr remotePtr localPtr
              sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt)
              rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ⊢ P_uni (some pt) F_ok :=
            pure_sepConj_intro_left hOut (by dsimp only [MdpClosureReadyPost, F_ok]; exact Entails.rfl)
          exact Entails.trans hP (Entails.trans (sepExists_intro (P_uni (some pt)) F_ok)
            (sepExists_intro (fun o => ∃ₛ F, P_uni o F) (some pt)))
      sep_rw [hpost_uni]
      simp only [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun optPt => sepExists_elim fun Frame => ?_
      dsimp only [P_uni]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hOut => ?_
      sep_rw [relocHead_pollReadyVecResult m.Block optPt (ab 0 + 0x7f8#64) sretPtr hsret_48]
      simp only [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun w0 => sepExists_elim fun bs40 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜w0 ≠ (-3#64 : BitVec 64) ∧ bs40.length = 40⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hw0_ne, hl40⟩ => ?_
      prog_steps_block
      have hcond_true : (!decide (w0 + 3#64 = 0#64)) = true := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro heq; apply hw0_ne; bv_omega
      prog_branch_true
      prog_enter
      have hpack_src : (ptsToU64 (ab 0 + 0x7f8#64) .full w0 ∗
            ptsTo ((ab 0 + 0x7f8#64) + 8#64) .full bs40) =
          (ptsToU128 (ab 0 + 0x7f8#64) .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
            ptsToU128 (ab 0 + 0x808#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
            ptsToU128 (ab 0 + 0x818#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_u64_tail40_eq_u128x3 (ab 0 + 0x7f8#64) w0 hl40
      sep_rw [Entails.of_eq hpack_src]
      have hsret_split : ptsToUninit sretPtr 48 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 32#64) 16) := by
        rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 32) (by omega),
            ptsToUninit_add (addr := sretPtr + BitVec.ofNat 64 16) (m := 16) (n := 16) (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hsret_split]
      prog_steps_block
      repeat (first
        | simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        | prog_enter
        | prog_steps_block)
      dsimp only [ProofLib.V4.Val.encodeLE]
      have hrepack_sret :
          (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (leBytes64 w0 ++ bs40) 0)) ∗
            ptsTo (sretPtr + 16#64) .full (leBytes128 (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0)) ∗
            ptsTo (sretPtr + 32#64) .full (leBytes128 (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0))) =
          (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) :=
        (ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm
      sep_rw [Entails.of_eq hrepack_sret]
      sep_rw [Entails.of_eq hstackArgs_split.symm]
      have hreclaim := reclaim_epilogue_2096 (ab 0) wakerVt
        (word128OfBytesLE (leBytes64 w0 ++ bs40) 0)
        (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0)
        (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)
      have hwand_out :
          (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
              PollReadyVecResultOwn m.Block sretPtr optPt) ∗
            (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
            ptsTo sp0 dqSp stackArgs ∗ Frame) ⊢ outerPost sp0 := by
        refine Entails.trans (by sep_perm : _ ⊢
          (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
              PollReadyVecResultOwn m.Block sretPtr optPt) ∗
            (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40)) ∗
          (ptsTo sp0 dqSp stackArgs ∗ Frame)) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) hOut
      refine Entails.trans (by sep_cancel : _ ⊢
        (ptsToUninit (ab 0) 0x2c0 ∗ ptsToU8 (ab 0 + 0x2c0#64) .full 1#8 ∗
          ptsToUninit (ab 0 + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn (ab 0 + 0x7d8#64) wakerVt ∗
          ptsToUninit (ab 0 + 0x7f0#64) 8 ∗
          ptsToU128 (ab 0 + 0x7f8#64) .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
          ptsToU128 (ab 0 + 0x808#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
          ptsToU128 (ab 0 + 0x818#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0) ∗
          ptsToUninit (ab 0 + 0x828#64) 8) ∗
        (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
            PollReadyVecResultOwn m.Block sretPtr optPt) ∗
          (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
          ptsTo sp0 dqSp stackArgs ∗ Frame)) ?_
      refine Entails.trans (sepConj_mono_left _ hreclaim) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      exact AtomSep.bupd_mono (sepConj_mono_right _ hwand_out)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
