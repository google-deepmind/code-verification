/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecMain2
public import LibsignalBinary.Proofs.Cli.MainExecMain3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey3
public import LibsignalBinary.Proofs.Runtime.Defs
import BugInjection.Proofs.Computational.Bug16.MainRecvV5Run
import BugInjection.Proofs.Computational.Bug16.MainRecvV5Exec

/-!
# `Bug16` `libsignal_cli::run` & `main` `Call::Recv` Dirty-Session Error Path

Thin ProofLib V5 glue connecting `Bug16.DecryptPrekey3` (`bug16_decrypt_prekey_ok`),
`Bug16.MainRecvV5Run` (`cli_run_recv_prekey_dirty_err_ok`), and `Bug16.MainRecvV5Exec`
(`cli_exec_main_recv_dirty_err_ok`): `store_session` eagerly writes `sessions/<alice>` to disk
(`fsTreeOwn .full dirtyTree`), `decrypt_prekey` returns `Err` (`PollReadyVecResultOwn none`),
`libsignal_cli::run` drops the in-memory `Stores` and returns `Err`, and `main` exits with
code `1`, unchanged `stdout`/`stderr`, and `fsTreeOwn .full dirtyTree` still committed on disk.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug16.MainRecv

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo fdCredit fsTreeOwn stdinStream stdoutStream stderrStream)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Runtime.Defs (utf8Validate)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData ProtoChainData)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (pksmTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (pksmTryFromSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.MainRunDefs (addressFileBytes CliMainRunLeafDeps)
open LibsignalBinary.Proofs.Cli.MainExecDefs (mainStackNeed MainCalleeDeps)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (CoinsTreeValid)
open LibsignalBinary.Proofs.Cli.MainExecMain3 (cliMainSym)
open LibsignalBinary.Generated.Cli (cst8Atom)
open BugInjection.Proofs.Computational.Bug16.StoreSession (bug16WriteTree)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (bug16DecryptPrekeyAtom Bug16MdpDeps)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey3 (
  Bug16MdpWitnessHyps bug16MdpClosurePhys bug16MdpClosureSlots bug16MdpClosureStack
  bug16DecryptPrekeySpec bug16_decrypt_prekey_ok)
open BugInjection.Proofs.Computational.Bug16.Kit (B16Wit)
open BugInjection.Proofs.Computational.Bug16.MainRecvV5Run (
  dirtyDecryptPrekeySpec cli_run_recv_prekey_dirty_err_ok)
open BugInjection.Proofs.Computational.Bug16.MainRecvV5Exec (
  dirtyRunRecvSpec dirtyCliMainRecvSpec cli_exec_main_recv_dirty_err_ok)

/-- Predicate asserting the five unchanged `B16Wit` directories start empty. -/
abbrev B16EmptyCh (w : B16Wit) : Prop :=
  w.chIdOwn = [] ∧ w.chIdPeers = [] ∧ w.chSpk = [] ∧ w.chOt = [] ∧ w.chLr = []

/-- Physical heap budget for `libsignal_cli::run` on the `Bug16` witness path. -/
@[expose] def bug16CliRunPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  DIR_GET_PHYS + 1200040 + pops.tryFromPhys + bug16MdpClosurePhys pops sops bobSd1 sc

/-- VA-slot budget for `libsignal_cli::run` on the `Bug16` witness path. -/
@[expose] def bug16CliRunSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  DIR_GET_SLOTS + 32 + pops.tryFromSlots + bug16MdpClosureSlots pops sops bobSd1 sc

/-- Hardware stack budget for `libsignal_cli::run` on the `Bug16` witness path. -/
@[expose] def bug16CliRunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10832 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    pops.callStack + (2160 + bug16MdpClosureStack m pops sops)

/-- Physical heap budget for `bug16MainRecvSpec`. -/
@[expose] def bug16MainPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + bug16CliRunPhys pops sops bobSd1 sc

/-- VA-slot budget for `bug16MainRecvSpec`. -/
@[expose] def bug16MainSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + bug16CliRunSlots pops sops bobSd1 sc

/-- `AbiSpec` for `main` (`pl.symAddr cliMainSym`) on the `Bug16` `recv <alice>` witness:
returns exit code `1#64`, unchanged `stdout`/`stderr`, and `fsTreeOwn .full dirtyTree`! -/
@[expose] def bug16MainRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (coinsBs body prevOut prevErr : List (BitVec 8)) (w : B16Wit)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m (bug16CliRunStack m pops sops)
  pre := fun rb =>
    let v : ValidCliArgv := .recv peerAddrText
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
      pairs.length = v.rawArgs.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k]) ∧
      (∀ a ∈ v.rawArgs, PrintableAsciiArg a) ∧ ArgvFitsInitialStack v.rawArgs ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      CoinsTreeValid w.tree (some coinsBs) ∧
      parseCliAddress uuidTryParse v.addrBytes = some (w.rName, w.rDev) ∧
      coinsBs.length ≤ FILE_CAP ∧ (3#8 :: body).length ≤ STDIN_CAP ∧
      bug16MainPhys pops sops w.bobSd1 w.sc ≤ physAvail ∧
      bug16MainSlots pops sops w.bobSd1 w.sc ≤ slotsAvail⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
    stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
    fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full w.tree ∗
    stdoutStream prevOut ∗ stderrStream prevErr ∗ m.Heap physAvail slotsAvail
  post := fun _ rbOut =>
    let addrTxt := addressTextBytes w.rName w.rDev
    let dirtyTree := bug16WriteTree w.tree sessionsDirBytes addrTxt w.serBytes
    ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
      ⌜physAvail - bug16MainPhys pops sops w.bobSd1 w.sc ≤ pa' ∧
        slotsAvail - bug16MainSlots pops sops w.bobSd1 w.sc ≤ sa' ∧
        rbOut.x0 = 1#64⌝ ∗
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
      CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
      fsTreeOwn .full dirtyTree ∗ stdoutStream prevOut ∗ stderrStream prevErr

#derive_abi_frames bug16MainRecvSpec

/-- Verifies `main` (`pl.symAddr cliMainSym`) on the `Bug16` `recv <alice>` witness: exits with
`x0 = 1#64`, unchanged `stdout`/`stderr`, and `fsTreeOwn .full dirtyTree` committed on disk! -/
theorem bug16_cli_exec_main_recv_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    {rd re rp rs abortRunEnv}
    (mainDeps : MainCalleeDeps onExit pl ctx m rd re rp rs (bug16CliRunStack m pops sops) abortRunEnv)
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (leafDeps : CliMainRunLeafDeps onExit pl ctx m)
    (hpksm : ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack))
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (coinsBs body prevOut prevErr addrBs : List (BitVec 8)) (w : B16Wit)
    (physAvail slotsAvail : Nat)
    (hvalid_id : DirValidRead w.tree [] [] addressFileBytes)
    (hdg : dirGetOpt w.tree.entries [] [] addressFileBytes = some addrBs)
    (hutf : utf8Validate addrBs = none)
    (haddr : parseCliAddress uuidTryParse addrBs = some (w.lName, w.lDev))
    (hparse : pksmParse body = some w.pm) (hch : B16EmptyCh w)
    (hw : Bug16MdpWitnessHyps pops sops w) :
    AbiCallOk onExit (pl.symAddr cliMainSym) ctx
      (bug16MainRecvSpec m pops sops argv0Ptr peerAddrText pairs coinsBs body prevOut prevErr w
        physAvail slotsAvail) := by
  unfold cliMainSym; rw [mainDeps.placement.cli.sym_main]
  let addrTxt := addressTextBytes w.rName w.rDev
  let dirtyTree := bug16WriteTree w.tree sessionsDirBytes addrTxt w.serBytes
  have hdec_dirty : ∀ sr ctP rP lP sP iP oP spkP kpkP pa sa,
      AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
        (dirtyDecryptPrekeySpec m sr ctP rP lP sP iP oP spkP kpkP
          .full .full (.own AtomSep.Qp.full.div2) .full .full .full .full .full
          w.pm w.pm.message.addresses w.rName w.lName w.rDev w.lDev w.tree dirtyTree w.serBytes
          prevOut prevErr
          (bug16MdpClosurePhys pops sops w.bobSd1 w.sc)
          (bug16MdpClosureSlots pops sops w.bobSd1 w.sc)
          (2160 + bug16MdpClosureStack m pops sops) pa sa) := by
    intro sr ctP rP lP sP iP oP spkP kpkP pa sa
    rw [hsym_dec]
    have h0 := bug16_decrypt_prekey_ok m d sr ctP rP lP sP iP oP spkP kpkP
      (dqCt := .full) (dqR := .full) (dqL := .own AtomSep.Qp.full.div2)
      (dqIdOwn := .full) (dqIdPeers := .full) (dqSpk := .full) (dqOt := .full) (dqLr := .full)
      (innerAddrs := w.pm.message.addresses) (w := w) (outBs := prevOut) (errBs := prevErr)
      (physAvail := pa) (slotsAvail := sa) hcst8_ro hcst8_bnd hw
    rcases hch with ⟨hc1, hc2, hc3, hc4, hc5⟩
    refine AbiCallOk.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_) h0
    · dsimp only [dirtyDecryptPrekeySpec, bug16DecryptPrekeySpec,
        BugInjection.Proofs.Computational.Bug16.DecryptPrekey3.B16StoresAt,
        BugInjection.Proofs.Computational.Bug16.Kit.B16StoresOwn]
      rw [hc1, hc2, hc3, hc4, hc5]
      sep_perm
    · dsimp only [dirtyDecryptPrekeySpec, bug16DecryptPrekeySpec,
        BugInjection.Proofs.Computational.Bug16.DecryptPrekey3.B16StoresAt,
        BugInjection.Proofs.Computational.Bug16.Kit.B16StoresOwn, dirtyTree, addrTxt]
      refine AtomSep.sepExists_mono fun _ => AtomSep.sepExists_mono fun _ => ?_
      rw [hc1, hc2, hc3, hc4, hc5]
      sep_perm
  have hrun : ∀ sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape pa sa,
      AbiCallOk onExit (pl.atomAddr LibsignalBinary.Proofs.Cli.HrmSpecs.cliRunAtom.id) ctx
        (dirtyRunRecvSpec m (bug16CliRunPhys pops sops w.bobSd1 w.sc)
          (bug16CliRunSlots pops sops w.bobSd1 w.sc) (bug16CliRunStack m pops sops)
          sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape w.rName w.rDev
          w.tree dirtyTree body coinsBs prevOut prevErr pa sa) := by
    intro sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape pa sa
    exact cli_run_recv_prekey_dirty_err_ok m pops.tryFromPhys pops.tryFromSlots pops.callStack
      (bug16MdpClosurePhys pops sops w.bobSd1 w.sc)
      (bug16MdpClosureSlots pops sops w.bobSd1 w.sc)
      (2160 + bug16MdpClosureStack m pops sops)
      leafDeps hpksm mainDeps.placement mainDeps.loadedCtx mainDeps.runtimeCtx mainDeps.mallocCtx
      sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape addrBs body coinsBs prevOut prevErr
      w.rName w.lName w.rDev w.lDev w.pm w.serBytes w.tree dirtyTree pa sa
      hdec_dirty hvalid_id hdg hutf haddr hparse
  exact cli_exec_main_recv_dirty_err_ok m
    (bug16CliRunPhys pops sops w.bobSd1 w.sc)
    (bug16CliRunSlots pops sops w.bobSd1 w.sc)
    (bug16CliRunStack m pops sops)
    argv0Ptr peerAddrText pairs w.rName w.rDev w.tree dirtyTree
    coinsBs body prevOut prevErr physAvail slotsAvail
    mainDeps.placement mainDeps.loadedCtx mainDeps.mainCode
    mainDeps.runtimeCtx mainDeps.mallocCtx mainDeps.address_ok hrun

end BugInjection.Proofs.Computational.Bug16.MainRecv
