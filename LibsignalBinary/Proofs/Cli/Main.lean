/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.Stores1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.MainExecParse1
import LibsignalBinary.Proofs.Cli.MainExecMain2
import LibsignalBinary.Proofs.Cli.MainExecMain3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.Handshake
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecKeygenTop
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge

/-!
# Whole-Crate `libsignal-cli` Top-Level Assembly (`Cli.Main`)

Wires all internal `Cli` subsystems (`Io`, `Coins`, `Parse`, `StoresDrop`, `Stores`, `SpqrSend`,
`Handshake`, `Ratchet`, `MainRun`, `MainExec`, `MainExecStartup`, `MainBridge`, and `MainDeps`)
into the turnkey theorem `cli_extended_elf_correct_of_deps` concluding `CliExtendedElfCorrect elf`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Main

open Arm64
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN bytesOfString initFsState)
open AtomSep (
  SepProp SepPersistent Dfrac GName VaGranularity Entails MachineRegs AbiCallOk Reaches StackBelow
  memPool emp regsOwn stdinStream fdCredit fdCredit_add stdoutStream stderrStream fsTreeOwn cStringOfBytes
  false_elim pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  sepExists_elim sepConj_emp sepConj_mono sepConj_mono_right sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess CliRejectsMalformedCommandLine
  cliProcessInputs cliRun filesOf fsView fsView_initFsState maxPlaintextBytes
  PrintableAsciiArg ArgvFitsInitialStack ArgvShapeOk LoadablePath
  realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliAllLoadedCtx
  LibsignalCliCoreLoaded LibsignalCliStaticLoaded LibsignalCliStaticWritable
  libsignalCliStaticLoaded_to_core libsignalCliStaticLoaded_to_wire libsignalCliStaticLoaded_to_cliAll
  libsignalCliStaticLoaded_to_cliStoresDirPut
  libsignalCliStaticLoaded_to_hrm libsignalCliStaticLoaded_to_handshakeInit
  libsignalCliStaticLoaded_to_tryDecrypt
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (decodeVarintSlowCallSpec ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Cli.Spec (CliExtendedElfCorrect)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP STDIN_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS)
open LibsignalBinary.Proofs.Cli.Stores1 (CliStoresTraitSymPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  kemPublicKeyLengthSym serviceIdParseSym kemPublicKeyLengthSpec serviceIdParseSpec CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (otrEncryptPhysNeed otrEncryptSlotsNeed)
open LibsignalBinary.Proofs.Cli.SpqrSend (spqrSendPhysNeed spqrSendSlotsNeed)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores CliHrmContracts
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitPhys handshakeInitSlots)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyPhys handshakeDecPrekeySlots
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetPhys ratchetSlots)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  CLI_RUN_FIXED_PHYS CLI_RUN_FIXED_SLOTS cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (CoinsTreeValid)
open LibsignalBinary.Proofs.Cli.MainExecMain3 (cliMainWillPanic)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  COMMIT_PHYS COMMIT_SLOTS MAIN_MALFORMED_PHYS MAIN_MALFORMED_SLOTS
  commitStoresTree mainStackNeed MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliStartupPlacement cliMainSym cliMuslAllocDepsGib2 cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
  fsViewOfEntries fsView_eq_fsViewOfEntries
  SampleNttStuckAdequacyDet sampleNttStuckAdequacyDet_holds
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortTidEnv CliAbortRunEnv CliAbortPre
  cliAbortTidEnv_to_runEnv cliAbortRunEnv_with_fsTree
  CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2
  cli_elf_run_plain_adequacy_of_main_gib2 cli_elf_runsTo_of_main_gib2
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (StdFsTree ValidComp)
open LibsignalBinary.Proofs.Cli.MainBridge5 (CliProtocolFullLawsFor)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  defaultHrmModelOps mainValidPhys_default_le mainValidSlots_default_le
  cmdAddrBytes cmdEffInput cmdWithinStdinCap cmdIsSend cmdToCallVal cliExecEval
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  spqrSendStackMax otrEncryptStackMax hrmStackMax concreteStoresSpqrOps hrmStack_bounds
  CliExternalSubsystemDeps mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)

export LibsignalBinary.Proofs.LinkBase (CliAllPlacement CliAllLoadedCtx)
export MainExecStartup1 (CliStartupPlacement SampleNttStuckAdequacyDet sampleNttStuckAdequacyDet_holds)
export MainExecStartup2 (CliAbortEnv CliAbortTidEnv CliAbortRunEnv CliAbortPre)
export MainExecStartup (cliMkMallocngGib2)
export MainDeps (
  spqrSendStackMax otrEncryptStackMax hrmStackMax concreteStoresSpqrOps CliExternalSubsystemDeps
)

/-! ## 1. `Cmd` ↔ `ValidCliArgv` Alignment & `cliMainPost` Helpers -/

private def validArgvOfCmd : Cmd → MainExec.ValidCliArgv
  | .init peer b => .init peer.text b
  | .send peer => .send peer.text
  | .recv peer => .recv peer.text
  | .keygen me _ => .send me.text

private theorem validArgvOfCmd_props (cmd : Cmd) (stdin : List (BitVec 8))
    (hnot_kg : ∀ me n, cmd ≠ .keygen me n) :
    (validArgvOfCmd cmd).rawArgs = cmd.argv ∧
    (validArgvOfCmd cmd).addrBytes = cmdAddrBytes cmd ∧
    MainExec.validEffInput (validArgvOfCmd cmd) stdin = cmdEffInput cmd stdin ∧
    MainExec.validWithinStdinCap (validArgvOfCmd cmd) stdin = cmdWithinStdinCap cmd stdin ∧
    MainExec.validIsSend (validArgvOfCmd cmd) = cmdIsSend cmd ∧
    (∀ pn pd, (validArgvOfCmd cmd).toCallVal pn pd = cmdToCallVal cmd pn pd) := by
  cases cmd with
  | init _ _ | send _ | recv _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | keygen me n => exact absurd rfl (hnot_kg me n)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem vacuous_cliRun_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rstk : Nat)
    (sr cp sp ip np : BitVec 64) (di df dt : Dfrac) (tree : FsTree)
    (c : ExtDepsTypes.CliCallVal) (st : ExtDepsTypes.StoresState)
    (inp tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr HrmSpecs.cliRunAtom.id) ctx
      (HrmSpecs.cliRunSpec m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
        (fun _ => 0) (fun _ => 0) rstk emp sr cp sp ip np di df dt tree c st inp tp pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [HrmSpecs.cliRunSpec]
  exact ParseAlloc.reaches_pure_4th fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _⟩ =>
    False.elim hf

private theorem coinsTreeValid_of_initFsState (i : Inputs) (coins : List (BitVec 8))
    (hcoins : (initFsState (cliProcessInputs i)).entries
      (normalizePath (cStringOfBytes MainExec.coinsPathBytes)) = some (.file coins)) :
    CoinsTreeValid (initFsState (cliProcessInputs i)).tree (some coins) := by
  have hstd : StdFsTree (initFsState (cliProcessInputs i)).tree := StdFsTree.initFsState _
  have hstr : cStringOfBytes MainExec.coinsPathBytes = "coins" := by decide
  have hnorm : normalizePath (cStringOfBytes MainExec.coinsPathBytes) = ["coins"] := by decide
  have hvc : ValidComp "coins" := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hent : (initFsState (cliProcessInputs i)).tree.entries ["coins"] = some (.file coins) := by
    rw [← hnorm]; exact hcoins
  have hnd : (initFsState (cliProcessInputs i)).tree.entries ["coins"] ≠ some .dir := by
    rw [hent]; intro h; cases h
  unfold CoinsTreeValid
  dsimp only [Option.map]
  rw [hnorm, hstr]
  refine ⟨hent, ?_, (hstd.fsTreePathHasMode_file hent).1⟩
  rw [hstd.resolveAtPath_single hvc hnd]; rfl

private def cliExecTarget
    (re : (FsPath → Option FsEntry) → ExtDepsTypes.CliCallVal → ExtDepsTypes.StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmSpecs.HrmEval (ExtDepsTypes.StoresState × List (BitVec 8)))
    (cmd : Cmd) (tree0 : FsTree) (coins origStdin : List (BitVec 8)) :
    List (BitVec 8) × FsTree × Bool :=
  match parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => ([], tree0, false)
  | some (pn, pd) =>
    if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
      if cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length then ([], tree0, false)
      else match re tree0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | .panic => ([], tree0, true)
        | .err => ([], tree0, false)
        | .ok (st', out) => (out, commitStoresTree tree0 st', false)
    else ([], tree0, false)

private theorem cliAbort_pre_align
    (re : (FsPath → Option FsEntry) → ExtDepsTypes.CliCallVal → ExtDepsTypes.StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmSpecs.HrmEval (ExtDepsTypes.StoresState × List (BitVec 8)))
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (fs0 : FsState) (coins origStdin : List (BitVec 8))
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin))
    {abortEnv : SepProp} (herr_stream : abortEnv ⊢ stderrStream []) :
    let v := validArgvOfCmd cmd
    abortEnv ⊢
      (if cliMainWillPanic re v fs0.tree (some coins) origStdin
        then ⌜Q .aborted⌝ ∗ abortEnv else stderrStream []) := by
  dsimp only
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := validArgvOfCmd_props cmd origStdin hnot_kg
  cases hpan : cliMainWillPanic re (validArgvOfCmd cmd) fs0.tree (some coins) origStdin with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact herr_stream
  | true =>
    simp only [↓reduceIte]
    unfold cliMainWillPanic at hpan
    dsimp only [Option.getD] at hpan
    rw [hv_addr, hv_win, hv_send, hv_eff] at hpan
    unfold cliExecEval at hQ
    cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
    | none => rw [haddr] at hpan; cases hpan
    | some p =>
      rcases p with ⟨pn, pd⟩
      rw [haddr] at hpan; dsimp only at hpan; rw [hv_call] at hpan
      rw [haddr] at hQ; dsimp only at hQ
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not] at hpan
      rcases hpan with ⟨⟨⟨hc1, hc2⟩, hnover⟩, hreP⟩
      have hnover' : ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length) := by
        intro ⟨hs, hgt⟩
        rcases hnover with h1 | h2
        · exact Bool.false_ne_true (h1.symm.trans hs)
        · exact h2 hgt
      simp only [hc1, hc2, and_self, hnover', ↓reduceIte] at hQ
      cases hre : re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
      | panic =>
        rw [hre] at hQ
        exact pure_sepConj_intro_left hQ Entails.rfl
      | err =>
        change (re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins).isPanic = true at hreP
        rw [hre] at hreP; cases hreP
      | ok val =>
        change (re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins).isPanic = true at hreP
        rw [hre] at hreP; cases hreP

private theorem cliMainPost_align {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (re : (FsPath → Option FsEntry) → ExtDepsTypes.CliCallVal → ExtDepsTypes.StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmSpecs.HrmEval (ExtDepsTypes.StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n) (fs0 : FsState)
    (coins origStdin : List (BitVec 8)) (pa sa : Nat) (rbOut : MachineRegs)
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin)) :
    let v := validArgvOfCmd cmd
    let t := cliExecTarget re cmd fs0.tree coins origStdin
    (MainExec.cliMainPost m re rp rs v fs0.tree (some coins) origStdin [] [] pa sa rbOut ∗
      emp ∗ emp) ⊢
      ∃ₛ code : Nat,
        ⌜code < 256 ∧ rbOut.x0 = BitVec.ofNat 64 code ∧
          Q (.exited code t.1 (fsViewOfEntries t.2.1.entries))⌝ ∗
        stdoutStream t.1 ∗ stderrStream [] ∗ fsTreeOwn .full t.2.1 := by
  dsimp only
  let bud (code : BitVec 64) (pa' sa' : Nat) : Prop :=
    pa - MainExec.mainValidPhys rp origStdin.length ≤ pa' ∧
    sa - MainExec.mainValidSlots rs origStdin.length ≤ sa' ∧ rbOut.x0 = code
  have hmk : ∀ {Rest : SepProp} (code : Nat) (out : List (BitVec 8)) (tr : FsTree),
      code < 256 → rbOut.x0 = BitVec.ofNat 64 code →
      Q (.exited code out (fsView { fs0 with tree := tr })) →
      (Rest ⊢ stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr) →
      Rest ⊢ ∃ₛ c : Nat,
        ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
          Q (.exited c out (fsViewOfEntries tr.entries))⌝ ∗
        stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr := by
    intro Rest code out tr hc hr hq hsp
    have hfv : fsView { fs0 with tree := tr } = fsViewOfEntries tr.entries := fsView_eq_fsViewOfEntries _
    rw [hfv] at hq
    exact Entails.trans hsp (Entails.trans
      (pure_sepConj_intro_left (And.intro hc (And.intro hr hq)) Entails.rfl)
      (sepExists_intro (fun c =>
        ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
          Q (.exited c out (fsViewOfEntries tr.entries))⌝ ∗
        stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr) code))
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := validArgvOfCmd_props cmd origStdin hnot_kg
  unfold MainExec.cliMainPost; unfold cliExecEval at hQ
  dsimp only [Option.getD, List.nil_append]
  rw [hv_addr, hv_eff, hv_win, hv_send]
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    have ht : cliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
      simp [cliExecTarget, haddr]
    rw [ht]; rw [haddr] at hQ; dsimp only at hQ ⊢
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗ (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
    exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 2 [] fs0.tree (by decide) hr0 hQ Entails.rfl
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; rw [hv_call]
    by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · simp only [hcap.1, hcap.2, and_self, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      by_cases hover : cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
      · have ht : cliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
          simp [cliExecTarget, haddr, hcap.1, hcap.2, hover.1, hover.2]
        have hover2 : MainExec.MAX_SEND_PLAINTEXT < origStdin.length := hover.2
        rw [ht]; simp only [hover.1, hover.2, hover2, and_self, ↓reduceIte] at hQ ⊢
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun cPtr => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗ (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 1 [] fs0.tree (by decide) hr0 hQ Entails.rfl
      · have hnover' : ¬ (cmdIsSend cmd = true ∧ MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := hover
        simp only [hover, hnover', ↓reduceIte] at hQ ⊢
        rw [show fs0.entries = fs0.tree.entries from rfl] at hQ
        cases hre : re fs0.tree.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | panic =>
          exact Entails.trans (AtomSep.sepConj_elim_left _ _) (false_elim _)
        | err =>
          have ht : cliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
            simp [cliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          rw [ht]; rw [hre] at hQ; dsimp only at hQ
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗ (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 1 [] fs0.tree (by decide) hr0 hQ Entails.rfl
        | ok val =>
          rcases val with ⟨st', out⟩
          have ht : cliExecTarget re cmd fs0.tree coins origStdin = (out, commitStoresTree fs0.tree st', false) := by
            simp [cliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          rw [ht]; rw [hre] at hQ; dsimp only at hQ
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 0#64 pa' sa'⌝ ∗ (stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full (commitStoresTree fs0.tree st'))) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
            hmk 0 out (commitStoresTree fs0.tree st') (by decide) hr0 hQ Entails.rfl
    · have ht : cliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
        simp [cliExecTarget, haddr, hcap]
      rw [ht]; simp only [hcap, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗ (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 2 [] fs0.tree (by decide) hr0 hQ Entails.rfl

/-! ## 2. Master Whole-ELF Assembly Theorem (`cli_extended_elf_correct_of_deps`) -/

private theorem cli_elf_rejects_malformed_gib2 {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx rstk : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hrstk : rstk ≤ 5242880)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmal_main : ∀ (args : List String) {onExit : ProcessOutcome → Prop} {ctx : SepProp}
        [SepPersistent ctx] (m : MallocngIface onExit pl) (argv0Ptr : BitVec 64)
        (pairs : List (BitVec 64 × List (BitVec 8))),
        (ctx ⊢ LoadedCtx) → (ctx ⊢ CliAllLoadedCtx pl) → (ctx ⊢ RuntimeLoadedCtx pl) →
        (ctx ⊢ m.Ctx) → 64 ≤ m.reallocStackNeed →
        AbiCallOk onExit (pl.symAddr cliMainSym) ctx
          { stackNeed := mainStackNeed m rstk
            pre := fun rb =>
              ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
                pairs.length = args.length ∧
                (∀ k (hk : k < pairs.length) (hk' : k < args.length),
                  pairs[k].2 = bytesOfString args[k]) ∧
                (∀ a ∈ args, PrintableAsciiArg a) ∧ ArgvFitsInitialStack args ∧
                ArgvShapeOk args = false ∧ (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
                MAIN_MALFORMED_PHYS ≤ 2 ^ 30 ∧ MAIN_MALFORMED_SLOTS ≤ 130800⌝ ∗
              CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap (2 ^ 30) 130800
            post := fun _ rbOut =>
              ∃ₛ (pa' sa' : Nat),
                ⌜2 ^ 30 - MAIN_MALFORMED_PHYS ≤ pa' ∧ 130800 - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                  rbOut.x0 = 2#64⌝ ∗ m.Heap pa' sa' }) :
    CliRejectsMalformedCommandLine (cliRun elf) := by
  intro i hascii hfit hmal hdirs hfiles _
  let target : Outcome := .exited 2 [] (fsView (initFsState (cliProcessInputs i)))
  have hrun_eq : cliRun elf i = some target := by
    refine (cli_elf_runsTo_of_main_gib2 (o := target)
      (finalOut := []) (finalTree := (initFsState (cliProcessInputs i)).tree)
      hpl htls hwf hentry hphdr hphent hphnum hbrk hascii hfit hdirs hfiles (fun _ hl => hcarve hl)
      hloaded_static hloaded_cli hwritable fun s0 hload γ lseFlag featWord _ => ?_).2
    let m := cliMkMallocngGib2 hpl s0.sp i (· = target) phdrAddr phnum γ
    have h64 : 64 ≤ m.reallocStackNeed := by
      dsimp [m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
        VerifiedLibraries.Mallocng.mkMallocngIfaceGib2,
        cliMuslAllocDepsGib2, VerifiedLibraries.MuslRust.muslAllocVmaDepsIfaceAt]
      decide
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have hv0 := cliInputs0_valid hascii hfit
    let pairs := transparentArgvPairs (cliInputs0 i)
    have hplen := transparentArgvPairs_cliInputs0_length i
    let tree0 := (initFsState (cliProcessInputs i)).tree
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
    have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := Entails.trans hload_proj hloaded_cli
    have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
      Entails.trans hload_proj
        (Entails.trans hloaded_static (by unfold LibsignalCliStaticLoaded LibsignalCliCoreLoaded; sep_cancel))
    have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    refine ⟨_, false, CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗
      fdCredit 1 ∗ fsTreeOwn .full tree0 ∗ stdoutStream [] ∗ SpqrWritableInit pl ∗
      fdCredit (FsState.maxOpenFds - 4), ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_,
      hmal_main i.argv m (execveArgvPtr s0.sp) pairs hload_proj hcli_ctx hrt_ctx hm_ctx h64, ?_, ?_⟩
    · dsimp only; unfold mainStackNeed
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le; omega
    · intro rb_in hx0 hx1
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound hv0
      dsimp only [CliMainSpatialPre, pairs, tree0, VaGranularity.initSupply]
      simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
      conv => rhs; rw [AtomSep.sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, fun k hk _ => transparentArgvPairs_cliInputs0_snd i k hk,
          hascii, hfit, hmal, htail_bnd, by decide, by decide⟩
        (by sep_perm)
    · intro _ rb_out _ _ _
      dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      have hpure_p :
          ((⌜2 ^ 30 - MAIN_MALFORMED_PHYS ≤ pa' ∧ 130800 - MAIN_MALFORMED_SLOTS ≤ sa' ∧ rb_out.x0 = 2#64⌝ ∗
              m.Heap pa' sa') ∗
            (CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗ fdCredit 1 ∗
              fsTreeOwn .full tree0 ∗ stdoutStream [] ∗ SpqrWritableInit pl ∗
              fdCredit (FsState.maxOpenFds - 4)) ∗
            CliAbortEnv pl tp tdataBytes) ⊢
          ⌜2 ^ 30 - MAIN_MALFORMED_PHYS ≤ pa' ∧ 130800 - MAIN_MALFORMED_SLOTS ≤ sa' ∧ rb_out.x0 = 2#64⌝ ∗
            (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full tree0) := by
        dsimp only [CliAbortEnv]; sep_cancel
      refine Entails.trans hpure_p (pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => ?_)
      refine Entails.trans ?_ (sepExists_intro
        (fun code =>
          ⌜code < 256 ∧ rb_out.x0 = BitVec.ofNat 64 code ∧
            Outcome.exited code [] (fsViewOfEntries tree0.entries) = target⌝ ∗
          stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full tree0) 2)
      exact pure_sepConj_intro_left ⟨by decide, hr0,
        congrArg (Outcome.exited 2 []) (fsView_eq_fsViewOfEntries (initFsState (cliProcessInputs i))).symm⟩ Entails.rfl
  rw [hrun_eq]; dsimp only [target]; rw [fsView_initFsState]; rfl

set_option maxHeartbeats 400000 in
/-- Master whole-process theorem concluding `CliExtendedElfCorrect elf` from static ELF/TLS carving,
`CliProtocolFullLaws`, `.gib2` memory/stack bounds, and `CliExternalSubsystemDeps`. -/
theorem cli_extended_elf_correct_of_deps {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    {pops : CliProtocolModelOps} {B : CliSpqrSendBudgets}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    (scp scs kcp kcs dmp dms amp ams callocStack hookStack otrMaxPhys otrMaxSlots : Nat)
    (hpl : CliStartupPlacement pl entryAddr) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hlog_al : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl) (hadeq : SampleNttStuckAdequacyDet elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hloaded_wire : LoadedCtx ⊢ WireLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hlaws : CliProtocolFullLawsFor pops
      (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack))
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ dmp)
    (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ dms)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ amp)
    (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ ams)
    (hotr_p : ∀ n ≤ STDIN_CAP,
      otrEncryptPhysNeed B (spqrSendPhysNeed B dmp amp) n ≤ otrMaxPhys)
    (hotr_s : ∀ n ≤ STDIN_CAP,
      otrEncryptSlotsNeed B (spqrSendSlotsNeed B dms ams) n ≤ otrMaxSlots)
    (hphys_gib2 :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + COMMIT_PHYS +
        Nat.max
          (CLI_RUN_FIXED_PHYS + handshakeInitPhys pops sops)
          (DIR_GET_PHYS + 6 * 1200000 +
            Nat.max (STDIN_CAP + 65537) pops.tryFromPhys +
            Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
              (48000000 + 6 * pops.callPhys +
                Nat.max otrMaxPhys
                  (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
                2 * sops.sessPollPhys + 2 * sops.pollPhys)) ≤ 2 ^ 30)
    (hslots_gib2 :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + COMMIT_SLOTS +
        Nat.max
          (CLI_RUN_FIXED_SLOTS + handshakeInitSlots pops sops)
          (DIR_GET_SLOTS + 6 * 32 + pops.tryFromSlots +
            Nat.max (handshakeDecPrekeySlots pops sops 0)
              (18000 + 6 * pops.callSlots +
                Nat.max otrMaxSlots
                  (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
                2 * sops.sessPollSlots + 2 * sops.pollSlots)) ≤ 130800)
    (hstack_mal :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      76368 + pops.callStack + hrmStackMax pops sops ≤ 5242880)
    (hstack_main :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      143152 + pops.callStack + hrmStackMax pops sops ≤ 6283264)
    (hext_mal : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
        (m : MallocngIface onExit pl),
      (ctx ⊢ LoadedCtx) → (ctx ⊢ m.Ctx) → 64 ≤ m.reallocStackNeed →
      AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
      (∀ sretPtr strPtr dqStr str,
        AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
      ProtocolExtWire onExit pl ctx m ∧
      (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
        AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
          (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
            (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
            (fun kindBs boxPtr =>
              ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
              m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))))
    (hext : ∀ (i : Inputs) (Q : Outcome → Prop) (s0 : State)
        (_hload : elf.loadState (cliProcessInputs i) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) (_hnz : featWord ≠ 0#64),
      let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
      let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl s0.sp i Q phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m
        (LoadedCtx ∗ SampleNttExcuseCtx onExit pl) s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl Q tp tdataBytes
      CliExternalSubsystemDeps onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
        (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack)
        B scp scs kcp kcs callocStack hookStack (CliAbortPre abortTidEnv)) :
    CliExtendedElfCorrect elf := by
  let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
  let hrmStk := hrmStackMax pops sops
  let hops := defaultHrmModelOps pops sops hrmStk
  let rstkMax := 76368 + pops.callStack + hrmStk
  have hmal : CryptoVerification.SignalSession.CliRejectsMalformedCommandLine
      (CryptoVerification.SignalSession.cliRun elf) := by
    refine cli_elf_rejects_malformed_gib2 (rstk := rstkMax) hpl htls hwf hentry hphdr hphent hphnum hbrk
      hstack_mal hcarve hloaded_static hloaded_cli hwritable
      fun args {onExit ctx} _ m argv0Ptr pairs hload_ctx hcli_ctx hrt_ctx hm_ctx h64 => ?_
    obtain ⟨hkem, hsvc, hpw, hdv⟩ := hext_mal m hload_ctx hm_ctx h64
    have hio_ctx : ctx ⊢ IoBase.IoLoadedCtx pl :=
      Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
        (by unfold ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
    have hp_mal : CliParseExtDeps onExit pl ctx m :=
      { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, wire := hpw
        decode_varint_slow_ok := hdv, kem_pub_key_len_ok := hkem, service_id_parse_ok := hsvc
        read_file_missing_ok := fun sr pp df dp ent pb => Io.read_file_missing_sym_ok sr pp df dp ent pb hpl.cliAll.io hio_ctx
        read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
          Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa hpl.cliAll.io hio_ctx hm_ctx }
    have hmain_code : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded LibsignalBinary.Generated.Cli.mainAtom pl :=
      Entails.trans (libsignalCliStaticLoaded_to_core (Entails.trans hload_ctx hloaded_static))
        (by unfold LibsignalCliCoreLoaded LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
    have hdeps_mal : MainCalleeDeps onExit pl ctx m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
        (fun _ => 0) (fun _ => 0) rstkMax emp :=
      { placement := hpl.cliAll, loadedCtx := hcli_ctx, mainCode := hmain_code,
        runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
        address_ok := Stores1.cli_address_ok m hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hp_mal
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp pa sa =>
          vacuous_cliRun_ok m rstkMax sr cp sp ip np di df dt ent c st inp tp pa sa }
    unfold cliMainSym; rw [hpl.cliAll.cli.sym_main]
    exact MainExec.cli_exec_main_malformed_ok hdeps_mal argv0Ptr args pairs (2 ^ 30) 130800
  have hkeygen_equiv := MainBridge.cli_bridge_keygen_for_inputsEquiv_ok
    (fun addr n haddr hn t i heq hvis hload hcommit =>
      MainExecKeygenTop.cli_keygen_exec_adequacy_of_link_gib2_for_inputsEquiv
        hpl htls hrt hwire hsymtab (MainExecKeygenTop.sampleNttStuckAdequacyKeygen_holds elf pl)
        hwf hentry hphdr hphent hphnum hbrk hcarve hloaded_static hwritable
        addr haddr n hn t i heq hvis hload hcommit)
  refine MainBridge.cliExtendedElfCorrect_of_exec_adequacy hlaws
    (handshakeInitPhys pops sops) (handshakeInitSlots pops sops)
    (fun n => Nat.max (handshakeDecPrekeyPhys pops sops n) (ratchetPhys pops sops n))
    (fun n => Nat.max (handshakeDecPrekeySlots pops sops n) (ratchetSlots pops sops n))
    hrmStk hmal hkeygen_equiv MainBridge.dirReadEquiv_cliRun
    fun i _peer _bundleDir cmd coins Q hargv hcmd hascii hfit hdirs hfiles _hstdin_le hcoins_ent hpre hQ => ?_
  have hnot_kg : ∀ me n, cmd ≠ .keygen me n := by
    intro me n hEq; rcases hcmd with h | h | h <;> rw [h] at hEq <;> cases hEq
  let fs0 := initFsState (cliProcessInputs i)
  let t := cliExecTarget (cliRunEval hops) cmd fs0.tree coins i.stdin
  let Q0 : Outcome → Prop := (· = cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin)
  have hQ0 : Q0 (cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin) := rfl
  suffices hres : CryptoVerification.SignalSession.OutcomeOrExcusedAbort
      (CryptoVerification.SignalSession.CliReachesSampleNttStuck elf)
      (CryptoVerification.SignalSession.cliRun elf) i Q0 by
    exact hres.imp (fun ⟨o, hrun, ho⟩ => ⟨o, hrun, ho ▸ hQ⟩) id
  refine cli_elf_run_plain_adequacy_of_main_gib2 (P := Q0) (finalOut := t.1) (finalTree := t.2.1)
    hpl htls hsymtab hadeq (fun _ _ h1 h2 => h1.trans h2.symm)
    hwf hentry hphdr hphent hphnum hbrk hascii hfit hdirs hfiles
    (fun _ hl => hcarve hl) hloaded_static hloaded_cli hwritable
    fun s0 hload γ lseFlag featWord hnz => ?_
  let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 hpl s0.sp i Q0 phdrAddr phnum γ
  let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl) s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
  let abortEnv := CliAbortEnv pl tp tdataBytes
  let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
  let ext := hext i Q0 s0 hload γ lseFlag featWord hnz
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := Entails.trans hload_proj hloaded_cli
  have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hpExt := mkCliParseExtDeps hpl.cliAll hcli_ctx hm_ctx ext
  have hsExt := mkCliStoresExtDeps hpl.cliAll hcli_ctx hm_ctx ext
  have hdirPut_ctx : mainCtx ⊢ StoresSpecs.CliStoresDirPutCtx pl :=
    libsignalCliStaticLoaded_to_cliStoresDirPut (Entails.trans hload_proj hloaded_static)
  have hs := mkCliExtStoresSpqr hpl.cliAll hsyms hcli_ctx hdirPut_ctx hm_ctx hlog_al hdec_p hdec_s hadd_p hadd_s ext
  have hleaf := Stores1.cliMainRunLeafDeps_mk hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hpl.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt fun s dP nP dqD dqN d n pa sa =>
      Parse.path_stores_ok m s dP nP dqD dqN d n pa sa hpl.cliAll.stores
        (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
  obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m pops sops
  have hhrm_ctx : mainCtx ⊢ ExtDepsPlacement.CliHrmLoadedCtx pl :=
    libsignalCliStaticLoaded_to_hrm (Entails.trans hload_proj hloaded_static)
  have hhinit_ctx : mainCtx ⊢ ExtDepsPlacement.CliHandshakeInitCodeCtx pl :=
    libsignalCliStaticLoaded_to_handshakeInit (Entails.trans hload_proj hloaded_static)
  have htry_ctx : mainCtx ⊢ ExtDepsPlacement.CliTryDecryptCodeCtx pl :=
    libsignalCliStaticLoaded_to_tryDecrypt (Entails.trans hload_proj hloaded_static)
  have hpool_hs : HandshakeDecryptPrekey2a.HandshakeSmallPool onExit pl mainCtx m :=
    HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
      (HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface hpl.full.mallocng _ _ _ _ _ 0#8 γ
        hpl.cliAll.hrm hwire hhrm_ctx (Entails.trans hload_proj hloaded_wire)
        ext.runtimeCtx hm_ctx)
      (cliShaHwStorageInv pl) hpl.cliAll.hrm hwire
      (Entails.trans hload_proj hloaded_wire) ext.runtimeCtx
  have hpool_rt : Ratchet.RatchetSmallPool onExit pl mainCtx m :=
    Ratchet.ratchetSmallPool_withFrame
      (Ratchet.ratchetSmallPool_of_mkMallocngIface hpl.full.mallocng _ _ _ _ _ 0#8 γ
        hpl.cliAll.hrm hhrm_ctx ext.runtimeCtx hm_ctx)
      (cliShaHwStorageInv pl)
  have hhs_c := Handshake.cliHandshakeContracts_ok m hpool_hs realCrypto.F realPqxdhPrims.K pops sops hops
    (CliAbortRunEnv abortTidEnv) hpl.cliAll.hrm hndef_mc hhrm_ctx hhinit_ctx htry_ctx hm_ctx
    ext.protocol hs (cliAbortRunEnv_with_fsTree abortTidEnv) rfl rfl rfl rfl
    (Nat.le_refl _) (Nat.le_refl _) hstk_init (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
    (hevict := hlaws.dhRatchetEvict_eq) (hcommit := hlaws.commitSpqrState_eq) (hmlkem := hlaws.allow_ml_kem)
  have hrt_c := Ratchet.cliRatchetContracts_ok m hpool_rt realCrypto.F realPqxdhPrims.K pops sops hops
    (CliAbortRunEnv abortTidEnv) hpl.cliAll.hrm hndef_mc hhrm_ctx htry_ctx hm_ctx
    ext.protocol hs (cliAbortRunEnv_with_fsTree abortTidEnv) rfl rfl rfl rfl
    (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
    (hevict := hlaws.dhRatchetEvict_eq) (hcommit := hlaws.commitSpqrState_eq) (hmlkem := hlaws.allow_ml_kem)
  have hrm : CliHrmContracts onExit pl mainCtx m hops (CliAbortRunEnv abortTidEnv) :=
    ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
  have hmain_code : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded LibsignalBinary.Generated.Cli.mainAtom pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core (Entails.trans hload_proj hloaded_static))
      (by unfold LibsignalCliCoreLoaded LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
  have hmain_deps : MainCalleeDeps onExit pl mainCtx m (MainExec.BoundedRunDom (cliRunDom hops))
      (cliRunEval hops) (cliRunPhys pops hops) (cliRunSlots pops hops) (cliRunStack m pops hops)
      (CliAbortRunEnv abortTidEnv) :=
    { placement := hpl.cliAll, loadedCtx := hcli_ctx, mainCode := hmain_code, runtime := hrt
      runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
      run_ok := fun sr cp sp ip np di df dt ent c st inp tp pa sa =>
        MainRun.cli_run_ok m pops hops ext.protocol hleaf hrm hpl.cliAll hcli_ctx
          ext.runtimeCtx hm_ctx sr cp sp ip np di df dt ent c st inp tp pa sa
          hlaws.signalMsgTryFromDom_true hlaws.signalMsgTryFromEval_eq hlaws.allow_pksm_try_from }
  let v := validArgvOfCmd cmd
  let pairs := transparentArgvPairs (cliInputs0 i)
  refine ⟨MainExec.cliMainSpec m (MainExec.BoundedRunDom (cliRunDom hops)) (cliRunEval hops) (cliRunPhys pops hops)
      (cliRunSlots pops hops) (cliRunStack m pops hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
      fs0.tree (some coins) i.stdin [] [] (2 ^ 30) 130800,
    true, emp, MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, ?_,
    MainExec.cli_exec_main_ok hmain_deps
      (execveArgvPtr s0.sp) v pairs fs0.tree (some coins) i.stdin [] [] (2 ^ 30) 130800
      (cliAbortTidEnv_to_runEnv abortTidEnv),
    ?_, ?_⟩
  · dsimp only [MainExec.cliMainSpec]; unfold mainStackNeed cliRunStack
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    change _ ≤ 6283264; have hsm : 143152 + pops.callStack + hrmStk ≤ 6283264 := hstack_main
    have hhs : hops.hrmStack = hrmStk := rfl; rw [hhs]; omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    obtain ⟨hv_raw, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := validArgvOfCmd_props cmd i.stdin hnot_kg
    have hplen : pairs.length = v.rawArgs.length := by
      rw [hv_raw, ← hargv]; exact transparentArgvPairs_cliInputs0_length i
    have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length), pairs[k].2 = bytesOfString v.rawArgs[k] :=
      fun k hk hk' => by
        rw [transparentArgvPairs_cliInputs0_snd i k hk]
        exact congrArg bytesOfString (list_getElem_congr (hargv.trans hv_raw.symm) k
          (transparentArgvPairs_cliInputs0_length i ▸ hk) hk')
    have hpa_ok := mainValidPhys_default_le pops sops hrmStk otrMaxPhys hotr_p hphys_gib2 i.stdin.length
    have hsa_ok := mainValidSlots_default_le pops sops hrmStk otrMaxSlots hotr_s hslots_gib2 i.stdin.length
    have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
        coins.length ≤ FILE_CAP → MainExec.validWithinStdinCap v i.stdin = true →
        ¬ (MainExec.validIsSend v = true ∧ MainExec.MAX_SEND_PLAINTEXT < i.stdin.length) →
        MainExec.BoundedRunDom (cliRunDom hops) fs0.tree (v.toCallVal pn pd) {} (MainExec.validEffInput v i.stdin) coins ∧
        (∀ st' out, cliRunEval hops fs0.entries (v.toCallVal pn pd) {} (MainExec.validEffInput v i.stdin) coins =
          .ok (st', out) → MainExec.CommitStoresValid fs0.tree st') := by
      intro pn pd had hcf hwin hnover
      rw [hv_addr] at had; rw [hv_win] at hwin; rw [hv_send] at hnover; rw [hv_call, hv_eff]
      have hEffCap : (cmdEffInput cmd i.stdin).length ≤ 2097152 := by
        cases cmd with
        | init _ _ => simp [cmdEffInput]
        | send _ | recv _ =>
          have hle : i.stdin.length ≤ STDIN_CAP := of_decide_eq_true hwin
          dsimp only [STDIN_CAP] at hle
          simp only [cmdEffInput]; exact Nat.le_trans hle (by decide)
        | keygen me n => exact absurd rfl (hnot_kg me n)
      obtain ⟨hdom, hcom⟩ := hpre pn pd had hcf hwin hnover
      exact ⟨⟨hEffCap, hdom⟩, hcom⟩
    have hCoinsTree : CoinsTreeValid fs0.tree (some coins) :=
      coinsTreeValid_of_initFsState i coins hcoins_ent
    rw [sepConj_emp]; dsimp only [MainExec.cliMainSpec, Option.getD, CliMainSpatialPre, VaGranularity.initSupply]
    simp only [↓reduceIte]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hplen, hpbs, by rwa [hv_raw, ← hargv], by rwa [hv_raw, ← hargv], htail_bnd,
        hCoinsTree, hpa_ok, hsa_ok, hpre_v⟩ ?_
    have hab_al := cliAbort_pre_align (cliRunEval hops) cmd hnot_kg fs0 coins i.stdin hQ0
      (abortEnv := abortEnv) (by dsimp only [abortEnv, CliAbortEnv]; sep_cancel)
    have hFdJoin : fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4) = fdCredit (FsState.maxOpenFds - 3) := by
      rw [← fdCredit_add]; rfl
    refine Entails.trans (sepConj_mono (Entails.trans (by sep_perm : _ ⊢
      (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗
      MainExec.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗ Coins.CoinsGlobalsOwn pl 1#64 0 ∗
        AtomSep.stdinStream i.stdin ∗ Crypto.Aes.CpuFeatures.AesHwStorageInv pl ∗ Spqr.Spec.SpqrWritableInit pl ∗
        fsTreeOwn .full fs0.tree ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
      (by rw [hFdJoin]; sep_rw [Spqr.Gf16Accel.spqrOnceStorageInv_of_init pl]; dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
        MainExec.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗ Coins.CoinsGlobalsOwn pl 1#64 0 ∗
          AtomSep.stdinStream i.stdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
          fsTreeOwn .full fs0.tree ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
    dsimp only [v, abortEnv, abortTidEnv, CliAbortTidEnv]
    repeat rw [AtomSep.sepConj_assoc]
    exact Entails.rfl
  · intro _ rb_out _ _ _
    simp only [↓reduceIte]
    exact cliMainPost_align m (cliRunEval hops) (cliRunPhys pops hops) (cliRunSlots pops hops)
      cmd hnot_kg fs0 coins i.stdin (2 ^ 30) 130800 rb_out hQ0

/-- Turnkey `.gib2` link-level specialization of `cli_extended_elf_correct_of_deps` discharging
`SampleNttStuckAdequacy`, `CliAllLoadedCtx`, `WireLoadedCtx`, `CliStoresTraitSymPlacement`, and
`undefWeak "memcpy" = false` directly from `hpl.full` and `hloaded_static`. -/
theorem cli_extended_elf_correct_of_link_gib2 {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    {pops : CliProtocolModelOps} {B : CliSpqrSendBudgets}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    (scp scs kcp kcs dmp dms amp ams callocStack hookStack otrMaxPhys otrMaxSlots : Nat)
    (hpl : CliStartupPlacement pl entryAddr)
    (hlog_al : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hlaws : CliProtocolFullLawsFor pops
      (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack))
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ dmp)
    (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ dms)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ amp)
    (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ ams)
    (hotr_p : ∀ n ≤ STDIN_CAP,
      otrEncryptPhysNeed B (spqrSendPhysNeed B dmp amp) n ≤ otrMaxPhys)
    (hotr_s : ∀ n ≤ STDIN_CAP,
      otrEncryptSlotsNeed B (spqrSendSlotsNeed B dms ams) n ≤ otrMaxSlots)
    (hphys_gib2 :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + COMMIT_PHYS +
        Nat.max
          (CLI_RUN_FIXED_PHYS + handshakeInitPhys pops sops)
          (DIR_GET_PHYS + 6 * 1200000 +
            Nat.max (STDIN_CAP + 65537) pops.tryFromPhys +
            Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
              (48000000 + 6 * pops.callPhys +
                Nat.max otrMaxPhys
                  (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
                2 * sops.sessPollPhys + 2 * sops.pollPhys)) ≤ 2 ^ 30)
    (hslots_gib2 :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + COMMIT_SLOTS +
        Nat.max
          (CLI_RUN_FIXED_SLOTS + handshakeInitSlots pops sops)
          (DIR_GET_SLOTS + 6 * 32 + pops.tryFromSlots +
            Nat.max (handshakeDecPrekeySlots pops sops 0)
              (18000 + 6 * pops.callSlots +
                Nat.max otrMaxSlots
                  (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
                2 * sops.sessPollSlots + 2 * sops.pollSlots)) ≤ 130800)
    (hstack_mal :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      76368 + pops.callStack + hrmStackMax pops sops ≤ 5242880)
    (hstack_main :
      let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack
      143152 + pops.callStack + hrmStackMax pops sops ≤ 6283264)
    (hext_mal : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
        (m : MallocngIface onExit pl),
      (ctx ⊢ LoadedCtx) → (ctx ⊢ m.Ctx) → 64 ≤ m.reallocStackNeed →
      AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
      (∀ sretPtr strPtr dqStr str,
        AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
      ProtocolExtWire onExit pl ctx m ∧
      (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
        AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
          (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
            (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
            (fun kindBs boxPtr =>
              ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
              m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))))
    (hext : ∀ (i : Inputs) (Q : Outcome → Prop) (s0 : State)
        (_hload : elf.loadState (cliProcessInputs i) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) (_hnz : featWord ≠ 0#64),
      let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
      let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl s0.sp i Q phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m
        (LoadedCtx ∗ SampleNttExcuseCtx onExit pl) s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl Q tp tdataBytes
      CliExternalSubsystemDeps onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
        (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams callocStack hookStack)
        B scp scs kcp kcs callocStack hookStack (CliAbortPre abortTidEnv)) :
    CliExtendedElfCorrect elf :=
  cli_extended_elf_correct_of_deps scp scs kcp kcs dmp dms amp ams callocStack hookStack otrMaxPhys otrMaxSlots
    hpl hpl.full.cliStoresSyms hpl.full.ndef_memcpy hlog_al htls hrt hwire hsymtab
    (sampleNttStuckAdequacyDet_holds elf pl) hwf hentry hphdr hphent hphnum hbrk hcarve
    hloaded_static (libsignalCliStaticLoaded_to_cliAll hloaded_static)
    (libsignalCliStaticLoaded_to_wire hloaded_static) hwritable hlaws
    hdec_p hdec_s hadd_p hadd_s hotr_p hotr_s hphys_gib2 hslots_gib2 hstack_mal hstack_main hext_mal hext

end LibsignalBinary.Proofs.Cli.Main
