/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2 -- proof-setup: allow-public-import

/-!
# `libsignal-cli` `main` Valid-Command Specifications & `BoundedRunDom` (`Cli.MainExecMain3`)

Defines the `v0.92.0` `FsTree`-aligned top-level `main` specification (`cliMainSym`,
`BoundedRunDom`, `mainCalleeDeps_mono_ctx`, `validEffInput`, `validWithinStdinCap`, `validIsSend`,
`effInput_cost_le`, `cliMainPost`, `cliMainSpec`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain3

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (
  SepProp SepPersistent Entails AbiSpec AbiCallOk MachineRegs
  emp fdCredit fsTreeOwn stdinStream stdoutStream stderrStream
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliCallVal StoresState CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid commitStoresTree mainValidPhys mainValidSlots mainStackNeed MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (MAX_SEND_PLAINTEXT)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (CoinsTreeValid)

/-! ## 1. Pure `ValidCliArgv` Helpers, `BoundedRunDom`, & Context Lifting -/

@[expose] def cliMainSym : String := "main"

@[expose] def validEffInput (v : ValidCliArgv) (origStdin : List (BitVec 8)) : List (BitVec 8) :=
  match v with | .init _ _ => [] | .send _ | .recv _ => origStdin

@[expose] def validWithinStdinCap (v : ValidCliArgv) (origStdin : List (BitVec 8)) : Bool :=
  match v with | .init _ _ => true | .send _ | .recv _ => decide (origStdin.length ≤ STDIN_CAP)

@[expose] def validIsSend : ValidCliArgv → Bool | .send _ => true | _ => false

theorem effInput_cost_le (f : Nat → Nat) (v : ValidCliArgv) (origStdin : List (BitVec 8))
    (hwin : validWithinStdinCap v origStdin = true) :
    f (validEffInput v origStdin).length ≤ Nat.max (f 0) (f (Nat.min STDIN_CAP origStdin.length)) := by
  cases v with
  | init _ _ => simp [validEffInput]
  | send _ | recv _ =>
    simp only [validWithinStdinCap, decide_eq_true_eq] at hwin
    simp [validEffInput, Nat.min_eq_right hwin]

@[expose] def BoundedRunDom
    (rd : FsTree → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (tree : FsTree) (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧ rd tree call st input tape

theorem mainCalleeDeps_mono_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx ctx' : SepProp} [SepPersistent ctx] [SepPersistent ctx'] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (h : ctx' ⊢ ctx)
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    MainCalleeDeps onExit pl ctx' m rd re rp rs rstk abortEnv :=
  { placement := deps.placement, loadedCtx := Entails.trans h deps.loadedCtx,
    mainCode := Entails.trans h deps.mainCode, runtime := deps.runtime,
    runtimeCtx := Entails.trans h deps.runtimeCtx, mallocCtx := Entails.trans h deps.mallocCtx,
    address_ok := fun sr sp dq bs pa sa => AbiCallOk.mono_ctx h (deps.address_ok sr sp dq bs pa sa),
    run_ok := fun sr cp sp ip np di df dt ent c st inp tp pa sa =>
      AbiCallOk.mono_ctx h (deps.run_ok sr cp sp ip np di df dt ent c st inp tp pa sa) }

/-! ## 2. Top-Level `v0.92.0` `FsTree` Valid-Command `AbiSpec` (`cliMainPost`, `cliMainSpec`) -/

/-- Whether a valid-command `main` execution reaches the panic branch of `re`. -/
@[expose] def cliMainWillPanic
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (v : ValidCliArgv) (tree : FsTree) (rawCoins? : Option (List (BitVec 8)))
    (origStdin : List (BitVec 8)) : Bool :=
  let coinsBs := rawCoins?.getD []
  let effIn := validEffInput v origStdin
  match parseCliAddress uuidTryParse v.addrBytes with
  | some (peerName, peerDev) =>
    decide (coinsBs.length ≤ FILE_CAP) && validWithinStdinCap v origStdin &&
      !(validIsSend v && decide (MAX_SEND_PLAINTEXT < origStdin.length)) &&
      (re tree.entries (v.toCallVal peerName peerDev) {} effIn coinsBs).isPanic
  | none => false

/-- Postcondition of `main` on well-shaped `init`/`send`/`recv` command lines (`v : ValidCliArgv`)
aligned to `v0.92.0` `FsTree`. -/
@[expose] def cliMainPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (v : ValidCliArgv) (tree : FsTree)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut prevErr : List (BitVec 8))
    (physAvail slotsAvail : Nat) (rbOut : MachineRegs) : SepProp :=
  let coinsBs := rawCoins?.getD []
  let effIn := validEffInput v origStdin
  let bud (code : BitVec 64) (pa' sa' : Nat) : Prop :=
    physAvail - mainValidPhys rp origStdin.length ≤ pa' ∧
    slotsAvail - mainValidSlots rs origStdin.length ≤ sa' ∧
    rbOut.x0 = code
  match parseCliAddress uuidTryParse v.addrBytes with
  | none =>
    ∃ₛ (pa' sa' : Nat), ⌜bud 2#64 pa' sa'⌝ ∗
      m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗
      CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
      stdoutStream prevOut ∗ stderrStream prevErr
  | some (peerName, peerDev) =>
    if _hcap : coinsBs.length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true then
      if validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length then
        ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp), ⌜bud 1#64 pa' sa'⌝ ∗
          m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
          CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
          stdoutStream prevOut ∗ stderrStream prevErr
      else match re tree.entries (v.toCallVal peerName peerDev) {} effIn coinsBs with
        | .panic => ⌜False⌝
        | .err =>
          ∃ₛ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) (stdinRem : SepProp),
            ⌜bud 1#64 pa' sa'⌝ ∗
            m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ stdinRem ∗
            CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
            stdoutStream prevOut ∗ stderrStream prevErr
        | .ok (st', out) =>
          ∃ₛ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) (stdinRem : SepProp),
            ⌜bud 0#64 pa' sa'⌝ ∗
            m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ stdinRem ∗
            CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
            fsTreeOwn .full (commitStoresTree tree st') ∗
            stdoutStream (prevOut ++ out) ∗ stderrStream prevErr
    else
      ∃ₛ (pa' sa' : Nat) (stdinRem : SepProp), ⌜bud 2#64 pa' sa'⌝ ∗
        m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ stdinRem ∗
        CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
        stdoutStream prevOut ∗ stderrStream prevErr

/-- `AbiSpec` for `main` (`mainAtom` / `pl.symAddr cliMainSym`) on well-shaped `init`/`send`/`recv`
command lines (`v : ValidCliArgv`), aligned to `v0.92.0` `FsTree`. -/
@[expose] def cliMainSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (rd : FsTree → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (rstk : Nat) (abortEnv : SepProp) (argv0Ptr : BitVec 64)
    (v : ValidCliArgv) (pairs : List (BitVec 64 × List (BitVec 8))) (tree : FsTree)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut prevErr : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m rstk
  pre := fun rb =>
    let coinsBs := rawCoins?.getD []
    let effIn := validEffInput v origStdin
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
      pairs.length = v.rawArgs.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length), pairs[k].2 = bytesOfString v.rawArgs[k]) ∧
      (∀ a ∈ v.rawArgs, PrintableAsciiArg a) ∧ ArgvFitsInitialStack v.rawArgs ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      CoinsTreeValid tree rawCoins? ∧
      mainValidPhys rp origStdin.length ≤ physAvail ∧
      mainValidSlots rs origStdin.length ≤ slotsAvail ∧
      (∀ peerName peerDev, parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev) →
        coinsBs.length ≤ FILE_CAP → validWithinStdinCap v origStdin = true →
        ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) →
        rd tree (v.toCallVal peerName peerDev) {} effIn coinsBs ∧
        (∀ st' out, re tree.entries (v.toCallVal peerName peerDev) {} effIn coinsBs = .ok (st', out) →
          CommitStoresValid tree st'))⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗
    CoinsGlobalsOwn pl 1#64 0 ∗
    stdinStream origStdin ∗
    CliHwStorageInv pl ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    fsTreeOwn .full tree ∗
    stdoutStream prevOut ∗
    m.Heap physAvail slotsAvail ∗
    (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr)
  post := fun _ rbOut =>
    cliMainPost m re rp rs v tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail rbOut

#derive_abi_frames cliMainSpec

end LibsignalBinary.Proofs.Cli.MainExecMain3
