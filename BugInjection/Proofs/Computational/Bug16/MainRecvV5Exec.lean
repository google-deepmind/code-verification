/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1
public import LibsignalBinary.Proofs.Cli.MainExecParse7
public import LibsignalBinary.Proofs.Cli.MainExecMain2
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V5.MidProg.Tactics
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.Runtime.Utf8Time
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import VerifiedLibraries.MuslRust
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5MainDecomp

/-!
# Mutant-Free ProofLib V5 `main` `Call::Recv` Dirty-Session Error Path (`Bug16.MainRecvV5Exec`)

Proves `cli_exec_main_recv_dirty_err_ok` on clean `mainAtom` (`GeneratedLean.VDec.CliV5MainDecomp`)
along the single concrete path `argv = [prog, "recv", peerAddrText]`, `stdin = 3#8 :: body`,
`coins = some coinsBs`, where `libsignal_cli::run` (`sym 28`) satisfies `dirtyRunRecvSpec`
(returns `Err` with mutated `fsTreeOwn .full dirtyTree`), so `main` frees its buffers and returns
exit code `1#64` with empty `stdout`/`stderr` and `fsTreeOwn .full dirtyTree` still on disk.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug16.MainRecvV5Exec

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  fdCredit fsTreeOwn stdinStream stdoutStream stderrStream cStringOfBytes
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (FnSpecAt CallSig AtomVeneersLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (strlenPaddedSpec strlen_sym_ok)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open ProofLib.V4 (Val AllocaId BlockId SymId CallConvId V4CallSpec wpOps wpTerm wpBlockTerm
  evalCorePureOp envGetList)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomCalleeDesc Arm64AtomSymDesc
  Arm64DataRefDesc FrameChunksAbLayout arm64V4Arch callConvToCallSig? aapcs64CallConv aapcs64Sret)
open ProofLib.Core.V5 (MidProg MidFn progArch wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty
  Arm64ProgLinked.add abiCallOk_of_wpProgCall_ctx)
open LibsignalBinary.Proofs.Common.V5Kit (
  symAddrOfHints symAddrOfHints_callee symAddrOfHints_sym symAddrOfHints_dataRef
  resolveTarget_sym_zero resolveTarget_atom_zero
  gprPre gprPost0 gprPost1 sretPre sretPost regsOfGpr
  noAllocShimV4Spec fnSpecAt_noAllocShimV4 allocV4Spec fnSpecAt_allocV4
  deallocV4Spec fnSpecAt_deallocV4 freeBlockNoRefundSpec dealloc_no_refund_ok
  elimBupd_wpBlockTerm_prog_of_blk bupd_elim_l bupd_elim_mid)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap stdioOpenTok utf8Validate fromUtf8Spec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.Utf8Time (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf
  readStdinSpec)
open LibsignalBinary.Proofs.Cli.Io (read_stdin_sym_ok)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn StoresOwn CliCallOwn CliRunResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  addressAtom cliAddressSpec coinsPathBytes cmdRecvBytes mainStackNeed)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  CliArgvCstrsOwn cliArgvCstrsOwn_getElem cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes sliceDescsBytes_cons sliceDescsBytes_nil
  MainCstrBufOwn MainStrVecOwn mainCstrBufOwn_dealloc mainStrVecOwn_dealloc
  utf8Validate_eq_none_of_ascii printableAsciiArg_bytesOfString)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv pairs_eq_of_len2)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (
  Cst16Pure Cst16Ro rodata_cst16_all pack_empty_stores_at_310)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (
  CoinsTreeValid readFileCoinsSpec read_file_coins_sym_ok)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (
  rustVecU8Buf_leak_persist rustVecU8Buf_open_ptsTo rustVecU8Buf_close_ptsTo
  CallHeapAt678 pack_callOwn_at_78)
open LibsignalBinary.Generated.Cli (
  mainAtom cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_97Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom)
open GeneratedLean.VDec.CliV5MainDecomp (
  cliMain_cc cliMain_ccTable cliMain_hints cliMain_l2 cliMain_lowerSoundWith)

/-! ## 1. Public Specifications & Budgets -/

/-- Abstract `libsignal_cli::run` `Call::Recv` dirty-error contract expected at `sym 28`
(definitionally identical to `MainRecvV5Run.dirtyCliRunRecvSpec`). -/
@[expose] def dirtyRunRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64) (dqIn dqTape : Dfrac)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (tree dirtyTree : FsTree) (body tape outBs errBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := runStack
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = callPtr ∧ rb.x2 = storesPtr ∧
      rb.x3 = inputPtr ∧ rb.x4 = BitVec.ofNat 64 (3#8 :: body).length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
      storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
      inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
      (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
      runPhys ≤ physAvail ∧ runSlots ≤ slotsAvail⌝ ∗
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
      ⌜physAvail - runPhys ≤ pa ∧ slotsAvail - runSlots ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr none ∗
      ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inputPtr dqIn (3#8 :: body) ∗
      CoinsState pl dqTape nextPtr tape ∗
      CliHwStorageInv pl ∗
      openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
      fsTreeOwn .full dirtyTree ∗ m.Heap pa sa

/-- Physical heap budget for `dirtyCliMainRecvSpec`. -/
@[expose] def dirtyCliMainPhys (runPhys : Nat) : Nat :=
  4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + runPhys

/-- VA-slot budget for `dirtyCliMainRecvSpec`. -/
@[expose] def dirtyCliMainSlots (runSlots : Nat) : Nat :=
  4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + runSlots

/-- Top-level `AbiSpec` for `main` (`pl.atomAddr mainAtom.id`) on `argv = [prog, "recv", peer]`,
`stdin = 3#8 :: body`, `coins = some coinsBs`: returns exit code `1#64`, unchanged `stdout`/`stderr`,
and `fsTreeOwn .full dirtyTree` still committed on disk. -/
@[expose] def dirtyCliMainRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m runStack
  pre := fun rb =>
    let v : ValidCliArgv := .recv peerAddrText
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
      pairs.length = v.rawArgs.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k]) ∧
      (∀ a ∈ v.rawArgs, PrintableAsciiArg a) ∧ ArgvFitsInitialStack v.rawArgs ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      CoinsTreeValid tree (some coinsBs) ∧
      parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) ∧
      coinsBs.length ≤ FILE_CAP ∧ (3#8 :: body).length ≤ STDIN_CAP ∧
      dirtyCliMainPhys runPhys ≤ physAvail ∧
      dirtyCliMainSlots runSlots ≤ slotsAvail⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
    stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
    fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
    stdoutStream prevOut ∗ stderrStream prevErr ∗ m.Heap physAvail slotsAvail
  post := fun _ rbOut =>
    ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
      ⌜physAvail - dirtyCliMainPhys runPhys ≤ pa' ∧
        slotsAvail - dirtyCliMainSlots runSlots ≤ sa' ∧
        rbOut.x0 = 1#64⌝ ∗
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
      CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
      fsTreeOwn .full dirtyTree ∗ stdoutStream prevOut ∗ stderrStream prevErr

#derive_abi_frames dirtyCliMainRecvSpec

/-! ## 2. `CliV5MainDecomp` Environment, 9-Callee Soundness, & Linking -/

private def MAIN_ENTRY_SYM : SymId := 100

private def mainSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == MAIN_ENTRY_SYM then pl.atomAddr mainAtom.id
  else symAddrOfHints cliMain_hints pl s

private theorem main_hints_check :
    ((cliMain_hints.callees.map Arm64AtomCalleeDesc.sym).Nodup ∧
     (cliMain_hints.syms.map Arm64AtomSymDesc.sym).Nodup ∧
     (cliMain_hints.dataRefs.map Arm64DataRefDesc.sym).Nodup) ∧
    (cliMain_hints.syms.all (fun s => (cliMain_hints.callees.find? (fun c => c.sym == s.sym)).isNone) = true) ∧
    (cliMain_hints.dataRefs.all (fun r => (cliMain_hints.callees.find? (fun c => c.sym == r.sym)).isNone) = true) ∧
    (cliMain_hints.dataRefs.all (fun r => (cliMain_hints.syms.find? (fun s => s.sym == r.sym)).isNone) = true) ∧
    (cliMain_hints.callees.all (fun d =>
      decide (d.sym ≠ MAIN_ENTRY_SYM) && decide (d.flavor = .sysv) &&
      match d.target with | .sym _ true => false | _ => true) = true) ∧
    (cliMain_hints.syms.all (fun d => decide (d.sym ≠ MAIN_ENTRY_SYM)) = true) ∧
    (cliMain_hints.dataRefs.all (fun d => decide (d.sym ≠ MAIN_ENTRY_SYM)) = true) := by
  decide

private def mainStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runStk : Nat) (s : SymId) : Nat :=
  if s == MAIN_ENTRY_SYM then cliMain_hints.frameSize + (mainStackNeed m runStk - 1248)
  else mainStackNeed m runStk - 1248

private abbrev gpr0Spec (cc nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec cc nArgs 0 (gprPre abi) (gprPost0 abi)

private abbrev gpr1Spec (cc nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec cc nArgs 1 (gprPre abi) (gprPost1 abi)

private abbrev sretSpec (cc nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  ProofLib.Arm64.V5.mkV4SretSpec cc nArgs (sretPre abi) (sretPost abi)

private def bug16MainCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8)) :
    SymId → CallConvId → V4CallSpec SepProp → Prop
  | 1, 2, sp => sp = noAllocShimV4Spec 2
  | 2, 3, sp => ∃ pa sa, sp = allocV4Spec 3 m.Heap m.Block pa sa
  | 3, 4, sp => ∃ ptr dq s pad, sp = gpr1Spec 4 1 (strlenPaddedSpec ptr dq s pad)
  | 4, 5, sp => ∃ slicePtr sretPtr dq bs, sp = sretSpec 5 2 (fromUtf8Spec slicePtr sretPtr dq bs)
  | 6, 7, sp => ∃ sretPtr strPtr dq bs pa sa,
      sp = gpr0Spec 7 3 (cliAddressSpec m sretPtr strPtr dq bs pa sa)
  | 9, 7, sp => ∃ ptr req pa sa, sp = deallocV4Spec 7 m.Heap m.Block ptr req pa sa
  | 10, 10, sp => ∃ sretPtr origStdin pa sa,
      sp = sretSpec 10 0 (readStdinSpec m sretPtr origStdin pa sa)
  | 12, 5, sp => ∃ sretPtr pathPtr dqFs tr rawC pa sa,
      sp = sretSpec 5 2 (readFileCoinsSpec m sretPtr pathPtr dqFs tr rawC pa sa)
  | 28, 6, sp => ∃ sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape pa sa,
      sp = gpr0Spec 6 5
        (dirtyRunRecvSpec m runPhys runSlots runStack
          sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape rName rDev
          tree dirtyTree body coinsBs prevOut prevErr pa sa)
  | _, _, _ => False

private def bug16MainExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8)) : Arm64EnvCtx where
  symAddr := mainSymAddr pl
  calls := bug16MainCalls m runPhys runSlots runStack
    rName rDev tree dirtyTree coinsBs body prevOut prevErr
  callsInd := fun _ _ _ => False
  callConvs := cliMain_ccTable

private def bug16MainProg : MidProg :=
  MidProg.add MidProg.empty MAIN_ENTRY_SYM
    { cc := 0
      fn := cliMain_l2
      abPred := FrameChunksAbLayout cliMain_hints.frameSize cliMain_hints.chunks }

private theorem mainSymAddr_eq_callee (pl : LinkPlacement) {d : Arm64AtomCalleeDesc}
    (hd : d ∈ cliMain_hints.callees) :
    mainSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  have h1 := List.all_eq_true.mp main_hints_check.2.2.2.2.1 d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hne : (d.sym == MAIN_ENTRY_SYM) = false := beq_false_of_ne h1.1.1
  simp only [mainSymAddr, hne, Bool.false_eq_true, ↓reduceIte]
  exact symAddrOfHints_callee cliMain_hints pl main_hints_check.1.1 hd

private theorem mainSymAddr_eq_sym (pl : LinkPlacement) {d : Arm64AtomSymDesc}
    (hd : d ∈ cliMain_hints.syms) :
    mainSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  have h1 := List.all_eq_true.mp main_hints_check.2.2.2.2.2.1 d hd
  simp only [decide_eq_true_eq] at h1
  have hne : (d.sym == MAIN_ENTRY_SYM) = false := beq_false_of_ne h1
  simp only [mainSymAddr, hne, Bool.false_eq_true, ↓reduceIte]
  exact symAddrOfHints_sym cliMain_hints pl main_hints_check.2.1 main_hints_check.1.2.1 hd

private theorem mainSymAddr_eq_dataRef (pl : LinkPlacement) {d : Arm64DataRefDesc}
    (hd : d ∈ cliMain_hints.dataRefs) :
    mainSymAddr pl d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
  have h1 := List.all_eq_true.mp main_hints_check.2.2.2.2.2.2 d hd
  simp only [decide_eq_true_eq] at h1
  have hne : (d.sym == MAIN_ENTRY_SYM) = false := beq_false_of_ne h1
  simp only [mainSymAddr, hne, Bool.false_eq_true, ↓reduceIte]
  exact symAddrOfHints_dataRef cliMain_hints pl
    main_hints_check.2.2.1 main_hints_check.2.2.2.1 main_hints_check.1.2.2 hd

private theorem fnSpecAt_of_gpr0 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc nArgs stackNeed : Nat} {abi : AbiSpec}
    (hStk : abi.stackNeed ≤ stackNeed)
    (hOk : AbiCallOk onExit entry ctx abi .sysv)
    (hA : nArgs ≤ 8 := by omega)
    (hPre : ∀ rb, gprPre abi (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb) ⊢ abi.pre rb := by intro _; exact Entails.rfl)
    (hPost : ∀ rb rb', abi.post rb rb' ⊢ gprPost0 abi (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb) [] := by intro _ _; exact Entails.rfl) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c nArgs 0 stackNeed .sysv) (gpr0Spec cc nArgs abi)) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (nArgs := nArgs) (nRets := 0) (ccId := cc)
    (stackNeed := stackNeed) hStk hPre hPost hOk hA (by omega)

private theorem fnSpecAt_of_gpr1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc nArgs stackNeed : Nat} {abi : AbiSpec}
    (hStk : abi.stackNeed ≤ stackNeed)
    (hOk : AbiCallOk onExit entry ctx abi .sysv)
    (hA : nArgs ≤ 8 := by omega)
    (hPre : ∀ rb, gprPre abi (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb) ⊢ abi.pre rb := by intro _; exact Entails.rfl)
    (hPost : ∀ rb rb', abi.post rb rb' ⊢ gprPost1 abi (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb) [rb'.x0] := by intro _ _; exact Entails.rfl) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c nArgs 1 stackNeed .sysv) (gpr1Spec cc nArgs abi)) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (nArgs := nArgs) (nRets := 1) (ccId := cc)
    (stackNeed := stackNeed) hStk hPre hPost hOk hA (by omega)

private theorem fnSpecAt_of_sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc nArgs stackNeed : Nat} {abi : AbiSpec}
    (hStk : abi.stackNeed ≤ stackNeed)
    (hOk : AbiCallOk onExit entry ctx abi .sysv)
    (hA : nArgs ≤ 8 := by omega)
    (hPre : ∀ rb, sretPre abi rb.x8 (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb) ⊢ abi.pre rb := by intro _; exact Entails.rfl)
    (hPost : ∀ rb rb', abi.post rb rb' ⊢ sretPost abi rb.x8 (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb) := by intro _ _; exact Entails.rfl) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (ProofLib.Arm64.V4.aapcs64SretCallSig nArgs stackNeed .sysv) (sretSpec cc nArgs abi)) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_sret (nArgs := nArgs) (ccId := cc)
    (stackNeed := stackNeed) hStk hPre hPost hOk hA

private theorem bug16MainExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (haddr : ∀ sretPtr strPtr dq bs pa sa,
      AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx (cliAddressSpec m sretPtr strPtr dq bs pa sa))
    (hrun : ∀ sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape pa sa,
      AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
        (dirtyRunRecvSpec m runPhys runSlots runStack
          sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape rName rDev
          tree dirtyTree body coinsBs prevOut prevErr pa sa)) :
    Arm64ExtSound onExit ctx
      (bug16MainExt m runPhys runSlots runStack
        rName rDev tree dirtyTree coinsBs body prevOut prevErr)
      (mainStackOf m runStack) .sysv := by
  intro sym ccId cc sig sp hCall hCc hSig
  have hIo : ctx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hctx)
      (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  dsimp only [bug16MainExt] at hCall hCc ⊢
  have hSt : ∀ {s}, (s == MAIN_ENTRY_SYM) = false →
      mainStackOf m runStack s = 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + runStack := by
    intro s hs; dsimp only [mainStackOf, mainStackNeed]; rw [hs]; simp; omega
  dsimp only [bug16MainCalls] at hCall
  split at hCall
  · subst hCall
    have hA : mainSymAddr pl 1 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 1, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_sym_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64CallConv 0 0 0 0 false := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = CallSig.c 0 0 (mainStackOf m runStack 1) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_noAllocShimV4 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
  · rcases hCall with ⟨pa, sa, rfl⟩
    have hA : mainSymAddr pl 2 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 2, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_sym_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64CallConv 2 1 0 0 false := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = CallSig.c 2 1 (mainStackOf m runStack 2) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_allocV4 (by rw [hSt rfl]; omega)
      (rust_alloc_in_runtime_ctx m pa sa hpl.hrm.runtime hrt hm)
  · rcases hCall with ⟨ptr, dq, s, pad, rfl⟩
    have hA : mainSymAddr pl 3 = pl.symAddr "strlen" := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 3, target := .sym "strlen" false, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_sym_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64CallConv 1 1 0 0 false := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = CallSig.c 1 1 (mainStackOf m runStack 3) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_of_gpr1 (by rw [hSt rfl]; dsimp only [strlenPaddedSpec]; omega)
      (LibsignalBinary.Proofs.Runtime.MemcmpStrlen.strlen_in_runtime_ctx hpl.hrm.runtime hrt ptr dq s pad)
  · rcases hCall with ⟨slicePtr, sretPtr, dq, bs, rfl⟩
    have hA : mainSymAddr pl 4 = pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 4, target := .sym "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" false, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_sym_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64Sret 2 := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 (mainStackOf m runStack 4) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_of_sret (by rw [hSt rfl]; dsimp only [fromUtf8Spec]; omega)
      (from_utf8_sym_ok slicePtr sretPtr dq bs hpl.hrm.runtime hrt)
  · rcases hCall with ⟨sretPtr, strPtr, dq, bs, pa, sa, rfl⟩
    have hA : mainSymAddr pl 6 = pl.atomAddr addressAtom.id := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 6, target := .atom addressAtom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_atom_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64CallConv 3 0 0 0 false := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = CallSig.c 3 0 (mainStackOf m runStack 6) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_of_gpr0 (by rw [hSt rfl]; dsimp only [cliAddressSpec]; omega)
      (haddr sretPtr strPtr dq bs pa sa)
  · rcases hCall with ⟨ptr, req, pa, sa, rfl⟩
    have hA : mainSymAddr pl 9 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 9, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_sym_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64CallConv 3 0 0 0 false := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = CallSig.c 3 0 (mainStackOf m runStack 9) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_deallocV4 (by rw [hSt rfl]; omega)
      (dealloc_no_refund_ok m ptr req pa sa m.freeStackNeed
        (fun p r pa' sa' => rust_dealloc_block_in_runtime_ctx m p r pa' sa' hpl.hrm.runtime hrt hm))
  · rcases hCall with ⟨sretPtr, origStdin, pa, sa, rfl⟩
    have hA : mainSymAddr pl 10 = pl.symAddr "_RNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdin" := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 10, target := .sym "_RNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdin" false, addend := 0, ccId := 10, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_sym_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64Sret 0 := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 0 (mainStackOf m runStack 10) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_of_sret (by rw [hSt rfl]; dsimp only [readStdinSpec]; omega)
      (read_stdin_sym_ok m sretPtr origStdin pa sa hpl.io hIo hm)
  · rcases hCall with ⟨sretPtr, pathPtr, dqFs, tr, rawC, pa, sa, rfl⟩
    have hA : mainSymAddr pl 12 = pl.symAddr "_RNvCs4gLz47EVBAN_16libsignal_cli_io9read_file" := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 12, target := .sym "_RNvCs4gLz47EVBAN_16libsignal_cli_io9read_file" false, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_sym_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64Sret 2 := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 (mainStackOf m runStack 12) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_of_sret (by rw [hSt rfl]; dsimp only [readFileCoinsSpec]; omega)
      (read_file_coins_sym_ok m sretPtr pathPtr dqFs tr rawC pa sa hpl.io hIo hm)
  · rcases hCall with ⟨sretPtr, callPtr, storesPtr, inPtr, nextPtr, dqIn, dqTape, pa, sa, rfl⟩
    have hA : mainSymAddr pl 28 = pl.atomAddr cliRunAtom.id := by
      have h := mainSymAddr_eq_callee pl (d := { sym := 28, target := .atom cliRunAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv }) (by decide)
      simpa [resolveTarget_atom_zero] using h
    rw [hA]
    have hCcEq : cc = aapcs64CallConv 5 0 0 0 false := by
      simp [cliMain_ccTable, GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hCc
      exact hCc.symm
    subst hCcEq
    have hSigEq : sig = CallSig.c 5 0 (mainStackOf m runStack 28) .sysv := (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_of_gpr0 (by rw [hSt rfl]; dsimp only [dirtyRunRecvSpec]; omega)
      (hrun sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape pa sa)
  · exact False.elim hCall

private theorem bug16MainLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hmainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (haddr : ∀ sretPtr strPtr dq bs pa sa,
      AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx (cliAddressSpec m sretPtr strPtr dq bs pa sa))
    (hrun : ∀ sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape pa sa,
      AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
        (dirtyRunRecvSpec m runPhys runSlots runStack
          sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape rName rDev
          tree dirtyTree body coinsBs prevOut prevErr pa sa)) :
    Arm64ProgLinked onExit ctx bug16MainProg
      (bug16MainExt m runPhys runSlots runStack
        rName rDev tree dirtyTree coinsBs body prevOut prevErr)
      (mainStackOf m runStack) .sysv := by
  have hExt := bug16MainExtSound m runPhys runSlots runStack
    rName rDev tree dirtyTree coinsBs body prevOut prevErr hpl hctx hrt hm haddr hrun
  refine Arm64ProgLinked.add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ hCc hCalls => ?_
  dsimp only [bug16MainExt, mainSymAddr, MAIN_ENTRY_SYM, mainStackOf,
    GeneratedLean.VDec.CliV5MainDecomp.cliMain_ccEntries] at hSym hCc hCalls ⊢
  simp only [beq_self_eq_true, ↓reduceIte] at hSym hCc hCalls ⊢
  have hCode : ctx ⊢ CodeAtomLoaded mainAtom pl := hmainCode
  have hVen : ctx ⊢ AtomVeneersLoaded mainAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.hrm.no_veneers mainAtom.id))
  refine cliMain_lowerSoundWith onExit pl ctx envCtx
    (mainStackNeed m runStack - 1248)
    (fun d => mainStackOf m runStack d.sym)
    hCode hVen
    (fun d hd => by
      have h1 := List.all_eq_true.mp main_hints_check.2.2.2.2.1 d hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hne : (d.sym == MAIN_ENTRY_SYM) = false := beq_false_of_ne h1.1.1
      simp only [mainStackOf, hne, Bool.false_eq_true, ↓reduceIte]; omega)
    (fun d calleeCc sig sp hd hCc' hSig' hCall' => by
      have h1 := List.all_eq_true.mp main_hints_check.2.2.2.2.1 d hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hWeak : pl.isUndefWeakTarget d.target = false := by
        cases ht : d.target with
        | sym nm w =>
          rw [ht] at h1
          cases w
          · rfl
          · simp at h1
        | atom id off => rfl
      refine ⟨hWeak, ?_⟩
      have hAddr : envCtx.symAddr d.sym = pl.resolveTarget d.target d.addend := by
        rw [hSym]; exact mainSymAddr_eq_callee pl hd
      rw [← hAddr, hSym]
      exact hCalls d.sym d.ccId calleeCc sig sp hCc' (h1.1.2 ▸ hSig') hCall')
    (fun d hd => by rw [hSym]; exact mainSymAddr_eq_sym pl hd)
    (fun d hd => by rw [hSym]; exact mainSymAddr_eq_dataRef pl hd)

private abbrev mainBlk (onExit : ProcessOutcome → Prop)
    (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (post : List Val → SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased bug16MainProg ext { tlsBase := tp }
    (fun o _ => onExit o)) .erased ext { tlsBase := tp } cliMain_l2 ab post post
    (fun o _ => onExit o) blkId args

/-! ## 3. Exit, Cleanup, & `cliRun` Blocks (`B151`, `B150`, `B140`, `B141`, `B96`, `B97`) -/

private theorem main_exit_b150 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tp cstrBufPtr : BitVec 64)
    (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (F : SepProp) (post : List Val → SepProp)
    (hpairs : pairs.length = 2)
    (hPost : (m.Heap pa sa ∗ F) ⊢ post [.int .w64 1#64]) :
    (MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ F) ⊢
      mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 150 [.int .w64 2#64, .int .w64 cstrBufPtr, .int .w64 1#64] := by
  have hFree : MainCstrBufOwn m.Block cstrBufPtr pairs ⊢
      |==> (⌜cstrBufPtr ≠ 0#64⌝ ∗ ptsToUninit cstrBufPtr 32 ∗ m.Block cstrBufPtr 32) := by
    have hne : pairs.isEmpty = false := by cases pairs <;> simp at hpairs ⊢
    have h := mainCstrBufOwn_dealloc (cstrBufPtr := cstrBufPtr) (pairs := pairs) m.Block hne
    simpa [hpairs] using h
  have hElim150 : AtomSep.IPM.ElimBupd
      (mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 150 [.int .w64 2#64, .int .w64 cstrBufPtr, .int .w64 1#64]) :=
    LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
  refine Entails.trans (sepConj_mono_left _ hFree) ?_
  refine bupd_elim_l ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hnz => ?_
  have hCall9 : (bug16MainExt m runPhys runSlots runStack
      rName rDev tree dirtyTree coinsBs body prevOut prevErr).calls 9 7
      (deallocV4Spec 7 m.Heap m.Block cstrBufPtr 32 pa sa) :=
    ⟨cstrBufPtr, 32, pa, sa, rfl⟩
  dsimp only [mainBlk]
  prog_enter
  v5_ipm_do (repeat prog_pure)
  prog_ext_call hCall9 with F
  · dsimp only [deallocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, gprPre, freeBlockNoRefundSpec, regsOfGpr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hnz⟩ Entails.rfl))
    sep_perm
  · intro rv
    dsimp only [deallocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, gprPost0, freeBlockNoRefundSpec]
    cases rv with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      dsimp only [wpOps]; prog_term
      prog_enter
      v5_ipm_do (repeat prog_pure)
      dsimp only [wpOps]; prog_term
      exact Entails.trans (by sep_perm) hPost

private theorem main_cleanup_b140 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tp cstrBufPtr inPtr : BitVec 64)
    (inCap : Nat) (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (F : SepProp) (post : List Val → SepProp)
    (hpairs : pairs.length = 2)
    (hinCap_pos : 1 ≤ inCap) (hinCap_lt : inCap < 2 ^ 63)
    (hPost : (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
        m.Heap pa sa ∗ F) ⊢ post [.int .w64 1#64]) :
    (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
      ptsToU64 (ab 0 + 80#64) .full inPtr ∗
      RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗
      m.Heap pa sa ∗ F) ⊢
      mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 140 [.int .w64 2#64, .int .w64 cstrBufPtr] := by
  have hCapNz : BitVec.ofNat 64 inCap ≠ 0#64 := by
    intro h
    have h0 := LibsignalBinary.Proofs.Cli.MainExecMain2a.ofNat64_eq_zero (by omega) h
    omega
  have hBufFree : RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ⊢
      |==> (⌜inPtr ≠ 0#64⌝ ∗ ptsToUninit inPtr inCap ∗ m.Block inPtr inCap) := by
    unfold RustVecU8Buf
    have hne : inCap ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨hlen, _hcap_lt, hnz, _hal, _hva, _hbnd⟩ => ?_
    refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_bytes inPtr (3#8 :: body) rfl)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine AtomSep.bupd_mono ?_
    refine pure_sepConj_intro_left hnz ?_
    have hEq : inCap = (3#8 :: body).length + (inCap - (3#8 :: body).length) := by omega
    conv => rhs; arg 1; rw [hEq, ptsToUninit_add (by omega)]
    sep_cancel
  have hElim140 : AtomSep.IPM.ElimBupd
      (mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 140 [.int .w64 2#64, .int .w64 cstrBufPtr]) :=
    LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
  refine Entails.trans (by sep_perm : _ ⊢
    RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗
    (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
     ptsToU64 (ab 0 + 80#64) .full inPtr ∗
     MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ hBufFree) ?_
  refine bupd_elim_l ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hin_nz => ?_
  have hCall9 : (bug16MainExt m runPhys runSlots runStack
      rName rDev tree dirtyTree coinsBs body prevOut prevErr).calls 9 7
      (deallocV4Spec 7 m.Heap m.Block inPtr inCap pa sa) :=
    ⟨inPtr, inCap, pa, sa, rfl⟩
  dsimp only [mainBlk]
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  rw [ite_eq_right (by simp [hCapNz])]
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  prog_ext_call hCall9 with
    (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
     ptsToU64 (ab 0 + 80#64) .full inPtr ∗
     MainCstrBufOwn m.Block cstrBufPtr pairs ∗ F)
  · dsimp only [deallocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, gprPre, freeBlockNoRefundSpec, regsOfGpr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hin_nz⟩ Entails.rfl))
    sep_perm
  · intro rv
    dsimp only [deallocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, gprPost0, freeBlockNoRefundSpec]
    cases rv with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      v5_ipm_do (repeat prog_pure)
      dsimp only [wpOps]; prog_term
      have hElim150 : AtomSep.IPM.ElimBupd
          (mainBlk onExit
            (bug16MainExt m runPhys runSlots runStack
              rName rDev tree dirtyTree coinsBs body prevOut prevErr)
            ab tp post 150 [.int .w64 2#64, .int .w64 cstrBufPtr, .int .w64 1#64]) :=
        LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
        (ptsToU64 (ab 0 + 80#64) .full inPtr ∗
         MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ F)) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 80#64) .full inPtr ∗
        (ptsToUninit (ab 0 + 56#64) 8 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ F)) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗
        (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ F)) ?_
      exact main_exit_b150 m runPhys runSlots runStack rName rDev tree dirtyTree
        coinsBs body prevOut prevErr ab tp cstrBufPtr pairs pa sa
        (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ F) post hpairs
        (Entails.trans (by sep_perm) hPost)

private theorem mainSymAddr_11 (pl : LinkPlacement) :
    mainSymAddr pl 11 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 11, target := .atom lanon_003f00a79e91920624d59726495b7b90_97Atom.id 0, addend := 0 }) (by decide)

private theorem mainSymAddr_13 (pl : LinkPlacement) :
    mainSymAddr pl 13 = pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 13, target := .atom rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_14 (pl : LinkPlacement) :
    mainSymAddr pl 14 = pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 14, target := .atom rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_15 (pl : LinkPlacement) :
    mainSymAddr pl 15 = pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off50Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 15, target := .atom LibsignalBinary.Generated.Cli.cst16_off50Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_16 (pl : LinkPlacement) :
    mainSymAddr pl 16 = pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off40Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 16, target := .atom LibsignalBinary.Generated.Cli.cst16_off40Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_17 (pl : LinkPlacement) :
    mainSymAddr pl 17 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 17, target := .atom lanon_003f00a79e91920624d59726495b7b90_51Atom.id 0, addend := 0 }) (by decide)

private theorem mainSymAddr_18 (pl : LinkPlacement) :
    mainSymAddr pl 18 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 18, target := .atom lanon_003f00a79e91920624d59726495b7b90_46Atom.id 0, addend := 0 }) (by decide)

private theorem mainSymAddr_19 (pl : LinkPlacement) :
    mainSymAddr pl 19 = pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off70Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 19, target := .atom LibsignalBinary.Generated.Cli.cst16_off70Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_20 (pl : LinkPlacement) :
    mainSymAddr pl 20 = pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off60Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 20, target := .atom LibsignalBinary.Generated.Cli.cst16_off60Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_21 (pl : LinkPlacement) :
    mainSymAddr pl 21 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 21, target := .atom lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0, addend := 0 }) (by decide)

private theorem mainSymAddr_22 (pl : LinkPlacement) :
    mainSymAddr pl 22 = pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off90Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 22, target := .atom LibsignalBinary.Generated.Cli.cst16_off90Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_23 (pl : LinkPlacement) :
    mainSymAddr pl 23 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 23, target := .atom lanon_003f00a79e91920624d59726495b7b90_49Atom.id 0, addend := 0 }) (by decide)

private theorem mainSymAddr_24 (pl : LinkPlacement) :
    mainSymAddr pl 24 = pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off80Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_dataRef pl (d := { sym := 24, target := .atom LibsignalBinary.Generated.Cli.cst16_off80Atom.id 0, addend := 0, symAddend := 0 }) (by decide)

private theorem mainSymAddr_25 (pl : LinkPlacement) :
    mainSymAddr pl 25 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 25, target := .atom lanon_003f00a79e91920624d59726495b7b90_47Atom.id 0, addend := 0 }) (by decide)

private theorem mainSymAddr_26 (pl : LinkPlacement) :
    mainSymAddr pl 26 = pl.atomAddr cst8Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 26, target := .atom cst8Atom.id 0, addend := 0 }) (by decide)

private theorem mainSymAddr_27 (pl : LinkPlacement) :
    mainSymAddr pl 27 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id := by
  simpa [resolveTarget_atom_zero] using
    mainSymAddr_eq_sym pl (d := { sym := 27, target := .atom lanon_003f00a79e91920624d59726495b7b90_53Atom.id 0, addend := 0 }) (by decide)

set_option maxHeartbeats 600000 in
private theorem main_run_b96 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tp cstrBufPtr inPtr cPtr : BitVec 64)
    (np p3 p5 w40 w48 w58 : BitVec 64)
    (inCap : Nat) (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (F : SepProp) (post : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hpairs : pairs.length = 2)
    (hbody_le : (3#8 :: body).length ≤ STDIN_CAP)
    (hinCap_pos : 1 ≤ inCap) (hinCap_lt : inCap < 2 ^ 63)
    (hpa : runPhys ≤ pa) (hsa : runSlots ≤ sa)
    (hPost : (∃ₛ pa' sa' : Nat,
        ⌜pa - runPhys ≤ pa' ∧ sa - runSlots ≤ sa'⌝ ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 16 ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗
        ptsToUninit (ab 0 + 120#64) 56 ∗
        ptsToUninit (ab 0 + 440#64) 344 ∗
        ptsToUninit (ab 0 + 784#64) 320 ∗
        CoinsState pl .discarded cPtr coinsBs ∗
        CliHwStorageInv pl ∗
        openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗
        stdoutStream prevOut ∗ stderrStream prevErr ∗
        fsTreeOwn .full dirtyTree ∗ m.Heap pa' sa' ∗ F) ⊢ post [.int .w64 1#64]) :
    (Cst16Ro pl ∗
      CallHeapAt678 m.Block p3 np (speTagBaseWord + 3#64) p5 w40 w48 w58 (.recv rName rDev) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToU64 (ab 0 + 64#64) .full w40 ∗
      ptsToU64 (ab 0 + 72#64) .full w48 ∗
      ptsToU64 (ab 0 + 80#64) .full inPtr ∗
      ptsToU64 (ab 0 + 88#64) .full w58 ∗
      ptsToUninit (ab 0 + 120#64) 56 ∗
      ptsToUninit (ab 0 + 440#64) 344 ∗
      ptsToUninit (ab 0 + 784#64) 320 ∗
      RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗
      CoinsState pl .discarded cPtr coinsBs ∗
      CliHwStorageInv pl ∗
      openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗
      stdoutStream prevOut ∗ stderrStream prevErr ∗
      fsTreeOwn .full tree ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗
      m.Heap pa sa ∗ F) ⊢
      mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 96
        [.int .w64 np, .int .w64 2#64, .int .w64 (ab 0 + 1152#64), .int .w64 p3,
         .int .w64 cstrBufPtr, .int .w64 p5, .int .w64 (BitVec.ofNat 64 inCap),
         .int .w64 (speTagBaseWord + 3#64), .int .w64 (BitVec.ofNat 64 (3#8 :: body).length)] := by
  have hSym : ∀ k,
      (progArch arm64V4Arch .erased bug16MainProg
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        { tlsBase := tp } (fun o _ => onExit o)).symAddr
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr) k =
      mainSymAddr pl k := fun _ => rfl
  -- Open RustVecU8Buf before stepping so ptsTo inPtr is ready for call 28
  refine Entails.trans (by sep_perm : _ ⊢
    RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Buf_open_ptsTo m.Block inCap inPtr (3#8 :: body))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hin_bnd, _hin_le⟩ => ?_
  -- Split 120:56 and 784:320 into the exact store chunks of B96 + B97
  v5_split_uninit (ab 0 + 120#64) into [8, 8, 8, 8, 8, 8, 8]
  v5_split_uninit (ab 0 + 784#64) into
    [8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 8]
  dsimp only [Cst16Ro]
  dsimp only [mainBlk]
  prog_enter
  -- Step B96 across the 6 cst16 loads (syms 16, 15, 20, 19, 24, 22)
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  rw [hSym 16, mainSymAddr_16]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  rw [hSym 15, mainSymAddr_15]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  rw [hSym 20, mainSymAddr_20]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  rw [hSym 19, mainSymAddr_19]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  rw [hSym 24, mainSymAddr_24]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  rw [hSym 22, mainSymAddr_22]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  simp only [hSym, mainSymAddr_17, mainSymAddr_18, mainSymAddr_21, mainSymAddr_23,
    mainSymAddr_25, mainSymAddr_26, mainSymAddr_27]
  rw [show Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 LibsignalBinary.Generated.Cli.cst16_off40Atom.bytes))) =
        AsmCore.leBytes128 (AsmCore.word128OfBytesLE LibsignalBinary.Generated.Cli.cst16_off40Atom.bytes 0) by decide,
      show Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 LibsignalBinary.Generated.Cli.cst16_off50Atom.bytes))) =
        AsmCore.leBytes128 (AsmCore.word128OfBytesLE LibsignalBinary.Generated.Cli.cst16_off50Atom.bytes 0) by decide,
      show Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 LibsignalBinary.Generated.Cli.cst16_off60Atom.bytes))) =
        AsmCore.leBytes128 (AsmCore.word128OfBytesLE LibsignalBinary.Generated.Cli.cst16_off60Atom.bytes 0) by decide,
      show Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 LibsignalBinary.Generated.Cli.cst16_off70Atom.bytes))) =
        AsmCore.leBytes128 (AsmCore.word128OfBytesLE LibsignalBinary.Generated.Cli.cst16_off70Atom.bytes 0) by decide,
      show Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 LibsignalBinary.Generated.Cli.cst16_off80Atom.bytes))) =
        AsmCore.leBytes128 (AsmCore.word128OfBytesLE LibsignalBinary.Generated.Cli.cst16_off80Atom.bytes 0) by decide,
      show Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 LibsignalBinary.Generated.Cli.cst16_off90Atom.bytes))) =
        AsmCore.leBytes128 (AsmCore.word128OfBytesLE LibsignalBinary.Generated.Cli.cst16_off90Atom.bytes 0) by decide]
  dsimp only [Val.encodeLE, Val.as64, Val.as128]
  -- Pack CliCallOwn at ab 0 + 120#64 and StoresOwn at ab 0 + 784#64
  have hCallPack := pack_callOwn_at_78 m.Block (ab 0) (by bv_omega)
    p3 np (speTagBaseWord + 3#64) p5 w40 w48 w58 (.recv rName rDev)
  have hStoresPack := pack_empty_stores_at_310 pl m.Block (spF := ab 0) (by bv_omega)
  have hCall28 : (bug16MainExt m runPhys runSlots runStack
      rName rDev tree dirtyTree coinsBs body prevOut prevErr).calls 28 6
      (gpr0Spec 6 5 (dirtyRunRecvSpec m runPhys runSlots runStack
        (ab 0 + 440#64) (ab 0 + 120#64) (ab 0 + 784#64) inPtr cPtr .full .discarded
        rName rDev tree dirtyTree body coinsBs prevOut prevErr pa sa)) :=
    ⟨ab 0 + 440#64, ab 0 + 120#64, ab 0 + 784#64, inPtr, cPtr, .full, .discarded, pa, sa, rfl⟩
  let R97 : SepProp :=
    ptsToUninit (ab 0 + 440#64) 344 ∗
    ptsTo inPtr .full (3#8 :: body) ∗
    CoinsState pl .discarded cPtr coinsBs ∗
    CliHwStorageInv pl ∗
    openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗
    stdoutStream prevOut ∗ stderrStream prevErr ∗
    fsTreeOwn .full tree ∗ m.Heap pa sa ∗
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
    ptsToU64 (ab 0 + 64#64) .full w40 ∗
    ptsToU64 (ab 0 + 72#64) .full w48 ∗
    ptsToU64 (ab 0 + 80#64) .full inPtr ∗
    ptsToU64 (ab 0 + 88#64) .full w58 ∗
    LibsignalBinary.Proofs.Cli.MainExecMain2a.RustVecU8BufTail m.Block inCap inPtr (3#8 :: body) ∗
    MainCstrBufOwn m.Block cstrBufPtr pairs ∗ F
  refine Entails.trans (by dsimp only [R97]; unfold ptsToU64; sep_cancel)
    (Entails.trans (sepConj_mono hCallPack (sepConj_mono hStoresPack (Entails.refl R97))) ?_)
  dsimp only [R97]
  prog_ext_call hCall28 with
    (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
     ptsToU64 (ab 0 + 64#64) .full w40 ∗
     ptsToU64 (ab 0 + 72#64) .full w48 ∗
     ptsToU64 (ab 0 + 80#64) .full inPtr ∗
     ptsToU64 (ab 0 + 88#64) .full w58 ∗
     LibsignalBinary.Proofs.Cli.MainExecMain2a.RustVecU8BufTail m.Block inCap inPtr (3#8 :: body) ∗
     MainCstrBufOwn m.Block cstrBufPtr pairs ∗ F)
  · dsimp only [gpr0Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, gprPre, dirtyRunRecvSpec, regsOfGpr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, rfl,
       by intro h; have : (ab 0 + 440#64).toNat = 0 := congrArg BitVec.toNat h; bv_omega,
       by bv_omega, by bv_omega,
       by intro h; have : (ab 0 + 120#64).toNat = 0 := congrArg BitVec.toNat h; bv_omega,
       by bv_omega, by bv_omega,
       by intro h; have : (ab 0 + 784#64).toNat = 0 := congrArg BitVec.toNat h; bv_omega,
       by bv_omega, by bv_omega,
       hin_bnd,
       by unfold STDIN_CAP at hbody_le; omega,
       by unfold STDIN_CAP at hbody_le; simp at hbody_le; omega,
       hpa, hsa⟩ Entails.rfl))
    sep_perm
  · intro rv
    dsimp only [gpr0Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, gprPost0, dirtyRunRecvSpec]
    cases rv with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0]
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pa' => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sa' => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
      -- Unpack CliRunResultOwn ... none to get vecNoneNicheWord at ab 0 + 440#64
      dsimp only [CliRunResultOwn]
      v5_unpack
      rename_i tail336 hTail336
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      rw [ite_eq_left (by decide)]
      -- vecNoneNicheWord + 1 == 0 is true → takes B140
      -- Re-close RustVecU8Buf and call main_cleanup_b140
      have hElim140 : AtomSep.IPM.ElimBupd
          (mainBlk onExit
            (bug16MainExt m runPhys runSlots runStack
              rName rDev tree dirtyTree coinsBs body prevOut prevErr)
            ab tp post 140 [.int .w64 2#64, .int .w64 cstrBufPtr]) :=
        LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
      -- Forget ab 0 + 64, 72, 88, 440 (niche word), 448 (tail336) into uninit
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo inPtr .full (3#8 :: body) ∗
         LibsignalBinary.Proofs.Cli.MainExecMain2a.RustVecU8BufTail m.Block inCap inPtr (3#8 :: body)) ∗
        ptsToU64 (ab 0 + 64#64) .full w40 ∗
        ptsToU64 (ab 0 + 72#64) .full w48 ∗
        ptsToU64 (ab 0 + 88#64) .full w58 ∗
        ptsToU64 (ab 0 + 440#64) .full vecNoneNicheWord ∗
        ptsTo (ab 0 + 440#64 + 8#64) .full tail336 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (rustVecU8Buf_close_ptsTo m.Block inCap inPtr (3#8 :: body))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _))) ?_
      refine bupd_elim_mid ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 72#64) .full w48 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 88#64) .full w58 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 440#64) .full vecNoneNicheWord ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ab 0 + 440#64 + 8#64) .full tail336 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_bytes _ tail336 hTail336.2)) ?_
      refine bupd_elim_l ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
        ptsToU64 (ab 0 + 80#64) .full inPtr ∗
        RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗
        m.Heap pa' sa' ∗ _) ?_
      refine main_cleanup_b140 m runPhys runSlots runStack rName rDev tree dirtyTree
        coinsBs body prevOut prevErr ab tp cstrBufPtr inPtr inCap pairs pa' sa' _ post
        hpairs hinCap_pos hinCap_lt ?_
      refine Entails.trans ?_ hPost
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left ⟨hpa', hsa'⟩ ?_
      rw [show ptsToUninit (ab 0 + 64#64) 16 =
            (ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8) by
            rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by omega)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd],
          show ptsToUninit (ab 0 + 80#64) 16 =
            (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8) by
            rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by omega)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd],
          show ptsToUninit (ab 0 + 440#64) 344 =
            (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 336) by
            rw [show (344 : Nat) = 8 + 336 from rfl, ptsToUninit_add (by omega)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      sep_perm

/-! ## 4. `stdin` / `coins` Setup (`B78..B85`) & `"recv"` Dispatch (`B39..B44`) -/

set_option maxHeartbeats 600000 in
private theorem main_after_parse_b78 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tp cstrBufPtr strPtr : BitVec 64)
    (np w40 w48 w58 : BitVec 64)
    (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (F : SepProp) (post : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hpairs : pairs.length = 2)
    (hcoinsValid : CoinsTreeValid tree (some coinsBs))
    (hcoinsCap : coinsBs.length ≤ FILE_CAP)
    (hbody_le : (3#8 :: body).length ≤ STDIN_CAP)
    (hpa : 2 * IO_CALL_PHYS + runPhys ≤ pa)
    (hsa : 2 * IO_CALL_SLOTS + runSlots ≤ sa)
    (hPost : (∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
        ⌜pa - (2 * IO_CALL_PHYS + runPhys) ≤ pa' ∧
          sa - (2 * IO_CALL_SLOTS + runSlots) ≤ sa'⌝ ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 16 ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗
        ptsToUninit (ab 0 + 96#64) 24 ∗
        ptsToUninit (ab 0 + 120#64) 56 ∗
        ptsToUninit (ab 0 + 440#64) 344 ∗
        ptsToUninit (ab 0 + 784#64) 320 ∗
        CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
        CliHwStorageInv pl ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream prevOut ∗ stderrStream prevErr ∗
        fsTreeOwn .full dirtyTree ∗ m.Heap pa' sa' ∗ F) ⊢ post [.int .w64 1#64]) :
    (Cst16Ro pl ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
      CallHeapAt678 m.Block 2#64 np (speTagBaseWord + 3#64) (cstrBufPtr + 16#64) w40 w48 w58 (.recv rName rDev) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToU64 (ab 0 + 64#64) .full w40 ∗
      ptsToU64 (ab 0 + 72#64) .full w48 ∗
      ptsToUninit (ab 0 + 80#64) 8 ∗
      ptsToU64 (ab 0 + 88#64) .full w58 ∗
      ptsToUninit (ab 0 + 96#64) 24 ∗
      ptsToUninit (ab 0 + 120#64) 56 ∗
      ptsToUninit (ab 0 + 440#64) 344 ∗
      ptsToUninit (ab 0 + 784#64) 320 ∗
      CoinsGlobalsOwn pl 1#64 0 ∗
      stdinStream (3#8 :: body) ∗
      CliHwStorageInv pl ∗
      fdCredit (FsState.maxOpenFds - 3) ∗
      stdoutStream prevOut ∗ stderrStream prevErr ∗
      fsTreeOwn .full tree ∗
      MainStrVecOwn m.Block 4 strPtr pairs ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗
      m.Heap pa sa ∗ F) ⊢
      mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 79
        [.int .w64 strPtr, .int .w64 np, .int .w64 2#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 2#64, .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + 16#64),
         .int .w64 4#64, .int .w64 (speTagBaseWord + 3#64), .int .w64 0#64] := by
  have hSym : ∀ k,
      (progArch arm64V4Arch .erased bug16MainProg
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        { tlsBase := tp } (fun o _ => onExit o)).symAddr
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr) k =
      mainSymAddr pl k := fun _ => rfl
  have hStrFree : MainStrVecOwn m.Block 4 strPtr pairs ⊢
      |==> (⌜strPtr ≠ 0#64 ∧ 4 ≤ 4 ∧ 4 ≤ 4096⌝ ∗
        ptsToUninit strPtr 64 ∗ m.Block strPtr 64) := by
    have hne : pairs.isEmpty = false := by cases pairs <;> simp at hpairs ⊢
    exact mainStrVecOwn_dealloc (strCap := 4) (strBufPtr := strPtr) (pairs := pairs) m.Block hne
  have hElim79 : AtomSep.IPM.ElimBupd
      (mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 79
        [.int .w64 strPtr, .int .w64 np, .int .w64 2#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 2#64, .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + 16#64),
         .int .w64 4#64, .int .w64 (speTagBaseWord + 3#64), .int .w64 0#64]) :=
    LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
  refine Entails.trans (by sep_perm : _ ⊢ MainStrVecOwn m.Block 4 strPtr pairs ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hStrFree) ?_
  refine bupd_elim_l ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hstr_nz, _, _⟩ => ?_
  -- Split fdCredit (maxOpenFds - 3) into fdCredit 1 ∗ fdCredit (maxOpenFds - 4)
  have hFdSplit : fdCredit (FsState.maxOpenFds - 3) =
      (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) := by
    rw [show FsState.maxOpenFds - 3 = 1 + (FsState.maxOpenFds - 4) by decide]
    exact AtomSep.fdCredit_add 1 (FsState.maxOpenFds - 4)
  rw [hFdSplit]
  -- Step B79 → dealloc(strPtr, 64, 8) → B80 → B82
  have hCall9 : (bug16MainExt m runPhys runSlots runStack
      rName rDev tree dirtyTree coinsBs body prevOut prevErr).calls 9 7
      (deallocV4Spec 7 m.Heap m.Block strPtr 64 pa sa) :=
    ⟨strPtr, 64, pa, sa, rfl⟩
  dsimp only [mainBlk]
  prog_enter
  v5_ipm_do (repeat prog_pure)
  prog_ext_call hCall9 with
    (Cst16Ro pl ∗
     ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
     CallHeapAt678 m.Block 2#64 np (speTagBaseWord + 3#64) (cstrBufPtr + 16#64) w40 w48 w58 (.recv rName rDev) ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToU64 (ab 0 + 64#64) .full w40 ∗
     ptsToU64 (ab 0 + 72#64) .full w48 ∗
     ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsToU64 (ab 0 + 88#64) .full w58 ∗
     ptsToUninit (ab 0 + 96#64) 24 ∗
     ptsToUninit (ab 0 + 120#64) 56 ∗
     ptsToUninit (ab 0 + 440#64) 344 ∗
     ptsToUninit (ab 0 + 784#64) 320 ∗
     CoinsGlobalsOwn pl 1#64 0 ∗
     stdinStream (3#8 :: body) ∗
     CliHwStorageInv pl ∗
     fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4) ∗
     stdoutStream prevOut ∗ stderrStream prevErr ∗
     fsTreeOwn .full tree ∗
     MainCstrBufOwn m.Block cstrBufPtr pairs ∗ F)
  · dsimp only [deallocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, gprPre, freeBlockNoRefundSpec, regsOfGpr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hstr_nz⟩ Entails.rfl))
    sep_perm
  · intro rv
    dsimp only [deallocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, gprPost0, freeBlockNoRefundSpec]
    cases rv with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      dsimp only [wpOps]; prog_term
      -- B80 → B82 (speTagBaseWord + 3#64 is Recv, not Keygen)
      prog_enter
      v5_ipm_do (repeat prog_pure)
      dsimp only [wpOps]; prog_term
      rw [ite_eq_left (by decide)]
      -- B82: call read_stdin (sym 10, cc 10) at ab 0 + 96#64
      have hCall10 : (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr).calls 10 10
          (sretSpec 10 0 (readStdinSpec m (ab 0 + 96#64) (3#8 :: body) pa sa)) :=
        ⟨ab 0 + 96#64, 3#8 :: body, pa, sa, rfl⟩
      prog_enter
      v5_ipm_do (repeat prog_pure)
      prog_ext_call hCall10 with
        (Cst16Ro pl ∗
         ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
         CallHeapAt678 m.Block 2#64 np (speTagBaseWord + 3#64) (cstrBufPtr + 16#64) w40 w48 w58 (.recv rName rDev) ∗
         ptsToUninit (ab 0 + 56#64) 8 ∗
         ptsToU64 (ab 0 + 64#64) .full w40 ∗
         ptsToU64 (ab 0 + 72#64) .full w48 ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗
         ptsToU64 (ab 0 + 88#64) .full w58 ∗
         ptsToUninit (ab 0 + 120#64) 56 ∗
         ptsToUninit (ab 0 + 440#64) 344 ∗
         ptsToUninit (ab 0 + 784#64) 320 ∗
         CoinsGlobalsOwn pl 1#64 0 ∗
         CliHwStorageInv pl ∗
         fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4) ∗
         stdoutStream prevOut ∗ stderrStream prevErr ∗
         fsTreeOwn .full tree ∗
         MainCstrBufOwn m.Block cstrBufPtr pairs ∗ F)
      · dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
          ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPre, readStdinSpec, regsOfGpr]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, by intro h; have : (ab 0 + 96#64).toNat = 0 := congrArg BitVec.toNat h; bv_omega,
           by bv_omega, by bv_omega, by omega, by omega⟩ Entails.rfl))
        sep_perm
      · intro rv
        cases rv with
        | cons _ _ =>
          dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
            ProofLib.Arm64.V4.Bridges.matchGprList]
          exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
        | nil =>
          dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
            ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPost, readStdinSpec]
          rw [ite_eq_left hbody_le]
          v5_unpack
          rename_i inCap inPtr pa1 sa1 hStdinPost
          -- Normalize ab 0 + 96 + 8/16 and turn fdCredit 1 ∗ stdinStream [] into openatCap
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans (by sep_perm : _ ⊢ (fdCredit 1 ∗ stdinStream []) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Runtime.Defs.openatCap_intro [])) ?_
          -- B82 loads ab 0 + 96 (inCap), 104 (inPtr), 112 (inLen), stores inPtr at ab 0 + 80, br 83
          v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
          dsimp only [wpOps]; prog_term
          -- B83: call read_file("coins") (sym 12, cc 5) at ab 0 + 440#64
          v5_split_uninit (ab 0 + 440#64) into [24, 320]
          have hCall12 : (bug16MainExt m runPhys runSlots runStack
              rName rDev tree dirtyTree coinsBs body prevOut prevErr).calls 12 5
              (sretSpec 5 2 (readFileCoinsSpec m (ab 0 + 440#64)
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id)
                .full tree (some coinsBs) pa1 sa1)) :=
            ⟨ab 0 + 440#64, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id,
             .full, tree, some coinsBs, pa1, sa1, rfl⟩
          prog_enter
          v5_ipm_do (repeat prog_pure)
          rw [hSym 11, mainSymAddr_11]
          prog_ext_call hCall12 with
            (Cst16Ro pl ∗
             CallHeapAt678 m.Block 2#64 np (speTagBaseWord + 3#64) (cstrBufPtr + 16#64) w40 w48 w58 (.recv rName rDev) ∗
             ptsToUninit (ab 0 + 56#64) 8 ∗
             ptsToU64 (ab 0 + 64#64) .full w40 ∗
             ptsToU64 (ab 0 + 72#64) .full w48 ∗
             ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (.int .w64 inPtr)) ∗
             ptsToU64 (ab 0 + 88#64) .full w58 ∗
             ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 inCap) ∗
             ptsToU64 (ab 0 + 104#64) .full inPtr ∗
             ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 (3#8 :: body).length) ∗
             ptsToUninit (ab 0 + 120#64) 56 ∗
             ptsToUninit (ab 0 + 464#64) 320 ∗
             ptsToUninit (ab 0 + 784#64) 320 ∗
             RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗
             CoinsGlobalsOwn pl 1#64 0 ∗
             CliHwStorageInv pl ∗
             fdCredit (FsState.maxOpenFds - 4) ∗
             stdoutStream prevOut ∗ stderrStream prevErr ∗
             MainCstrBufOwn m.Block cstrBufPtr pairs ∗ F)
          · dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
              ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPre, readFileCoinsSpec, regsOfGpr]
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
              ⟨rfl, rfl, rfl,
               by intro h; have : (ab 0 + 440#64).toNat = 0 := congrArg BitVec.toNat h; bv_omega,
               by bv_omega, by bv_omega, hCoinsPathBnd, hcoinsValid,
               by omega, by omega⟩ Entails.rfl))
            sep_perm
          · intro rv
            cases rv with
            | cons _ _ =>
              dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                ProofLib.Arm64.V4.Bridges.matchGprList]
              exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
            | nil =>
              dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPost, readFileCoinsSpec,
                LibsignalBinary.Proofs.Cli.MainExecMain2.CoinsSretPost, Option.getD]
              rw [ite_eq_left hcoinsCap]
              v5_unpack
              rename_i cCap cPtr pa2 sa2 hCoinsPost
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              v5_ipm_do (repeat (first | prog_pure | prog_load))
              dsimp only [wpOps]; prog_term
              -- B83 → B84 (cCap + 1 ≠ 0)
              have hcCapLt : cCap < 2 ^ 63 := by unfold FILE_CAP at hCoinsPost; omega
              have hInCapLt : inCap < 2 ^ 63 := by unfold STDIN_CAP at hStdinPost; omega
              have hcCapNe : BitVec.ofNat 64 cCap + 1#64 ≠ 0#64 :=
                LibsignalBinary.Proofs.Cli.MainExecMain2a.ofNat_add_one_ne_zero hcCapLt
              have hInCapNe : BitVec.ofNat 64 inCap + 1#64 ≠ 0#64 :=
                LibsignalBinary.Proofs.Cli.MainExecMain2a.ofNat_add_one_ne_zero hInCapLt
              rw [ite_eq_right (by simp [hcCapNe])]
              -- B84 → B85 (inCap + 1 ≠ 0)
              prog_enter
              v5_ipm_do (repeat prog_pure)
              dsimp only [wpOps]; prog_term
              rw [ite_eq_right (by simp [hInCapNe])]
              -- B85: stores cPtr to NEXT_0 (sym 13) and coinsLen to LEFT_0 (sym 14), br 96
              dsimp only [CoinsGlobalsOwn]
              prog_enter
              v5_ipm_do (repeat (first | prog_pure | prog_load))
              rw [hSym 13, mainSymAddr_13]
              v5_ipm_do (repeat (first | prog_pure | prog_store))
              rw [hSym 14, mainSymAddr_14]
              v5_ipm_do (repeat (first | prog_pure | prog_store))
              dsimp only [wpOps]; prog_term
              rw [ite_eq_left (by decide)]
              dsimp only [Val.encodeLE, Val.as64]
              -- Now at B96! Leak coins into CoinsState and forget ab 0 + 96..120 and 440..464!
              have hElim96 : AtomSep.IPM.ElimBupd
                  (mainBlk onExit
                    (bug16MainExt m runPhys runSlots runStack
                      rName rDev tree dirtyTree coinsBs body prevOut prevErr)
                    ab tp post 96
                    [.int .w64 np, .int .w64 2#64, .int .w64 (ab 0 + 1152#64), .int .w64 2#64,
                     .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + 16#64),
                     .int .w64 (BitVec.ofNat 64 inCap),
                     .int .w64 (speTagBaseWord + 3#64),
                     .int .w64 (BitVec.ofNat 64 (3#8 :: body).length)]) :=
                LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide +kernel)
              have hLeak := rustVecU8Buf_leak_persist pl m.Block (cap := cCap) (ptr := cPtr) (bs := coinsBs) hcCapLt
              -- Extract (3#8 :: body).length ≤ inCap from RustVecU8Buf
              refine Entails.trans (by sep_perm : _ ⊢
                RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ LibsignalBinary.Proofs.Cli.MainExecMain2a.rustVecU8Buf_len_le_cap) ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hInLenLeCap => ?_
              have hInCapPos : 1 ≤ inCap := by simp at hInLenLeCap; omega
              -- Pack CoinsGlobalsOwn pl cPtr coinsBs.length ∗ RustVecU8Buf → CoinsState
              -- Forget ab 0 + 96, 104, 112, 440, 448, 456 into uninit
              refine Entails.trans (by unfold CoinsGlobalsOwn ptsToU64; sep_perm : _ ⊢
                (CoinsGlobalsOwn pl cPtr coinsBs.length ∗ RustVecU8Buf m.Block cCap cPtr coinsBs) ∗
                ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 inCap) ∗
                ptsToU64 (ab 0 + 104#64) .full inPtr ∗
                ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 (3#8 :: body).length) ∗
                ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 cCap) ∗
                ptsToU64 (ab 0 + 448#64) .full cPtr ∗
                ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 coinsBs.length) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ hLeak) ?_
              refine bupd_elim_l ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _))) ?_
              refine bupd_elim_mid ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 104#64) .full inPtr ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 (3#8 :: body).length) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 cCap) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 448#64) .full cPtr ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 coinsBs.length) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              -- Merge ab 0 + 440..464 + 464..784 into 440:344 and 96..120 into 96:24
              have hM440 : (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8 ∗
                  ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 320) =
                  ptsToUninit (ab 0 + 440#64) 344 := by
                rw [show (344 : Nat) = 8 + (8 + (8 + 320)) from rfl,
                    ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              have hM96 : (ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
                  ptsToUninit (ab 0 + 112#64) 8) = ptsToUninit (ab 0 + 96#64) 24 := by
                rw [show (24 : Nat) = 8 + (8 + 8) from rfl,
                    ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              refine Entails.trans (by
                rw [← hM440, ← hM96]; unfold ptsToU64; sep_cancel : _ ⊢
                Cst16Ro pl ∗
                CallHeapAt678 m.Block 2#64 np (speTagBaseWord + 3#64) (cstrBufPtr + 16#64) w40 w48 w58 (.recv rName rDev) ∗
                ptsToUninit (ab 0 + 56#64) 8 ∗
                ptsToU64 (ab 0 + 64#64) .full w40 ∗
                ptsToU64 (ab 0 + 72#64) .full w48 ∗
                ptsToU64 (ab 0 + 80#64) .full inPtr ∗
                ptsToU64 (ab 0 + 88#64) .full w58 ∗
                ptsToUninit (ab 0 + 120#64) 56 ∗
                ptsToUninit (ab 0 + 440#64) 344 ∗
                ptsToUninit (ab 0 + 784#64) 320 ∗
                RustVecU8Buf m.Block inCap inPtr (3#8 :: body) ∗
                CoinsState pl .discarded cPtr coinsBs ∗
                CliHwStorageInv pl ∗
                openatCap ∗ fdCredit (FsState.maxOpenFds - 4) ∗
                stdoutStream prevOut ∗ stderrStream prevErr ∗
                fsTreeOwn .full tree ∗
                MainCstrBufOwn m.Block cstrBufPtr pairs ∗
                m.Heap pa2 sa2 ∗ (ptsToUninit (ab 0 + 96#64) 24 ∗ F)) ?_
              refine main_run_b96 m runPhys runSlots runStack rName rDev tree dirtyTree
                coinsBs body prevOut prevErr ab tp cstrBufPtr inPtr cPtr
                np 2#64 (cstrBufPtr + 16#64) w40 w48 w58 inCap pairs pa2 sa2
                (ptsToUninit (ab 0 + 96#64) 24 ∗ F) post
                hab_al hab_bnd hpairs hbody_le hInCapPos hInCapLt (by omega) (by omega) ?_
              refine AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' => ?_
              refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
              refine Entails.trans ?_ hPost
              refine Entails.trans ?_ (sepExists_intro _ pa')
              refine Entails.trans ?_ (sepExists_intro _ sa')
              refine Entails.trans ?_ (sepExists_intro _ cPtr)
              refine Entails.trans ?_ (sepExists_intro _ stdioOpenTok)
              refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
              rw [hFdSplit]; unfold openatCap
              sep_perm

set_option maxHeartbeats 600000 in
private theorem main_dispatch_recv_b39 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (peerAddrText : String) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (tree dirtyTree : FsTree) (coinsBs body prevOut prevErr : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tp cstrBufPtr strPtr p0 p1 : BitVec 64)
    (pa sa : Nat) (F : SepProp) (post : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + (bytesOfString peerAddrText).length ≤ 2 ^ 64)
    (hpeer_le : (bytesOfString peerAddrText).length ≤ FILE_CAP)
    (hparseAddr : parseCliAddress uuidTryParse (bytesOfString peerAddrText) = some (rName, rDev))
    (hcoinsValid : CoinsTreeValid tree (some coinsBs))
    (hcoinsCap : coinsBs.length ≤ FILE_CAP)
    (hbody_le : (3#8 :: body).length ≤ STDIN_CAP)
    (hpa : IO_STEP_PHYS + 2 * IO_CALL_PHYS + runPhys ≤ pa)
    (hsa : IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + runSlots ≤ sa)
    (hPost : (∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
        ⌜pa - (IO_STEP_PHYS + 2 * IO_CALL_PHYS + runPhys) ≤ pa' ∧
          sa - (IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + runSlots) ≤ sa'⌝ ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 16 ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗
        ptsToUninit (ab 0 + 96#64) 24 ∗
        ptsToUninit (ab 0 + 120#64) 56 ∗
        ptsToUninit (ab 0 + 440#64) 344 ∗
        ptsToUninit (ab 0 + 784#64) 320 ∗
        CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
        CliHwStorageInv pl ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream prevOut ∗ stderrStream prevErr ∗
        fsTreeOwn .full dirtyTree ∗ m.Heap pa' sa' ∗ F) ⊢ post [.int .w64 1#64]) :
    let pairs : List (BitVec 64 × List (BitVec 8)) :=
      [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)]
    (Cst16Ro pl ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
      ptsTo p0 .discarded cmdRecvBytes ∗
      ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗
      ptsToUninit (ab 0 + 96#64) 24 ∗
      ptsToUninit (ab 0 + 120#64) 56 ∗
      ptsToUninit (ab 0 + 440#64) 344 ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗
      ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full 2#64 ∗
      ptsToUninit (ab 0 + 808#64) 296 ∗
      CoinsGlobalsOwn pl 1#64 0 ∗
      stdinStream (3#8 :: body) ∗
      CliHwStorageInv pl ∗
      fdCredit (FsState.maxOpenFds - 3) ∗
      stdoutStream prevOut ∗ stderrStream prevErr ∗
      fsTreeOwn .full tree ∗
      MainStrVecOwn m.Block 4 strPtr pairs ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗
      m.Heap pa sa ∗ F) ⊢
      mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 39
        [.int .w64 2#64, .int .w64 (ab 0 + 1152#64), .int .w64 2#64,
         .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + 16#64), .int .w64 4#64] := by
  intro pairs
  -- Open MainStrVecOwn to expose the 4 u64 slice descriptor words at strPtr..strPtr+32
  have hStrOpen : MainStrVecOwn m.Block 4 strPtr pairs =
      (⌜4 ≤ 4 ∧ 2 ≤ 4 ∧ 4 ≤ 4096 ∧ strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧
        strPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
       ptsToU64 strPtr .full p0 ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 cmdRecvBytes.length) ∗
       ptsToU64 (strPtr + 16#64) .full p1 ∗
       ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 (bytesOfString peerAddrText).length) ∗
       ptsToUninit (strPtr + 32#64) 32 ∗
       m.Block strPtr 64) := by
    unfold MainStrVecOwn
    dsimp only [pairs]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      sliceDescsBytes_cons, sliceDescsBytes_nil, List.append_nil, List.length_cons,
      List.length_nil]
    have hL : ∀ w : BitVec 64, (AsmCore.leBytes64 w).length = 8 := fun w => by simp [AsmCore.leBytes64]
    rw [ptsTo_append (by simp [hL]), ptsTo_append (by simp [hL]), ptsTo_append (by simp [hL])]
    simp only [List.length_append, hL, BitVec.add_assoc, BitVec.reduceAdd, ptsToU64,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, sepConj_assoc]
  rw [hStrOpen]
  v5_unpack
  rename_i hStrProps
  -- Split stack uninit regions for B43 (440:32) and B44 (64:8, 72:8, 80:8, 88:8)
  v5_split_uninit (ab 0 + 64#64) into [8, 8]
  v5_split_uninit (ab 0 + 80#64) into [8, 8]
  v5_split_uninit (ab 0 + 440#64) into [32, 312]
  have hCmdLen : BitVec.ofNat 64 cmdRecvBytes.length = 4#64 := by decide
  have hCmdBytes : cmdRecvBytes = AsmCore.leBytes32 0x76636572#32 := by decide
  rw [hCmdLen, hCmdBytes]
  -- Step B39 → B40 → B41 → B42 → B43 (up to call 6 `address`)
  dsimp only [mainBlk]
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  -- B40: len == 4 → B41
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  -- B41: "recv" ≠ "send" → B42
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  -- B42: "recv" == "recv" → B43
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  -- B43: loads p1, peerLen from strPtr + 16, +24, calls sym 6 (cliAddressSpec) at ab 0 + 440#64
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  have hCall6 : (bug16MainExt m runPhys runSlots runStack
      rName rDev tree dirtyTree coinsBs body prevOut prevErr).calls 6 7
      (gpr0Spec 7 3 (cliAddressSpec m (ab 0 + 440#64) p1 .discarded (bytesOfString peerAddrText) pa sa)) :=
    ⟨ab 0 + 440#64, p1, .discarded, bytesOfString peerAddrText, pa, sa, rfl⟩
  have hAddrPhysLe : LibsignalBinary.Proofs.Cli.ParseConcat2.optAllocPhysCost
      (LibsignalBinary.Proofs.Cli.MainExecDefs.cliAddressAllocLen (bytesOfString peerAddrText)) ≤ IO_STEP_PHYS :=
    LibsignalBinary.Proofs.Cli.MainExecParse7.optAllocPhysCost_le_io_step
      (Nat.le_trans (LibsignalBinary.Proofs.Cli.MainExecParse7.cliAddressAllocLen_le _) hpeer_le)
  have hAddrSlotsLe : LibsignalBinary.Proofs.Cli.ParseConcat2.optAllocSlotsCost
      (LibsignalBinary.Proofs.Cli.MainExecDefs.cliAddressAllocLen (bytesOfString peerAddrText)) ≤ IO_STEP_SLOTS :=
    LibsignalBinary.Proofs.Cli.MainExecParse7.optAllocSlotsCost_le_io_step _
  prog_ext_call hCall6 with
    (Cst16Ro pl ∗
     ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
     ptsTo p0 .discarded (AsmCore.leBytes32 0x76636572#32) ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 72#64) 8 ∗
     ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsToUninit (ab 0 + 88#64) 8 ∗
     ptsToUninit (ab 0 + 96#64) 24 ∗
     ptsToUninit (ab 0 + 120#64) 56 ∗
     ptsToUninit (ab 0 + 472#64) 312 ∗
     ptsToU64 (ab 0 + 784#64) .full 4#64 ∗
     ptsToU64 (ab 0 + 792#64) .full strPtr ∗
     ptsToU64 (ab 0 + 800#64) .full 2#64 ∗
     ptsToUninit (ab 0 + 808#64) 296 ∗
     CoinsGlobalsOwn pl 1#64 0 ∗
     stdinStream (3#8 :: body) ∗
     CliHwStorageInv pl ∗
     fdCredit (FsState.maxOpenFds - 3) ∗
     stdoutStream prevOut ∗ stderrStream prevErr ∗
     fsTreeOwn .full tree ∗
     ptsToU64 strPtr .full p0 ∗
     ptsToU64 (strPtr + 8#64) .full 4#64 ∗
     ptsToU64 (strPtr + 16#64) .full p1 ∗
     ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 (bytesOfString peerAddrText).length) ∗
     ptsToUninit (strPtr + 32#64) 32 ∗
     m.Block strPtr 64 ∗
     MainCstrBufOwn m.Block cstrBufPtr pairs ∗ F)
  · dsimp only [gpr0Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, gprPre, cliAddressSpec, regsOfGpr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl,
       by unfold FILE_CAP at hpeer_le; omega,
       by bv_omega, hp1_bnd,
       by omega, by omega⟩ Entails.rfl))
    sep_perm
  · intro rv
    dsimp only [gpr0Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    cases rv with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, cliAddressSpec]
      rw [hparseAddr]
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliOptAddressOwn, CliAddressOwn,
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own]
      simp only [↓reduceIte]
      v5_unpack
      rename_i pad7 nc np hPad7 hVecOwn
      have hNcNe : BitVec.ofNat 64 nc + 1#64 ≠ 0#64 :=
        LibsignalBinary.Proofs.Cli.MainExecMain2a.ofNat_add_one_ne_zero (by omega)
      -- Combine ptsToU8 (ab 0 + 464) rDev ∗ ptsTo (ab 0 + 465) pad7 into ptsToU64 (ab 0 + 464) w48
      let w48 : BitVec 64 := AsmCore.word64OfBytesLE (rDev :: pad7) 0
      have hw48_bytes : AsmCore.leBytes64 w48 = rDev :: pad7 := by
        have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := rDev :: pad7) (off := 0) (by simp [hPad7.2])
        simpa [w48, AtomSep.Pure.readSlice, List.take_of_length_le (show (rDev :: pad7).length ≤ 8 by simp [hPad7.2])] using h
      have hw48_trunc : w48.truncate 8 = rDev := by
        have h0 := congrArg (fun l => l[0]?) hw48_bytes
        simp only [AsmCore.leBytes64, List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0
      have hDevJoin : (ptsToU8 (ab 0 + 464#64) .full rDev ∗ ptsTo (ab 0 + 465#64) .full pad7) =
          ptsToU64 (ab 0 + 464#64) .full w48 := by
        unfold ptsToU8 ptsToU64
        rw [hw48_bytes, show rDev :: pad7 = [rDev] ++ pad7 from rfl, ptsTo_append (by simp [hPad7.2])]
        simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU8 (ab 0 + 464#64) .full rDev ∗ ptsTo (ab 0 + 465#64) .full pad7) ∗ _) ?_
      rw [hDevJoin]
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      conv => rhs; rw [ite_eq_right (by simp [hNcNe])]
      -- B44: loads np (448), nLen (456), w48 (464); stores nc (88), nLen (64), w48 (72); br 78!
      prog_enter
      v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
      dsimp only [wpOps]; prog_term
      dsimp only [Val.encodeLE, Val.as64]
      rw [show (9223372036854775811#64 : BitVec 64) = speTagBaseWord + 3#64 by decide]
      -- Step B78 (all pure) → B79 (where Op.call gives ElimBupd!)
      prog_enter
      v5_ipm_do (repeat prog_pure)
      dsimp only [wpOps]; prog_term
      have hElim79 : AtomSep.IPM.ElimBupd
          (mainBlk onExit
            (bug16MainExt m runPhys runSlots runStack
              rName rDev tree dirtyTree coinsBs body prevOut prevErr)
            ab tp post 79
            [.int .w64 strPtr, .int .w64 np, .int .w64 2#64, .int .w64 (ab 0 + 1152#64),
             .int .w64 2#64, .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + 16#64),
             .int .w64 4#64, .int .w64 (speTagBaseWord + 3#64), .int .w64 0#64]) :=
        LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
      -- Forget ab 0 + 440, 448, 456, 464, 784, 792, 800 into uninit
      refine Entails.trans (by unfold ptsToU64; sep_perm : _ ⊢
        ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 nc) ∗
        ptsToU64 (ab 0 + 448#64) .full np ∗
        ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 rName.length) ∗
        ptsToU64 (ab 0 + 464#64) .full w48 ∗
        ptsToU64 (ab 0 + 784#64) .full 4#64 ∗
        ptsToU64 (ab 0 + 792#64) .full strPtr ∗
        ptsToU64 (ab 0 + 800#64) .full 2#64 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 448#64) .full np ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 rName.length) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 464#64) .full w48 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 792#64) .full strPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 800#64) .full 2#64 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
      refine bupd_elim_l ?_
      -- Merge 440..472 + 472:312 → 440:344 and 784..808 + 808:296 → 784:320
      have hM440 : (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8 ∗
          ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 8 ∗
          ptsToUninit (ab 0 + 472#64) 312) = ptsToUninit (ab 0 + 440#64) 344 := by
        rw [show (344 : Nat) = 8 + (8 + (8 + (8 + 312))) from rfl,
            ptsToUninit_add (by omega), ptsToUninit_add (by omega),
            ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hM784 : (ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
          ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 296) =
          ptsToUninit (ab 0 + 784#64) 320 := by
        rw [show (320 : Nat) = 8 + (8 + (8 + 296)) from rfl,
            ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      -- Re-pack MainStrVecOwn and CallHeapAt678
      have hCallHeap :
          (if nc = 0 then emp
           else ptsTo np .full rName ∗
             ptsToUninit (np + BitVec.ofNat 64 rName.length) (nc - rName.length) ∗
             m.Block np nc) ⊢
            CallHeapAt678 m.Block 2#64 np (speTagBaseWord + 3#64) (cstrBufPtr + 16#64)
              (BitVec.ofNat 64 rName.length) w48 (BitVec.ofNat 64 nc) (.recv rName rDev) := by
        dsimp only [CallHeapAt678, LibsignalBinary.Proofs.Cli.MainExecParse5.VecHeapOwn]
        refine Entails.trans ?_ (sepExists_intro _ nc)
        refine Entails.trans ?_ (sepExists_intro _ np)
        refine pure_sepConj_intro_left ⟨hw48_trunc, hVecOwn.2.2.1, rfl, by decide, rfl, rfl⟩ ?_
        refine pure_sepConj_intro_left ⟨hVecOwn.2.1, hVecOwn.2.2.1, hVecOwn.2.2.2.1, hVecOwn.2.2.2.2⟩ ?_
        exact Entails.rfl
      have hStrPack :
          (ptsToU64 strPtr .full p0 ∗
           ptsToU64 (strPtr + 8#64) .full 4#64 ∗
           ptsToU64 (strPtr + 16#64) .full p1 ∗
           ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 (bytesOfString peerAddrText).length) ∗
           ptsToUninit (strPtr + 32#64) 32 ∗
           m.Block strPtr 64) ⊢ MainStrVecOwn m.Block 4 strPtr pairs := by
        rw [hStrOpen, hCmdLen]
        exact pure_sepConj_intro_left hStrProps Entails.rfl
      let pa1 := pa - LibsignalBinary.Proofs.Cli.ParseConcat2.optAllocPhysCost
        (LibsignalBinary.Proofs.Cli.MainExecDefs.cliAddressAllocLen (bytesOfString peerAddrText))
      let sa1 := sa - LibsignalBinary.Proofs.Cli.ParseConcat2.optAllocSlotsCost
        (LibsignalBinary.Proofs.Cli.MainExecDefs.cliAddressAllocLen (bytesOfString peerAddrText))
      refine Entails.trans (by
        rw [← hM440, ← hM784]
        refine Entails.trans (by dsimp only [pa1, sa1]; unfold ptsToU64; sep_cancel)
          (sepConj_mono hCallHeap (sepConj_mono hStrPack Entails.rfl)) : _ ⊢
        CallHeapAt678 m.Block 2#64 np (speTagBaseWord + 3#64) (cstrBufPtr + 16#64)
          (BitVec.ofNat 64 rName.length) w48 (BitVec.ofNat 64 nc) (.recv rName rDev) ∗
        MainStrVecOwn m.Block 4 strPtr pairs ∗
        (Cst16Ro pl ∗
         ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
         ptsToUninit (ab 0 + 56#64) 8 ∗
         ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 rName.length) ∗
         ptsToU64 (ab 0 + 72#64) .full w48 ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗
         ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nc) ∗
         ptsToUninit (ab 0 + 96#64) 24 ∗
         ptsToUninit (ab 0 + 120#64) 56 ∗
         ptsToUninit (ab 0 + 440#64) 344 ∗
         ptsToUninit (ab 0 + 784#64) 320 ∗
         CoinsGlobalsOwn pl 1#64 0 ∗
         stdinStream (3#8 :: body) ∗
         CliHwStorageInv pl ∗
         fdCredit (FsState.maxOpenFds - 3) ∗
         stdoutStream prevOut ∗ stderrStream prevErr ∗
         fsTreeOwn .full tree ∗
         MainCstrBufOwn m.Block cstrBufPtr pairs ∗
         m.Heap pa1 sa1 ∗ F)) ?_
      refine Entails.trans (by sep_perm)
        (main_after_parse_b78 m runPhys runSlots runStack rName rDev tree dirtyTree
          coinsBs body prevOut prevErr ab tp cstrBufPtr strPtr np
          (BitVec.ofNat 64 rName.length) w48 (BitVec.ofNat 64 nc) pairs pa1 sa1 F post
          hab_al hab_bnd hCoinsPathBnd rfl hcoinsValid hcoinsCap hbody_le
          (by dsimp only [pa1]; omega) (by dsimp only [sa1]; omega) ?_)
      refine AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
        AtomSep.sepExists_elim fun cPtr => AtomSep.sepExists_elim fun stdinRem => ?_
      refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
      refine Entails.trans ?_ hPost
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine Entails.trans ?_ (sepExists_intro _ cPtr)
      refine Entails.trans ?_ (sepExists_intro _ stdinRem)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-! ## 5. Entry `B0 → B39` Argv Collection & Top-Level `cli_exec_main_recv_dirty_err_ok` -/

private theorem wpOps_undef_step {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {tp : BitVec 64}
    {ty : ProofLib.V4.Ty} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (h : ∀ v : Val, v.ty = ty →
      P ⊢ wpOps (progArch arm64V4Arch .erased bug16MainProg ext { tlsBase := tp } (fun o _ => onExit o))
            .erased ext { tlsBase := tp } ab (fun o _ => onExit o) rest (v :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased bug16MainProg ext { tlsBase := tp } (fun o _ => onExit o))
          .erased ext { tlsBase := tp } ab (fun o _ => onExit o) (.undef ty :: rest) env k := by
  change P ⊢ ∀ₛ v : Val, ⌜v.ty = ty⌝ -∗
    wpOps (progArch arm64V4Arch .erased bug16MainProg ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o) rest (v :: env) k
  exact AtomSep.sepForall_intro fun v =>
    AtomSep.sepImp_intro (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _))
      (pure_sepConj_elim_left fun hv => h v hv))

/-- Helper: step `B8 → B9 → B10 → B11 → B12 → B13 → B14 → B15 → B38 → B39`, validating both
`"recv"` and `peerAddrText` via `from_utf8`, allocating `Vec<&str>` (`cap = 4`), packing
`MainCstrBufOwn` + `MainStrVecOwn`, and invoking `main_dispatch_recv_b39`. -/
private theorem main_parse_b8_to_b39 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (runPhys runSlots runStack : Nat)
    (peerAddrText : String) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (tree dirtyTree : FsTree) (coinsBs body prevOut prevErr : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tp cstrBufPtr p0 p1 : BitVec 64)
    (pa sa : Nat) (F : SepProp) (post : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hCstrNe : cstrBufPtr ≠ 0#64) (hCstrAl : cstrBufPtr.toNat % 16 = 0)
    (hCstrBnd : cstrBufPtr.toNat + 32 ≤ 2 ^ 64)
    (hp0_ne : p0 ≠ 0#64) (hp0_bnd : p0.toNat + cmdRecvBytes.length < 2 ^ 64)
    (hp1_ne : p1 ≠ 0#64) (hp1_bnd : p1.toNat + (bytesOfString peerAddrText).length < 2 ^ 64)
    (hcmd_utf8 : utf8Validate cmdRecvBytes = none)
    (hpeer_utf8 : utf8Validate (bytesOfString peerAddrText) = none)
    (hpeer_le : (bytesOfString peerAddrText).length ≤ FILE_CAP)
    (hparseAddr : parseCliAddress uuidTryParse (bytesOfString peerAddrText) = some (rName, rDev))
    (hcoinsValid : CoinsTreeValid tree (some coinsBs))
    (hcoinsCap : coinsBs.length ≤ FILE_CAP)
    (hbody_le : (3#8 :: body).length ≤ STDIN_CAP)
    (hpa : 2 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + runPhys ≤ pa)
    (hsa : 2 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + runSlots ≤ sa)
    (hPost : (∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
        ⌜pa - (2 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + runPhys) ≤ pa' ∧
          sa - (2 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + runSlots) ≤ sa'⌝ ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 16 ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗
        ptsToUninit (ab 0 + 96#64) 24 ∗
        ptsToUninit (ab 0 + 120#64) 56 ∗
        ptsToUninit (ab 0 + 440#64) 344 ∗
        ptsToUninit (ab 0 + 784#64) 320 ∗
        CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
        CliHwStorageInv pl ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream prevOut ∗ stderrStream prevErr ∗
        fsTreeOwn .full dirtyTree ∗ m.Heap pa' sa' ∗ F) ⊢ post [.int .w64 1#64]) :
    (Cst16Ro pl ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
      ptsTo p0 .discarded cmdRecvBytes ∗
      ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
      ptsTo cstrBufPtr .full (AsmCore.leBytes64 p0) ∗
      ptsTo (cstrBufPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
      ptsTo (cstrBufPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
      ptsTo (cstrBufPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
      m.Block cstrBufPtr 32 ∗
      ptsTo (ab 0) .full (AsmCore.leBytes64 0#64) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗
      ptsToUninit (ab 0 + 96#64) 24 ∗
      ptsToUninit (ab 0 + 120#64) 56 ∗
      ptsToUninit (ab 0 + 440#64) 24 ∗
      ptsToUninit (ab 0 + 464#64) 320 ∗
      ptsToUninit (ab 0 + 784#64) 8 ∗
      ptsToUninit (ab 0 + 792#64) 8 ∗
      ptsToUninit (ab 0 + 800#64) 8 ∗
      ptsToUninit (ab 0 + 808#64) 296 ∗
      CoinsGlobalsOwn pl 1#64 0 ∗
      stdinStream (3#8 :: body) ∗
      CliHwStorageInv pl ∗
      fdCredit (FsState.maxOpenFds - 3) ∗
      stdoutStream prevOut ∗ stderrStream prevErr ∗
      fsTreeOwn .full tree ∗
      m.Heap pa sa ∗ F) ⊢
      mainBlk onExit
        (bug16MainExt m runPhys runSlots runStack
          rName rDev tree dirtyTree coinsBs body prevOut prevErr)
        ab tp post 8
        [.int .w64 (cstrBufPtr + 32#64), .int .w64 2#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 cstrBufPtr, .int .w64 2#64] := by
  let ext := bug16MainExt m runPhys runSlots runStack
    rName rDev tree dirtyTree coinsBs body prevOut prevErr
  have hCmdLen : BitVec.ofNat 64 cmdRecvBytes.length = 4#64 := by decide
  have hAb440_ne : ab 0 + 440#64 ≠ 0#64 := by bv_omega
  have hAb440_al : (ab 0 + 440#64).toNat % 8 = 0 := by bv_omega
  have hAb440_bnd : (ab 0 + 440#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  -- Step B8 up to call 4 `from_utf8(p0, 4)`
  dsimp only [mainBlk]
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  have hCallUtf0 : ext.calls 4 5 (sretSpec 5 2 (fromUtf8Spec p0 (ab 0 + 440#64) .discarded cmdRecvBytes)) :=
    ⟨p0, ab 0 + 440#64, .discarded, cmdRecvBytes, rfl⟩
  prog_ext_call hCallUtf0 with
    (Cst16Ro pl ∗
     ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
     ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
     ptsTo cstrBufPtr .full (AsmCore.leBytes64 p0) ∗
     ptsTo (cstrBufPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
     ptsTo (cstrBufPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
     ptsTo (cstrBufPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
     m.Block cstrBufPtr 32 ∗
     ptsTo (ab 0) .full (AsmCore.leBytes64 0#64) ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
     ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗
     ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
     ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
     ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 296 ∗
     CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream (3#8 :: body) ∗
     CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
     stdoutStream prevOut ∗ stderrStream prevErr ∗
     fsTreeOwn .full tree ∗ m.Heap pa sa ∗ F)
  · dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPre,
      fromUtf8Spec, regsOfGpr, List.getD]
    refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, hCmdLen.symm, rfl, hp0_ne, by omega, hAb440_ne, hAb440_al, hAb440_bnd, by decide⟩ Entails.rfl))
  intro rvU0
  cases rvU0 with
  | cons _ _ =>
    dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux]
    exact pure_sepConj_elim_left False.elim
  | nil =>
    dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPost,
      fromUtf8Spec, regsOfGpr, List.getD]
    rw [hcmd_utf8]
    dsimp only [LibsignalBinary.Proofs.Runtime.Defs.FromUtf8ResultOwn]
    rw [hCmdLen]
    -- Step rest of B8 (tag 0 ≠ 1) → B9 (shim + alloc(64, 8) -> strPtr)
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    -- Call 1: no_alloc_shim()
    have hCallShim2 : ext.calls 1 2 (noAllocShimV4Spec 2) := rfl
    prog_ext_call hCallShim2 with
      (ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 448#64) .full p0 ∗
       ptsToU64 (ab 0 + 456#64) .full 4#64 ∗
       ptsTo p0 .discarded cmdRecvBytes ∗
       Cst16Ro pl ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
       ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
       ptsTo cstrBufPtr .full (AsmCore.leBytes64 p0) ∗
       ptsTo (cstrBufPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
       ptsTo (cstrBufPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
       ptsTo (cstrBufPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
       m.Block cstrBufPtr 32 ∗
       ptsTo (ab 0) .full (AsmCore.leBytes64 0#64) ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗
       ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
       ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
       ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 296 ∗
       CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream (3#8 :: body) ∗
       CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream prevOut ∗ stderrStream prevErr ∗
       fsTreeOwn .full tree ∗ m.Heap pa sa ∗ F)
    · dsimp only [noAllocShimV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono_right _ (by sep_perm))
    intro rvShim2
    cases rvShim2 with
    | cons _ _ =>
      dsimp only [noAllocShimV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim
    | nil =>
      dsimp only [noAllocShimV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      refine Entails.trans (sepConj_elim_right emp _) ?_
      v5_ipm_do (repeat prog_pure)
      -- Call 2: __rust_alloc(64, 8) -> strPtr
      have hCallAlloc2 : ext.calls 2 3 (allocV4Spec 3 m.Heap m.Block pa sa) := ⟨pa, sa, rfl⟩
      prog_ext_call hCallAlloc2 with
        (ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
         ptsToU64 (ab 0 + 448#64) .full p0 ∗
         ptsToU64 (ab 0 + 456#64) .full 4#64 ∗
         ptsTo p0 .discarded cmdRecvBytes ∗
         Cst16Ro pl ∗
         ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
         ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
         ptsTo cstrBufPtr .full (AsmCore.leBytes64 p0) ∗
         ptsTo (cstrBufPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
         ptsTo (cstrBufPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
         ptsTo (cstrBufPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
         m.Block cstrBufPtr 32 ∗
         ptsTo (ab 0) .full (AsmCore.leBytes64 0#64) ∗
         ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
         ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗
         ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
         ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
         ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 296 ∗
         CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream (3#8 :: body) ∗
         CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
         stdoutStream prevOut ∗ stderrStream prevErr ∗
         fsTreeOwn .full tree ∗ F)
      · dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
          ProofLib.Arm64.V4.Bridges.matchGprList]
        have h64_p : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 64 ≤ IO_STEP_PHYS :=
          LibsignalBinary.Proofs.Cli.IoDefs.mallocPhysCost_le_io_step (by unfold FILE_CAP; omega)
        have h64_s : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 64 ≤ IO_STEP_SLOTS :=
          LibsignalBinary.Proofs.Cli.IoDefs.mallocSlotsCost_le_io_step 64
        have h64_max : 64 ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
          Nat.le_trans (by unfold FILE_CAP; omega) LibsignalBinary.Proofs.Cli.IoDefs.file_cap_le_max_malloc_req
        refine Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl))
        rw [show (64#64).toNat = 64 by rfl, show (8#64).toNat = 8 by rfl]
        exact ⟨by omega, h64_max, by omega, by omega, by omega, by omega⟩
      intro rvAlloc2
      cases rvAlloc2 with
      | nil =>
        dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
          ProofLib.Arm64.V4.Bridges.matchGprList]
        exact pure_sepConj_elim_left False.elim
      | cons vStr rvA2 =>
        cases vStr with
        | int wS strPtr =>
          cases wS with
          | w64 =>
            cases rvA2 with
            | cons _ _ =>
              dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                ProofLib.Arm64.V4.Bridges.matchGprList]
              exact pure_sepConj_elim_left False.elim
            | nil =>
              dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                ProofLib.Arm64.V4.Bridges.matchGprList]
              rw [show (64#64).toNat = 64 by rfl]
              v5_unpack
              rename_i hStrProps
              obtain ⟨hStrNe, hStrAl, hStrVa, hStrBnd⟩ := hStrProps
              v5_split_uninit strPtr into [8, 8, 8, 8, 32]
              v5_ipm_do (repeat prog_pure)
              dsimp only [wpOps]; prog_term
              have hStrNeB : (strPtr == 0#64) = false := beq_false_of_ne hStrNe
              simp only [hStrNeB, Bool.false_eq_true, ↓reduceIte]
              -- Step B10 (`Op.undef`) → B11 → B12
              prog_enter
              refine wpOps_undef_step fun uB10 _ => ?_
              v5_ipm_do (repeat (first | prog_pure | prog_store))
              dsimp only [wpOps]; prog_term
              -- B11 → B12
              prog_enter
              v5_ipm_do (repeat prog_pure)
              dsimp only [wpOps]; prog_term
              -- At B12: forget ab 0 + 440..464 back to ptsToUninit (ab 0 + 440#64) 24 before from_utf8 #2
              have _ : ∀ args, AtomSep.IPM.ElimBupd (mainBlk onExit ext ab tp post 12 args) := fun _ =>
                LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
              refine Entails.trans (by sep_perm :
                _ ⊢ ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
                    ptsToU64 (ab 0 + 448#64) .full p0 ∗
                    ptsToU64 (ab 0 + 456#64) .full 4#64 ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 448#64) .full p0 ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 456#64) .full 4#64 ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
              refine bupd_elim_l ?_
              have hM24 : (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8 ∗
                  ptsToUninit (ab 0 + 456#64) 8) = ptsToUninit (ab 0 + 440#64) 24 := by
                rw [show (24 : Nat) = 8 + (8 + 8) from rfl,
                    ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              -- Step B12 up to call 4 `from_utf8(p1, peerLen)`
              prog_enter
              v5_ipm_do (repeat (first | prog_pure | prog_load))
              have hCallUtf1 : ext.calls 4 5
                  (sretSpec 5 2 (fromUtf8Spec p1 (ab 0 + 440#64) .discarded (bytesOfString peerAddrText))) :=
                ⟨p1, ab 0 + 440#64, .discarded, bytesOfString peerAddrText, rfl⟩
              prog_ext_call hCallUtf1 with
                (ptsTo strPtr .full (AsmCore.leBytes64 p0) ∗
                 ptsTo (strPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
                 ptsToUninit (strPtr + 16#64) 8 ∗ ptsToUninit (strPtr + 24#64) 8 ∗
                 ptsToUninit (strPtr + 32#64) 32 ∗ m.Block strPtr 64 ∗
                 m.Heap (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 64)
                   (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 64) ∗
                 ptsTo p0 .discarded cmdRecvBytes ∗
                 Cst16Ro pl ∗
                 ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
                 ptsTo cstrBufPtr .full (AsmCore.leBytes64 p0) ∗
                 ptsTo (cstrBufPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
                 ptsTo (cstrBufPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
                 ptsTo (cstrBufPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
                 m.Block cstrBufPtr 32 ∗
                 ptsTo (ab 0) .full (AsmCore.leBytes64 0#64) ∗
                 ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
                 ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗
                 ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
                 ptsTo (ab 0 + 784#64) .full (AsmCore.leBytes64 4#64) ∗
                 ptsTo (ab 0 + 792#64) .full (AsmCore.leBytes64 strPtr) ∗
                 ptsTo (ab 0 + 800#64) .full (AsmCore.leBytes64 1#64) ∗
                 ptsToUninit (ab 0 + 808#64) 296 ∗
                 CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream (3#8 :: body) ∗
                 CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
                 stdoutStream prevOut ∗ stderrStream prevErr ∗
                 fsTreeOwn .full tree ∗ F)
              · dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                  ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPre,
                  fromUtf8Spec, regsOfGpr, List.getD]
                refine Entails.trans (by rw [← hM24]; sep_perm)
                  (sepConj_mono_left _ (pure_sepConj_intro_left
                    ⟨rfl, rfl, rfl, hp1_ne, by omega, hAb440_ne, hAb440_al, hAb440_bnd, by dsimp [FILE_CAP] at hpeer_le; omega⟩
                    Entails.rfl))
              intro rvU1
              cases rvU1 with
              | cons _ _ =>
                dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                  ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux]
                exact pure_sepConj_elim_left False.elim
              | nil =>
                dsimp only [sretSpec, ProofLib.Arm64.V5.mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                  ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux, sretPost,
                  fromUtf8Spec, regsOfGpr, List.getD]
                rw [hpeer_utf8]
                dsimp only [LibsignalBinary.Proofs.Runtime.Defs.FromUtf8ResultOwn]
                -- Step rest of B12 (tag 0 ≠ 1) → B13 (cap 4 ≠ len 1) → B14 → B15 → B38 → B39
                v5_ipm_do (repeat (first | prog_pure | prog_load))
                dsimp only [wpOps]; prog_term
                rw [ite_eq_right (fun h => by exfalso; exact absurd h (by decide))]
                prog_enter
                v5_ipm_do (repeat (first | prog_pure | prog_load))
                dsimp only [wpOps]; prog_term
                prog_enter
                v5_ipm_do (repeat (first | prog_pure | prog_store))
                dsimp only [wpOps]; prog_term
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                prog_enter
                dsimp only [wpOps]; prog_term
                prog_enter
                v5_ipm_do (repeat (first | prog_pure | prog_load))
                dsimp only [wpOps]; prog_term
                -- At B39: forget ab 0 (0#64) and ab 0 + 440..464, pack MainCstrBufOwn & MainStrVecOwn
                have _ : ∀ args, AtomSep.IPM.ElimBupd (mainBlk onExit ext ab tp post 39 args) := fun _ =>
                  LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd rfl (by decide)
                refine Entails.trans (by sep_perm :
                  _ ⊢ ptsToU64 (ab 0) .full 0#64 ∗
                      ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
                      ptsToU64 (ab 0 + 448#64) .full p1 ∗
                      ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (bytesOfString peerAddrText).length) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
                refine bupd_elim_l ?_
                refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 440#64) .full 0#64 ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
                refine bupd_elim_l ?_
                refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 448#64) .full p1 ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
                refine bupd_elim_l ?_
                refine Entails.trans (by sep_perm :
                  _ ⊢ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (bytesOfString peerAddrText).length) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u64 _ _)) ?_
                refine bupd_elim_l ?_
                have hM344 : (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8 ∗
                    ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 320) =
                    ptsToUninit (ab 0 + 440#64) 344 := by
                  rw [show (344 : Nat) = 8 + (8 + (8 + 320)) from rfl,
                      ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                let pairs : List (BitVec 64 × List (BitVec 8)) :=
                  [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)]
                have hL8 : ∀ w : BitVec 64, (AsmCore.leBytes64 w).length = 8 := fun w => by simp [AsmCore.leBytes64]
                have hCstrPack :
                    (ptsTo cstrBufPtr .full (AsmCore.leBytes64 p0) ∗
                     ptsTo (cstrBufPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
                     ptsTo (cstrBufPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
                     ptsTo (cstrBufPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
                     m.Block cstrBufPtr 32) ⊢ MainCstrBufOwn m.Block cstrBufPtr pairs := by
                  unfold MainCstrBufOwn
                  dsimp only [pairs]
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                    sliceDescsBytes_cons, sliceDescsBytes_nil, List.append_nil,
                    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, hCmdLen]
                  rw [ptsTo_append (by simp [hL8]), ptsTo_append (by simp [hL8]), ptsTo_append (by simp [hL8])]
                  simp only [List.length_append, hL8, BitVec.add_assoc, sepConj_assoc]
                  exact pure_sepConj_intro_left ⟨hCstrNe, hCstrAl, hCstrBnd⟩ Entails.rfl
                have hStrPack :
                    (ptsTo strPtr .full (AsmCore.leBytes64 p0) ∗
                     ptsTo (strPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
                     ptsTo (strPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
                     ptsTo (strPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
                     ptsToUninit (strPtr + 32#64) 32 ∗
                     m.Block strPtr 64) ⊢ MainStrVecOwn m.Block 4 strPtr pairs := by
                  unfold MainStrVecOwn
                  dsimp only [pairs]
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                    sliceDescsBytes_cons, sliceDescsBytes_nil, List.append_nil,
                    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, hCmdLen]
                  rw [ptsTo_append (by simp [hL8]), ptsTo_append (by simp [hL8]), ptsTo_append (by simp [hL8])]
                  simp only [List.length_append, hL8, BitVec.add_assoc, sepConj_assoc]
                  exact pure_sepConj_intro_left ⟨by omega, by omega, by omega, hStrNe, hStrAl, hStrBnd⟩ Entails.rfl
                have h64_p : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 64 ≤ IO_STEP_PHYS :=
                  LibsignalBinary.Proofs.Cli.IoDefs.mallocPhysCost_le_io_step (by unfold FILE_CAP; omega)
                have h64_s : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 64 ≤ IO_STEP_SLOTS :=
                  LibsignalBinary.Proofs.Cli.IoDefs.mallocSlotsCost_le_io_step 64
                refine Entails.trans (by
                  sep_perm :
                  _ ⊢ (ptsTo cstrBufPtr .full (AsmCore.leBytes64 p0) ∗
                       ptsTo (cstrBufPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
                       ptsTo (cstrBufPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
                       ptsTo (cstrBufPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
                       m.Block cstrBufPtr 32) ∗
                      (ptsTo strPtr .full (AsmCore.leBytes64 p0) ∗
                       ptsTo (strPtr + 8#64) .full (AsmCore.leBytes64 4#64) ∗
                       ptsTo (strPtr + 16#64) .full (AsmCore.leBytes64 p1) ∗
                       ptsTo (strPtr + 24#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bytesOfString peerAddrText).length)) ∗
                       ptsToUninit (strPtr + 32#64) 32 ∗ m.Block strPtr 64) ∗ _) ?_
                refine Entails.trans (sepConj_mono hCstrPack (sepConj_mono hStrPack Entails.rfl)) ?_
                refine Entails.trans (by rw [← hM344]; unfold ptsToU64; sep_perm)
                  (main_dispatch_recv_b39 m runPhys runSlots runStack peerAddrText rName rDev
                    tree dirtyTree coinsBs body prevOut prevErr ab tp cstrBufPtr strPtr p0 p1
                    (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 64)
                    (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 64)
                    (ptsToUninit (ab 0) 8 ∗ F) post hab_al hab_bnd hCoinsPathBnd
                    (by omega) hpeer_le hparseAddr hcoinsValid hcoinsCap hbody_le
                    (by omega) (by omega) ?_)
                refine AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
                  AtomSep.sepExists_elim fun cPtr => AtomSep.sepExists_elim fun stdinRem => ?_
                refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
                refine Entails.trans ?_ hPost
                refine Entails.trans ?_ (sepExists_intro _ pa')
                refine Entails.trans ?_ (sepExists_intro _ sa')
                refine Entails.trans ?_ (sepExists_intro _ cPtr)
                refine Entails.trans ?_ (sepExists_intro _ stdinRem)
                exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
          | _ =>
            dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
              ProofLib.Arm64.V4.Bridges.matchGprList]
            exact pure_sepConj_elim_left False.elim
        | _ =>
          dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
            ProofLib.Arm64.V4.Bridges.matchGprList]
          exact pure_sepConj_elim_left False.elim

/-- Main theorem: `mainAtom` (`pl.atomAddr mainAtom.id`) satisfies `dirtyCliMainRecvSpec`
for `argv = [prog, "recv", peerAddrText]`, `stdin = 3#8 :: body`, `coins = some coinsBs`,
given any `dirtyRunRecvSpec` proof for `libsignal_cli::run`. -/
theorem cli_exec_main_recv_dirty_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (runPhys runSlots runStack : Nat)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (tree dirtyTree : FsTree)
    (coinsBs body prevOut prevErr : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (haddr : ∀ sretPtr strPtr dq bs pa sa,
      AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx (cliAddressSpec m sretPtr strPtr dq bs pa sa))
    (hrun : ∀ sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape pa sa,
      AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
        (dirtyRunRecvSpec m runPhys runSlots runStack
          sretPtr callPtr storesPtr inPtr nextPtr dqIn dqTape rName rDev
          tree dirtyTree body coinsBs prevOut prevErr pa sa)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (dirtyCliMainRecvSpec m runPhys runSlots runStack argv0Ptr peerAddrText pairs rName rDev
        tree dirtyTree coinsBs body prevOut prevErr physAvail slotsAvail) := by
  let ext := bug16MainExt m runPhys runSlots runStack
    rName rDev tree dirtyTree coinsBs body prevOut prevErr
  let abi := dirtyCliMainRecvSpec m runPhys runSlots runStack argv0Ptr peerAddrText pairs rName rDev
    tree dirtyTree coinsBs body prevOut prevErr physAvail slotsAvail
  have hLinked := bug16MainLinked m runPhys runSlots runStack
    rName rDev tree dirtyTree coinsBs body prevOut prevErr
    hpl hctx hMainCode hrt hm haddr hrun
  have hMainSym : ext.symAddr MAIN_ENTRY_SYM = pl.atomAddr mainAtom.id := by
    dsimp only [ext, bug16MainExt, mainSymAddr, MAIN_ENTRY_SYM]; rfl
  have hMainCc : ext.callConvs.lookup 0 = some cliMain_cc := by
    dsimp only [ext, bug16MainExt]; decide
  have hMainSig : callConvToCallSig? cliMain_cc (mainStackOf m runStack MAIN_ENTRY_SYM) .sysv =
      some (AtomSep.ABI.V2.CallSig.c 2 1 (mainStackOf m runStack MAIN_ENTRY_SYM) .sysv) := by
    dsimp only [cliMain_cc, callConvToCallSig?]; rfl
  have hV4 := abiCallOk_of_wpProgCall_ctx
    (tp := 0#64) (spec := gpr1Spec 0 2 abi)
    hLinked hMainCc hMainSig (by
      intro args
      -- Extract persistent Cst16Ro and coinsPathBytes from ctx
      have hCore := cliAllLoadedCtx_to_mainCore hctx
      have hCst := (rodata_cst16_all hCore).2
      have hCoins := LibsignalBinary.Proofs.Cli.MainExecMain1.rodata_extract (pl := pl)
        lanon_003f00a79e91920624d59726495b7b90_97Atom coinsPathBytes
        (Entails.trans hCore (by
          unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx
            LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtx
            LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart1
            LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainDataCtxPart2
          sep_cancel))
      have hCtxRo : ctx ⊢
          ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64⌝ ∗
          Cst16Ro pl ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes :=
        LibsignalBinary.Proofs.Cli.MainExecMain1.ctx_dup hCoins.1
          (LibsignalBinary.Proofs.Cli.MainExecMain1.ctx_dup hCst hCoins.2)
      refine Entails.trans (sepConj_mono_left _ hCtxRo) ?_
      refine Entails.trans (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hCoinsPathBnd => ?_
      -- Unpack gpr1Spec 0 2 abi precondition (matchGprList 2 args)
      dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
      cases args with
      | nil =>
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
      | cons v0 rest =>
        cases v0 with
        | int w0 a0 =>
          cases w0 with
          | w64 =>
            cases rest with
            | nil =>
              dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
              refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
            | cons v1 rest2 =>
              cases v1 with
              | int w1 a1 =>
                cases w1 with
                | w64 =>
                  cases rest2 with
                  | cons _ _ =>
                    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
                    refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
                  | nil =>
                    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPre, abi,
                      dirtyCliMainRecvSpec, regsOfGpr, List.getD]
                    v5_unpack
                    rename_i hPrePure
                    obtain ⟨ha0, ha1, hlen, hpbs, hasc, hfit, hargvBnd,
                      hcoinsValid, hparseAddr, hcoinsCap, hbody_le, hpa, hsa⟩ := hPrePure
                    have hlen2 : pairs.length = 2 := by
                      simpa [ValidCliArgv.rawArgs] using hlen
                    obtain ⟨⟨p0, s0⟩, ⟨p1, s1⟩, hpairsEq⟩ := pairs_eq_of_len2 hlen2
                    subst hpairsEq
                    have hs0 : s0 = cmdRecvBytes := by
                      have h := hpbs 0 (by simp) (by simp [ValidCliArgv.rawArgs])
                      simpa [ValidCliArgv.rawArgs, cmdRecvBytes, bytesOfString] using h
                    have hs1 : s1 = bytesOfString peerAddrText := by
                      have h := hpbs 1 (by simp) (by simp [ValidCliArgv.rawArgs])
                      simpa [ValidCliArgv.rawArgs] using h
                    subst hs0; subst hs1
                    have ha0_eq : a0 = 3#64 := by simpa using ha0
                    subst a0; subst a1
                    -- Extract printable ASCII / length bounds for cmdRecvBytes and peerAddrText
                    have hasc_peer : PrintableAsciiArg peerAddrText :=
                      hasc peerAddrText (by simp [ValidCliArgv.rawArgs])
                    have hpeer_ascii := printableAsciiArg_bytesOfString hasc_peer
                    have hpeer_utf8 : utf8Validate (bytesOfString peerAddrText) = none := hpeer_ascii.2.2.2.2
                    have hcmd_utf8 : utf8Validate cmdRecvBytes = none := by
                      apply utf8Validate_eq_none_of_ascii; decide
                    have hpeer_fit : (bytesOfString peerAddrText).length ≤ 16384 :=
                      (LibsignalBinary.Proofs.Cli.MainExecParse1.argvFitsInitialStack_count_and_len hfit).2
                        peerAddrText (by simp [ValidCliArgv.rawArgs])
                    have hpeer_le_file : (bytesOfString peerAddrText).length ≤ FILE_CAP := by
                      unfold FILE_CAP; omega
                    have hparseAddr' : parseCliAddress uuidTryParse (bytesOfString peerAddrText) = some (rName, rDev) := by
                      simpa [ValidCliArgv.addrBytes, ValidCliArgv.addrStr] using hparseAddr
                    -- Extract persistent cstr and slice ptsTo facts from CliArgvCstrsOwn
                    have hArgv0 : CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ⊢
                        ∃ₛ pad0 : List (BitVec 8),
                          ptsToU64 (argv0Ptr + 8#64) .discarded p0 ∗
                          VerifiedLibraries.MuslRust.cstrPaddedPtsTo p0 .discarded cmdRecvBytes pad0 := by
                      have h := cliArgvCstrsOwn_getElem (argvPtr := argv0Ptr + 8#64)
                        (pairs := [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)]) (k := 0)
                        (by simp) (by simpa using hargvBnd)
                      simpa [BitVec.add_assoc, LibsignalBinary.Proofs.Runtime.Defs.cstrPaddedPtsTo,
                        VerifiedLibraries.MuslRust.cstrPaddedPtsTo] using h
                    have hArgv1 : CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ⊢
                        ∃ₛ pad1 : List (BitVec 8),
                          ptsToU64 (argv0Ptr + 16#64) .discarded p1 ∗
                          VerifiedLibraries.MuslRust.cstrPaddedPtsTo p1 .discarded (bytesOfString peerAddrText) pad1 := by
                      have h := cliArgvCstrsOwn_getElem (argvPtr := argv0Ptr + 8#64)
                        (pairs := [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)]) (k := 1)
                        (by simp) (by simpa using hargvBnd)
                      simpa [BitVec.add_assoc, BitVec.reduceAdd,
                        LibsignalBinary.Proofs.Runtime.Defs.cstrPaddedPtsTo,
                        VerifiedLibraries.MuslRust.cstrPaddedPtsTo] using h
                    have hSlice0 : CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ⊢
                        ⌜p0 ≠ 0#64 ∧ 0#8 ∉ cmdRecvBytes ∧ p0.toNat + cmdRecvBytes.length < 2 ^ 64⌝ ∗
                        ptsTo p0 .discarded cmdRecvBytes := by
                      simpa using
                        cliArgvCstrsOwn_slice_ptsTo (argvPtr := argv0Ptr + 8#64)
                          (pairs := [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)]) (k := 0)
                          (by simp) (by simpa using hargvBnd)
                    have hSlice1 : CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ⊢
                        ⌜p1 ≠ 0#64 ∧ 0#8 ∉ bytesOfString peerAddrText ∧
                          p1.toNat + (bytesOfString peerAddrText).length < 2 ^ 64⌝ ∗
                        ptsTo p1 .discarded (bytesOfString peerAddrText) := by
                      simpa using
                        cliArgvCstrsOwn_slice_ptsTo (argvPtr := argv0Ptr + 8#64)
                          (pairs := [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)]) (k := 1)
                          (by simp) (by simpa using hargvBnd)
                    have hArgvAll := LibsignalBinary.Proofs.Cli.MainExecMain1.ctx_dup hArgv0
                      (LibsignalBinary.Proofs.Cli.MainExecMain1.ctx_dup hArgv1
                        (LibsignalBinary.Proofs.Cli.MainExecMain1.ctx_dup hSlice0 hSlice1))
                    refine Entails.trans (by sep_perm :
                      _ ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ hArgvAll) ?_
                    v5_unpack
                    rename_i pad0 pad1 hP0 hP1
                    obtain ⟨hp0_ne, hp0_nul, hp0_bnd⟩ := hP0
                    obtain ⟨hp1_ne, hp1_nul, hp1_bnd⟩ := hP1
                    -- Enter bug16MainProg at MAIN_ENTRY_SYM (`cliMain_l2`, entry block 0)
                    let mfMain : MidFn :=
                      { cc := 0
                        fn := cliMain_l2
                        abPred := FrameChunksAbLayout cliMain_hints.frameSize cliMain_hints.chunks }
                    refine ProofLib.Core.V5.wpProgCall_enter (A := arm64V4Arch) (lm := .erased)
                      (P := bug16MainProg) (sym := MAIN_ENTRY_SYM) (mf := mfMain)
                      (by simp [bug16MainProg, MidProg.add, MAIN_ENTRY_SYM, mfMain])
                      rfl (fun ab hAb => ?_)
                    -- Extract alignment of stack frame `ab 0` from FrameChunksAbLayout
                    have hab_al : (ab 0).toNat % 16 = 0 := by
                      rcases hAb with ⟨sp0, hsp0, rfl⟩
                      have hOff : ProofLib.Arm64.V4.frameChunksAb sp0 cliMain_hints.frameSize
                          cliMain_hints.chunks 0 = sp0 + (-1248#64) := by
                        dsimp only [ProofLib.Arm64.V4.frameChunksAb, cliMain_hints,
                          ProofLib.Arm64.V4.frameChunkAllocaOffAux, Option.getD]
                        rfl
                      have hToNat : (ProofLib.Arm64.V4.frameChunksAb sp0 cliMain_hints.frameSize
                          cliMain_hints.chunks 0).toNat = (sp0 + (-1248#64)).toNat :=
                        congrArg BitVec.toNat hOff
                      change (ProofLib.Arm64.V4.frameChunksAb sp0 cliMain_hints.frameSize
                          cliMain_hints.chunks 0).toNat % 16 = 0
                      rw [hToNat]; bv_omega
                    -- Unfold midAllocaRes & wpFnTerm into mainBlk at block 0
                    have hAllocEq : cliMain_l2.allocas = [{ size := 1152, align := 16 }] := by decide
                    have hEntryEq : cliMain_l2.entry = 0 := by decide
                    dsimp only [mfMain, ProofLib.V4.wpFnTerm]
                    rw [hAllocEq, hEntryEq, ha0_eq]
                    dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
                    set postRet : List Val → SepProp := fun rets =>
                      |==> ((⌜(ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1152 ∗ emp) ∗
                        (gpr1Spec 0 2 abi).post [.int .w64 3#64, .int .w64 argv0Ptr] rets)
                    change (_ ∗ (⌜(ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1152 ∗ emp)) ⊢
                      mainBlk onExit ext ab 0#64 postRet 0 [.int .w64 3#64, .int .w64 argv0Ptr]
                    rw [sepConj_emp]
                    v5_unpack
                    rename_i hab_bnd
                    -- Split stack frame `ab 0 : 1152` into exact regions needed across B0..B39
                    v5_split_uninit (ab 0) into [8, 48, 8, 16, 16, 24, 56, 264, 344, 320, 48]
                    v5_split_uninit (ab 0 + 440#64) into [24, 320]
                    v5_split_uninit (ab 0 + 784#64) into [8, 8, 8, 296]
                    -- Step B0 (ground arithmetic reduces to B3)
                    dsimp only [mainBlk]
                    prog_enter
                    v5_ipm_do (repeat (first | prog_pure | prog_store))
                    dsimp only [wpOps]; prog_term
                    have hB0_1 : ((3#64 : BitVec 64) <<< 32).sshiftRight 32 = 3#64 := by decide
                    have hB0_2 : (3#64 - BitVec.zeroExtend 64 (if (3#64 == 0#64) = true then 0#32 else 1#32)) = 2#64 := by decide
                    have hB0_3 : ((2#64 : BitVec 64) <<< 4) = 32#64 := by decide
                    simp only [hB0_1, hB0_2, hB0_3]
                    rw [ite_eq_right (fun h => by exfalso; exact absurd h (by decide))]
                    -- Step B3 → B4 (up to call 1 `no_alloc_shim`)
                    prog_enter
                    v5_ipm_do (repeat prog_pure)
                    dsimp only [wpOps]; prog_term
                    prog_enter
                    v5_ipm_do (repeat prog_pure)
                    -- Call 1: no_alloc_shim()
                    have hCallShim1 : ext.calls 1 2 (noAllocShimV4Spec 2) := rfl
                    prog_ext_call hCallShim1 with
                      (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                       ptsToU64 (argv0Ptr + 8#64) .discarded p0 ∗
                       VerifiedLibraries.MuslRust.cstrPaddedPtsTo p0 .discarded cmdRecvBytes pad0 ∗
                       ptsToU64 (argv0Ptr + 16#64) .discarded p1 ∗
                       VerifiedLibraries.MuslRust.cstrPaddedPtsTo p1 .discarded (bytesOfString peerAddrText) pad1 ∗
                       ptsTo p0 .discarded cmdRecvBytes ∗
                       ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
                       Cst16Ro pl ∗
                       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
                       CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ∗
                       CoinsGlobalsOwn pl 1#64 0 ∗
                       stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
                       fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
                       stdoutStream prevOut ∗ stderrStream prevErr ∗
                       m.Heap physAvail slotsAvail ∗
                       ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                       ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗
                       ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 56 ∗
                       ptsToUninit (ab 0 + 176#64) 264 ∗ ptsToUninit (ab 0 + 440#64) 24 ∗
                       ptsToUninit (ab 0 + 464#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 8 ∗
                       ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8 ∗
                       ptsToUninit (ab 0 + 808#64) 296 ∗ ptsToUninit (ab 0 + 1104#64) 48)
                    · dsimp only [noAllocShimV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                        ProofLib.Arm64.V4.Bridges.matchGprList]
                      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
                        (sepConj_mono_right _ (by sep_perm))
                    intro rvShim1
                    cases rvShim1 with
                    | cons _ _ =>
                      dsimp only [noAllocShimV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                        ProofLib.Arm64.V4.Bridges.matchGprList]
                      exact pure_sepConj_elim_left False.elim
                    | nil =>
                      dsimp only [noAllocShimV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                        ProofLib.Arm64.V4.Bridges.matchGprList]
                      refine Entails.trans (sepConj_elim_right emp _) ?_
                      v5_ipm_do (repeat prog_pure)
                      -- Call 2: __rust_alloc(32, 8) -> cstrBufPtr
                      have hCallAlloc1 : ext.calls 2 3 (allocV4Spec 3 m.Heap m.Block physAvail slotsAvail) :=
                        ⟨physAvail, slotsAvail, rfl⟩
                      prog_ext_call hCallAlloc1 with
                        (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                         ptsToU64 (argv0Ptr + 8#64) .discarded p0 ∗
                         VerifiedLibraries.MuslRust.cstrPaddedPtsTo p0 .discarded cmdRecvBytes pad0 ∗
                         ptsToU64 (argv0Ptr + 16#64) .discarded p1 ∗
                         VerifiedLibraries.MuslRust.cstrPaddedPtsTo p1 .discarded (bytesOfString peerAddrText) pad1 ∗
                         ptsTo p0 .discarded cmdRecvBytes ∗
                         ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
                         Cst16Ro pl ∗
                         ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
                         CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ∗
                         CoinsGlobalsOwn pl 1#64 0 ∗
                         stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
                         fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
                         stdoutStream prevOut ∗ stderrStream prevErr ∗
                         ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                         ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗
                         ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 56 ∗
                         ptsToUninit (ab 0 + 176#64) 264 ∗ ptsToUninit (ab 0 + 440#64) 24 ∗
                         ptsToUninit (ab 0 + 464#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 8 ∗
                         ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8 ∗
                         ptsToUninit (ab 0 + 808#64) 296 ∗ ptsToUninit (ab 0 + 1104#64) 48)
                      · dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                          ProofLib.Arm64.V4.Bridges.matchGprList]
                        have h32_p : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32 ≤ IO_STEP_PHYS :=
                          LibsignalBinary.Proofs.Cli.IoDefs.mallocPhysCost_le_io_step (by unfold FILE_CAP; omega)
                        have h32_s : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32 ≤ IO_STEP_SLOTS :=
                          LibsignalBinary.Proofs.Cli.IoDefs.mallocSlotsCost_le_io_step 32
                        have h32_max : 32 ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
                          Nat.le_trans (by unfold FILE_CAP; omega) LibsignalBinary.Proofs.Cli.IoDefs.file_cap_le_max_malloc_req
                        refine Entails.trans (by sep_perm)
                          (sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl))
                        unfold dirtyCliMainPhys at hpa; unfold dirtyCliMainSlots at hsa
                        rw [show (32#64).toNat = 32 by rfl, show (8#64).toNat = 8 by rfl]
                        exact ⟨by omega, h32_max, by omega, by omega, by omega, by omega⟩
                      intro rvAlloc1
                      cases rvAlloc1 with
                      | nil =>
                        dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                          ProofLib.Arm64.V4.Bridges.matchGprList]
                        exact pure_sepConj_elim_left False.elim
                      | cons vCstr rvA1 =>
                        cases vCstr with
                        | int wC cstrBufPtr =>
                          cases wC with
                          | w64 =>
                            cases rvA1 with
                            | cons _ _ =>
                              dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                ProofLib.Arm64.V4.Bridges.matchGprList]
                              exact pure_sepConj_elim_left False.elim
                            | nil =>
                              dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                ProofLib.Arm64.V4.Bridges.matchGprList]
                              rw [show (32#64).toNat = 32 by rfl]
                              v5_unpack
                              rename_i hCstrProps
                              obtain ⟨hCstrNe, hCstrAl, hCstrVa, hCstrBnd⟩ := hCstrProps
                              -- Split cstrBufPtr : 32 into [8, 8, 8, 8]
                              v5_split_uninit cstrBufPtr into [8, 8, 8, 8]
                              v5_ipm_do (repeat prog_pure)
                              dsimp only [wpOps]; prog_term
                              have hCstrNeB : (cstrBufPtr == 0#64) = false := beq_false_of_ne hCstrNe
                              simp only [hCstrNeB, Bool.false_eq_true, ↓reduceIte]
                              -- Step B5 (`Op.undef`) → B6 → B7 (iter 0 up to call 3 `strlen(p0)`)
                              prog_enter
                              refine wpOps_undef_step fun uB5 _ => ?_
                              v5_ipm_do (repeat prog_pure)
                              dsimp only [wpOps]; prog_term
                              -- B6 → B7 (iter 0)
                              prog_enter
                              v5_ipm_do (repeat prog_pure)
                              dsimp only [wpOps]; prog_term
                              prog_enter
                              v5_ipm_do (repeat (first | prog_pure | prog_load))
                              -- Call 3 (iter 0): strlen(p0) -> 4#64
                              have hCallStrlen0 : ext.calls 3 4
                                  (gpr1Spec 4 1 (strlenPaddedSpec p0 .discarded cmdRecvBytes pad0)) :=
                                ⟨p0, .discarded, cmdRecvBytes, pad0, rfl⟩
                              prog_ext_call hCallStrlen0 with
                                (ptsToUninit cstrBufPtr 8 ∗ ptsToUninit (cstrBufPtr + 8#64) 8 ∗
                                 ptsToUninit (cstrBufPtr + 16#64) 8 ∗ ptsToUninit (cstrBufPtr + 24#64) 8 ∗
                                 m.Block cstrBufPtr 32 ∗
                                 m.Heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32)
                                   (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32) ∗
                                 ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                                 ptsToU64 (argv0Ptr + 8#64) .discarded p0 ∗
                                 ptsToU64 (argv0Ptr + 16#64) .discarded p1 ∗
                                 VerifiedLibraries.MuslRust.cstrPaddedPtsTo p1 .discarded (bytesOfString peerAddrText) pad1 ∗
                                 ptsTo p0 .discarded cmdRecvBytes ∗
                                 ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
                                 Cst16Ro pl ∗
                                 ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
                                 CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ∗
                                 CoinsGlobalsOwn pl 1#64 0 ∗
                                 stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
                                 fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
                                 stdoutStream prevOut ∗ stderrStream prevErr ∗
                                 ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                                 ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗
                                 ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 56 ∗
                                 ptsToUninit (ab 0 + 176#64) 264 ∗ ptsToUninit (ab 0 + 440#64) 24 ∗
                                 ptsToUninit (ab 0 + 464#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 8 ∗
                                 ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8 ∗
                                 ptsToUninit (ab 0 + 808#64) 296 ∗ ptsToUninit (ab 0 + 1104#64) 48)
                              · dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                  ProofLib.Arm64.V4.Bridges.matchGprList, gprPre,
                                  strlenPaddedSpec, regsOfGpr, List.getD]
                                refine Entails.trans (by sep_perm)
                                  (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                              intro rvS0
                              cases rvS0 with
                              | nil =>
                                dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                  ProofLib.Arm64.V4.Bridges.matchGprList]
                                exact pure_sepConj_elim_left False.elim
                              | cons vS0 rvS0' =>
                                cases vS0 with
                                | int wS0 len0 =>
                                  cases wS0 with
                                  | w64 =>
                                    cases rvS0' with
                                    | cons _ _ =>
                                      dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                        ProofLib.Arm64.V4.Bridges.matchGprList]
                                      exact pure_sepConj_elim_left False.elim
                                    | nil =>
                                      dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                        ProofLib.Arm64.V4.Bridges.matchGprList, gprPost1,
                                        strlenPaddedSpec, regsOfGpr, List.getD]
                                      v5_unpack
                                      rename_i hlen0
                                      subst hlen0
                                      have hCmd4 : BitVec.ofNat 64 cmdRecvBytes.length = 4#64 := by decide
                                      rw [hCmd4]
                                      v5_ipm_do (repeat (first | prog_pure | prog_store))
                                      dsimp only [wpOps]; prog_term
                                      -- B7 iter 1 up to call 3 `strlen(p1)`
                                      prog_enter
                                      v5_ipm_do (repeat (first | prog_pure | prog_load))
                                      have hCallStrlen1 : ext.calls 3 4
                                          (gpr1Spec 4 1 (strlenPaddedSpec p1 .discarded (bytesOfString peerAddrText) pad1)) :=
                                        ⟨p1, .discarded, bytesOfString peerAddrText, pad1, rfl⟩
                                      prog_ext_call hCallStrlen1 with
                                        (ptsTo cstrBufPtr .full (Val.encodeLE .w64 (.int .w64 p0)) ∗
                                         ptsTo (cstrBufPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 4#64)) ∗
                                         ptsToUninit (cstrBufPtr + 16#64) 8 ∗ ptsToUninit (cstrBufPtr + 24#64) 8 ∗
                                         m.Block cstrBufPtr 32 ∗
                                         m.Heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32)
                                           (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32) ∗
                                         ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                                         ptsToU64 (argv0Ptr + 8#64) .discarded p0 ∗
                                         VerifiedLibraries.MuslRust.cstrPaddedPtsTo p0 .discarded cmdRecvBytes pad0 ∗
                                         ptsToU64 (argv0Ptr + 16#64) .discarded p1 ∗
                                         ptsTo p0 .discarded cmdRecvBytes ∗
                                         ptsTo p1 .discarded (bytesOfString peerAddrText) ∗
                                         Cst16Ro pl ∗
                                         ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
                                         CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)] ∗
                                         CoinsGlobalsOwn pl 1#64 0 ∗
                                         stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
                                         fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗
                                         stdoutStream prevOut ∗ stderrStream prevErr ∗
                                         ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                                         ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗
                                         ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 56 ∗
                                         ptsToUninit (ab 0 + 176#64) 264 ∗ ptsToUninit (ab 0 + 440#64) 24 ∗
                                         ptsToUninit (ab 0 + 464#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 8 ∗
                                         ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8 ∗
                                         ptsToUninit (ab 0 + 808#64) 296 ∗ ptsToUninit (ab 0 + 1104#64) 48)
                                      · dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                          ProofLib.Arm64.V4.Bridges.matchGprList, gprPre,
                                          strlenPaddedSpec, regsOfGpr, List.getD]
                                        refine Entails.trans (by sep_perm)
                                          (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                                      intro rvS1
                                      cases rvS1 with
                                      | nil =>
                                        dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                          ProofLib.Arm64.V4.Bridges.matchGprList]
                                        exact pure_sepConj_elim_left False.elim
                                      | cons vS1 rvS1' =>
                                        cases vS1 with
                                        | int wS1 len1 =>
                                          cases wS1 with
                                          | w64 =>
                                            cases rvS1' with
                                            | cons _ _ =>
                                              dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                                ProofLib.Arm64.V4.Bridges.matchGprList]
                                              exact pure_sepConj_elim_left False.elim
                                            | nil =>
                                              dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                                ProofLib.Arm64.V4.Bridges.matchGprList, gprPost1,
                                                strlenPaddedSpec, regsOfGpr, List.getD]
                                              v5_unpack
                                              rename_i hlen1
                                              subst hlen1
                                              v5_ipm_do (repeat (first | prog_pure | prog_store))
                                              dsimp only [wpOps]; prog_term
                                              -- Drop unused persistent argv/cstr facts and delegate B8..B39 to main_parse_b8_to_b39
                                              have h32_p : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32 ≤ IO_STEP_PHYS :=
                                                LibsignalBinary.Proofs.Cli.IoDefs.mallocPhysCost_le_io_step (by unfold FILE_CAP; omega)
                                              have h32_s : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32 ≤ IO_STEP_SLOTS :=
                                                LibsignalBinary.Proofs.Cli.IoDefs.mallocSlotsCost_le_io_step 32
                                              unfold dirtyCliMainPhys at hpa; unfold dirtyCliMainSlots at hsa
                                              refine Entails.trans (by sep_perm :
                                                _ ⊢ (ptsToU64 (argv0Ptr + 8#64) .discarded p0 ∗
                                                     VerifiedLibraries.MuslRust.cstrPaddedPtsTo p0 .discarded cmdRecvBytes pad0 ∗
                                                     ptsToU64 (argv0Ptr + 16#64) .discarded p1 ∗
                                                     VerifiedLibraries.MuslRust.cstrPaddedPtsTo p1 .discarded (bytesOfString peerAddrText) pad1 ∗
                                                     CliArgvCstrsOwn (argv0Ptr + 8#64) [(p0, cmdRecvBytes), (p1, bytesOfString peerAddrText)]) ∗ _)
                                                (Entails.trans (sepConj_elim_right _ _) ?_)
                                              refine Entails.trans (by sep_perm)
                                                (main_parse_b8_to_b39 m runPhys runSlots runStack peerAddrText rName rDev
                                                  tree dirtyTree coinsBs body prevOut prevErr ab 0#64 cstrBufPtr p0 p1
                                                  (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32)
                                                  (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32)
                                                  (ptsToUninit (ab 0 + 8#64) 48 ∗
                                                   ptsToUninit (ab 0 + 176#64) 264 ∗
                                                   ptsToUninit (ab 0 + 1104#64) 48)
                                                  postRet hab_al hab_bnd hCoinsPathBnd
                                                  hCstrNe hCstrAl hCstrBnd hp0_ne hp0_bnd hp1_ne hp1_bnd
                                                  hcmd_utf8 hpeer_utf8 hpeer_le_file hparseAddr'
                                                  hcoinsValid hcoinsCap hbody_le
                                                  (by omega) (by omega) ?_)
                                              -- Reassemble full 1152-byte stack frame and discharge postRet [.int .w64 1#64]
                                              refine AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
                                                AtomSep.sepExists_elim fun cPtr => AtomSep.sepExists_elim fun stdinRem => ?_
                                              refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
                                              have hMerge1152 :
                                                  (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 48 ∗
                                                   ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
                                                   ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗
                                                   ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 176#64) 264 ∗
                                                   ptsToUninit (ab 0 + 440#64) 344 ∗ ptsToUninit (ab 0 + 784#64) 320 ∗
                                                   ptsToUninit (ab 0 + 1104#64) 48) = ptsToUninit (ab 0) 1152 := by
                                                rw [show (1152 : Nat) = 8 + (48 + (8 + (16 + (16 + (24 + (56 + (264 + (344 + (320 + 48))))))))) from rfl,
                                                    ptsToUninit_add (by omega), ptsToUninit_add (by omega),
                                                    ptsToUninit_add (by omega), ptsToUninit_add (by omega),
                                                    ptsToUninit_add (by omega), ptsToUninit_add (by omega),
                                                    ptsToUninit_add (by omega), ptsToUninit_add (by omega),
                                                    ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
                                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                              refine Entails.trans ?_ (AtomSep.bupd_intro _)
                                              dsimp only [postRet, gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                                ProofLib.Arm64.V4.Bridges.matchGprList, gprPost1, abi,
                                                dirtyCliMainRecvSpec, regsOfGpr, List.getD]
                                              rw [sepConj_emp]
                                              refine Entails.trans ?_
                                                (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd Entails.rfl))
                                              refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa'))
                                              refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa'))
                                              refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ cPtr))
                                              refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ stdinRem))
                                              refine Entails.trans ?_
                                                (sepConj_mono_right _ (pure_sepConj_intro_left
                                                  ⟨by unfold dirtyCliMainPhys; omega,
                                                   by unfold dirtyCliMainSlots; omega, rfl⟩ Entails.rfl))
                                              rw [← hMerge1152]
                                              sep_perm
                                          | _ =>
                                            dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                              ProofLib.Arm64.V4.Bridges.matchGprList]
                                            exact pure_sepConj_elim_left False.elim
                                        | _ =>
                                          dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                            ProofLib.Arm64.V4.Bridges.matchGprList]
                                          exact pure_sepConj_elim_left False.elim
                                  | _ =>
                                    dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                      ProofLib.Arm64.V4.Bridges.matchGprList]
                                    exact pure_sepConj_elim_left False.elim
                                | _ =>
                                  dsimp only [gpr1Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                                    ProofLib.Arm64.V4.Bridges.matchGprList]
                                  exact pure_sepConj_elim_left False.elim
                          | _ =>
                            dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                              ProofLib.Arm64.V4.Bridges.matchGprList]
                            exact pure_sepConj_elim_left False.elim
                        | _ =>
                          dsimp only [allocV4Spec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
                            ProofLib.Arm64.V4.Bridges.matchGprList]
                          exact pure_sepConj_elim_left False.elim
                | _ =>
                  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
                  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
              | _ =>
                dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
                refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
          | _ =>
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
        | _ =>
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim))
  rw [hMainSym] at hV4
  refine AbiCallOk.conseq ?_ ?_ ?_ hV4
  · unfold abi dirtyCliMainRecvSpec ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mainStackOf mainStackNeed
    dsimp only [cliMain_hints, MAIN_ENTRY_SYM, BEq.beq]
    simp only [decide_true, ↓reduceIte]
    omega
  · intro rb
    dsimp only [abi, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, gpr1Spec,
      ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.readCallConvArgs,
      cliMain_cc, gprPre, ProofLib.Arm64.V4.Bridges.matchGprList,
      dirtyCliMainRecvSpec, regsOfGpr, List.getD, MachineRegs.readGpr]
    exact Entails.rfl
  · intro rb rb'
    dsimp only [abi, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, gpr1Spec,
      ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.readCallConvArgs,
      ProofLib.Arm64.V4.readCallConvRets, cliMain_cc, gprPost1,
      ProofLib.Arm64.V4.Bridges.matchGprList, dirtyCliMainRecvSpec, regsOfGpr,
      List.getD, MachineRegs.readGpr]
    exact Entails.rfl

end BugInjection.Proofs.Computational.Bug16.MainRecvV5Exec
