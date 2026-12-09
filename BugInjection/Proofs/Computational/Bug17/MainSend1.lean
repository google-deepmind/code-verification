/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug17.Carve
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms

/-!
# Mutated `main` Prefix for `Synthetic/Bug17` (`Bug17.MainSend1`)

Verifies `bug17MainAtom + 0x000 .. +0x778` (`bl libsignal_cli::run`) on a 2-argument
`["send", peerAddr]` invocation with valid `stdin` (`≤ 1_000_000` B) and existing `"coins"` file
(`≤ FILE_CAP`). Produces `CliCallOwn (.send rName rDev)` at `spF + 0x88`, empty `StoresOwn {}` at
`spF + 0x320`, and `CoinsState bug17Pl .discarded cPtr coinsBs`, with zero `sorry` and no
dependency on the stripped ML-KEM code region `[0x29f000, 0x2d7000)`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug17.MainSend1

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded RODataAtomLoaded MachineRegs
  StackBelow Reaches ValidRelFilePath cStringOfBytes emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append regsOwn fdCredit fsEntries stdinStream
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepExists_intro pers_dup
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Defs (
  cstrPaddedPtsTo strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (
  nextGlobalAtom leftGlobalAtom CoinsGlobalsOwn CoinsState
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn CliCallVal CliCallOwn StoresState StoresOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainDataCtx CliMainDataCtxPart1 CliMainDataCtxPart2
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval cliRunSpec cliRunAtom)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf file_cap_le_max_malloc_req mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  reaches_inspect_regs reaches_bupd_focus reaches_extract_pure
  ptsTo_leBytes64_pair out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.Io (
  read_stdin_sym_ok readStdinSpec_frameX16 readStdinSpec_frameX30
  read_file_existing_sym_ok readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  addressAtom cliAddressSpec cliAddressSpec_frameX16 cliAddressSpec_frameX30
  cliAddressAllocLen coinsPathBytes cmdSendBytes dirHdrBytes empty_storesOwn_of_hdrs
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  CliArgvCstrsOwn cliArgvCstrsOwn_getElem cliArgvCstrsOwn_slice_ptsTo utf8Validate_eq_none_of_ascii
)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn cliAddressOwn_to_words cliAddressOwn_of_words
)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (rodata_extract)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (reaches_add_ro reaches_join_pair)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (
  MAX_SEND_PLAINTEXT reaches_perm ofNat_add_one_ne_zero rustVecU8Buf_leak_persist
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open BugInjection.Proofs.Computational.Bug17.Carve (
  bug17Pl bug17FullPlacement bug17MainAtom bug17PanicStrAtom bug17PanicLocAtom bug17CliSrcStrAtom
)
open LibsignalBinary.Generated.Cli (
  cst8Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom
  cst16_off80Atom cst16_off90Atom
  lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_97Atom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readStdinSpec_frameX16 readStdinSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Dependency Bundle, Stack Budget, & Relocation Address Equalities -/

/-- Hardware stack budget for mutated `Bug17` `main` (`1264` B frame + callees). -/
@[expose] def bug17MainStackNeed {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit bug17Pl) (runStack : Nat) : Nat :=
  1264 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + runStack

/-- Remaining stack below `spF = rb0.sp - 1264#64` inside mutated `Bug17` `main`. -/
@[expose] def bug17MainStackRem {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit bug17Pl) (runStack : Nat) : Nat :=
  16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + runStack

/-- Callee dependency bundle for `Bug17` `MainSend1`/`MainSend2` (no ML-KEM or clean `mainAtom`). -/
structure Bug17MainDeps (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit bug17Pl)
    (runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop)
    (runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (runPhys runSlots : Nat → Nat) (runStack : Nat)
    (abortEnv : SepProp) : Prop where
  codeMain : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl
  runtime : RuntimeSatisfiesModule bug17Pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx bug17Pl
  mallocCtx : ctx ⊢ m.Ctx
  memcpyCtx : ctx ⊢ CodeAtomLoaded memcpyAtom bug17Pl
  ioCtx : ctx ⊢ IoLoadedCtx bug17Pl
  mainDataCtx : ctx ⊢ CliMainDataCtx bug17Pl
  parseCtx : ctx ⊢ CliParseLoadedCtx bug17Pl
  panicStrRo : ctx ⊢ RODataAtomLoaded bug17PanicStrAtom bug17Pl
  panicLocRo : ctx ⊢ RODataAtomLoaded bug17PanicLocAtom bug17Pl
  cliSrcStrRo : ctx ⊢ RODataAtomLoaded bug17CliSrcStrAtom bug17Pl
  address_ok : ∀ sretPtr strPtr dq bs pa sa,
    AbiCallOk onExit (bug17Pl.atomAddr addressAtom.id) ctx
      (cliAddressSpec m sretPtr strPtr dq bs pa sa)
  run_ok : ∀ sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape ent c st inp tp pa sa,
    AbiCallOk onExit (bug17Pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m runDom runEval runPhys runSlots runStack abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape ent c st inp tp pa sa)

theorem spF_props_1264 {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit bug17Pl) (rstk : Nat) {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hbnd : bug17MainStackNeed m rstk ≤ sp.toNat) :
    (sp - 1264#64).toNat = sp.toNat - 1264 ∧
    (sp - 1264#64).toNat % 16 = 0 ∧
    16384 ≤ (sp - 1264#64).toNat ∧
    sp - 1264#64 ≠ 0#64 ∧
    (sp - 1264#64).toNat + 1168 < 2 ^ 64 := by
  dsimp only [bug17MainStackNeed] at hbnd
  have hle : (1264#64 : BitVec 64) ≤ sp := by
    rw [BitVec.le_def]; change 1264 ≤ sp.toNat; omega
  have hsub : (sp - 1264#64).toNat = sp.toNat - 1264 := by
    rw [BitVec.toNat_sub_of_le hle]; rfl
  refine ⟨hsub, by omega, by omega, ?_, by have := sp.isLt; omega⟩
  intro hz; have := congrArg BitVec.toNat hz; rw [hsub] at this; change _ = 0 at this; omega

theorem spF1264_off_props {spF : BitVec 64} (off len : Nat)
    (hal : spF.toNat % 16 = 0) (hge : 16384 ≤ spF.toNat) (hbnd : spF.toNat + 1168 < 2 ^ 64)
    (h8 : off % 8 = 0 := by decide) (hrng : off + len ≤ 1168 := by decide) :
    spF + BitVec.ofNat 64 off ≠ 0#64 ∧
    (spF + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hadd : (spF + BitVec.ofNat 64 off).toNat = spF.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by omega, by omega⟩
  intro hz; have := congrArg BitVec.toNat hz; rw [hadd] at this; change _ = 0 at this; omega

private theorem reaches_add_exists {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx Tail : SepProp} [SepPersistent ctx] {rb : MachineRegs} {α : Type} {F : α → SepProp}
    {post : BitVec 64 → SepProp} (h : ctx ⊢ ∃ₛ x : α, F x)
    (hcont : ∀ x, Reaches onExit pc (ctx ∗ regsOwn rb ∗ F x ∗ Tail) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ Tail) post := by
  refine Reaches.mono_pre (P' := ∃ₛ x : α, ctx ∗ regsOwn rb ∗ F x ∗ Tail) ?_
    (Reaches.exists_left hcont)
  refine Entails.trans (sepConj_mono_left _ (by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono Entails.rfl h)) ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  exact AtomSep.sepExists_mono fun _ => by sep_perm

private theorem bug17_veneer_none (off : Nat) :
    bug17Pl.veneerAt bug17MainAtom.id off = none := rfl

private theorem bug17_addr_address :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtomId =
      bug17Pl.atomAddr addressAtom.id := by decide

private theorem bug17_addr_coins97 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_97AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id := by decide

private theorem bug17_addr_next :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0AtomId =
      bug17Pl.atomAddr nextGlobalAtom.id := by decide

private theorem bug17_addr_left :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0AtomId =
      bug17Pl.atomAddr leftGlobalAtom.id := by decide

private theorem bug17_addr_cst40 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off40AtomId =
      bug17Pl.atomAddr cst16_off40Atom.id := by decide
private theorem bug17_addr_cst50 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off50AtomId =
      bug17Pl.atomAddr cst16_off50Atom.id := by decide
private theorem bug17_addr_cst60 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off60AtomId =
      bug17Pl.atomAddr cst16_off60Atom.id := by decide
private theorem bug17_addr_cst70 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off70AtomId =
      bug17Pl.atomAddr cst16_off70Atom.id := by decide
private theorem bug17_addr_cst80 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off80AtomId =
      bug17Pl.atomAddr cst16_off80Atom.id := by decide
private theorem bug17_addr_cst90 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off90AtomId =
      bug17Pl.atomAddr cst16_off90Atom.id := by decide
private theorem bug17_addr_l51 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_51AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id := by decide
private theorem bug17_addr_l46 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_46AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id := by decide
private theorem bug17_addr_l48 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_48AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id := by decide
private theorem bug17_addr_l49 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_49AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id := by decide
private theorem bug17_addr_l47 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_47AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id := by decide
private theorem bug17_addr_cst8 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst8AtomId =
      bug17Pl.atomAddr cst8Atom.id := by decide
private theorem bug17_addr_l53 :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_53AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id := by decide

private theorem step_bug17_ccmp_44 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl)
    (hcont : Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x48#64)
      (ctx ∗ regsOwn { rb with pstate :=
        (AtomSep.evalCondComparePure (bug17Pl.atomAddr bug17MainAtom.id + 0x44#64)
          .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate } ∗ R) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x44#64) (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := bug17Pl.atomAddr bug17MainAtom.id + 0x44#64
  have hw := Entails.trans hcode
    (AtomSep.ObjLink.codeAtomLoaded_word_noReloc (off := 0x44)
      (by atom_decide) (by atom_decide) (by atom_decide) (by atom_decide))
  have hpure : (ctx ∗ regsOwn rb ∗ R) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (AtomSep.sepConj_elim_left ctx _)
      (Entails.trans hw (AtomSep.sepConj_elim_left _ _))
  have hcode_at : ctx ⊢ AtomSep.codeAt pc (Arm64.leBytes32 0xfa480282#32) := by
    have h := Entails.trans hw (AtomSep.sepConj_elim_right _ _)
    rwa [show Arm64.word32OfBytesLE bug17MainAtom.bytes 0x44 = 0xfa480282#32 by atom_decide] at h
  refine Reaches.assert_pure hpure fun halign => ?_
  have hrb_eq :
      (AtomSep.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2 =
      { rb with pstate :=
        (AtomSep.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate } := by
    dsimp only [AtomSep.evalCondComparePure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.setPState]
    split <;> cases rb <;> rfl
  have hdec : Arm64.decode 0xfa480282#32 =
      some (.condCompareReg .W64 true (.gpr 20#5) (.gpr 8#5) 2#4 .EQ) := by decide
  have hpc_eq :
      (AtomSep.evalCondComparePure (bug17Pl.atomAddr bug17MainAtom.id + 0x44#64)
        .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).1 =
      bug17Pl.atomAddr bug17MainAtom.id + 0x48#64 := by
    dsimp only [AtomSep.evalCondComparePure]; split <;> (rw [BitVec.add_assoc]; rfl)
  refine Reaches.step_pure_in_ctx hcode_at halign hdec
    (by dsimp only [AtomSep.evalPureInstr?]) ?_
  dsimp only [pc] at hrb_eq
  rw [hpc_eq, hrb_eq]
  exact hcont

private theorem bug17_ccmp_44_pstate (pc : BitVec 64) (rb : MachineRegs)
    (hx20 : rb.x20 = 32#64) (hx8 : rb.x8 = 0x7ffffffffffffff8#64)
    (hpst : rb.pstate = AtomSep.subPState 0#64 0#64) :
    (AtomSep.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate =
      { n := true, z := false, c := false, v := false } := by
  dsimp only [AtomSep.evalCondComparePure, Arm64.ConditionHolds,
    AtomSep.applyOptPState, MachineRegs.setPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits]
  simp only [BitVec.toNat_ofNat]
  rw [hx20, hx8, hpst]
  have hz : (AtomSep.subPState 0#64 0#64).z = true := by decide
  have hres : (AtomSep.evalAddSubNoCarry RegWidth.W64 AddSubOp.SUBS 32#64 0x7ffffffffffffff8#64).2 =
      some { n := true, z := false, c := false, v := false } := by decide
  simp only [hz, ↓reduceIte, Bool.false_eq_true, hres]

/-! ## 2. Frame Split & `Stores::open()` Packing Helpers (`spF = rb0.sp - 1264#64`) -/

private theorem split_frame_1168 (spF : BitVec 64) :
    ptsToUninit spF 1168 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 64 ∗
        ptsToUninit (spF + 0x48#64) 8 ∗ ptsToUninit (spF + 0x50#64) 8 ∗
        ptsToUninit (spF + 0x58#64) 16 ∗ ptsToUninit (spF + 0x68#64) 8 ∗
        ptsToUninit (spF + 0x70#64) 24 ∗ ptsToUninit (spF + 0x88#64) 320 ∗
        ptsToUninit (spF + 0x1c8#64) 24 ∗ ptsToUninit (spF + 0x1e0#64) 8 ∗
        ptsToUninit (spF + 0x1e8#64) 312 ∗ ptsToUninit (spF + 0x320#64) 8 ∗
        ptsToUninit (spF + 0x328#64) 8 ∗ ptsToUninit (spF + 0x330#64) 8 ∗
        ptsToUninit (spF + 0x338#64) 296 ∗ ptsToUninit (spF + 0x460#64) 48) := by
  rw [AtomSep.ptsToUninit_add (addr := spF) (m := 8) (n := 1160) (by decide),
      AtomSep.ptsToUninit_add (addr := spF + 0x08#64) (m := 64) (n := 1096) (by decide),
      show (spF + 0x08#64) + BitVec.ofNat 64 64 = spF + 0x48#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x48#64) (m := 8) (n := 1088) (by decide),
      show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x50#64) (m := 8) (n := 1080) (by decide),
      show (spF + 0x50#64) + 8#64 = spF + 0x58#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x58#64) (m := 16) (n := 1064) (by decide),
      show (spF + 0x58#64) + 16#64 = spF + 0x68#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x68#64) (m := 8) (n := 1056) (by decide),
      show (spF + 0x68#64) + 8#64 = spF + 0x70#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x70#64) (m := 24) (n := 1032) (by decide),
      show (spF + 0x70#64) + 24#64 = spF + 0x88#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x88#64) (m := 320) (n := 712) (by decide),
      show (spF + 0x88#64) + 320#64 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 24) (n := 688) (by decide),
      show (spF + 0x1c8#64) + 24#64 = spF + 0x1e0#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x1e0#64) (m := 8) (n := 680) (by decide),
      show (spF + 0x1e0#64) + 8#64 = spF + 0x1e8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x1e8#64) (m := 312) (n := 368) (by decide),
      show (spF + 0x1e8#64) + 312#64 = spF + 0x320#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x320#64) (m := 8) (n := 360) (by decide),
      show (spF + 0x320#64) + 8#64 = spF + 0x328#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x328#64) (m := 8) (n := 352) (by decide),
      show (spF + 0x328#64) + 8#64 = spF + 0x330#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x330#64) (m := 8) (n := 344) (by decide),
      show (spF + 0x330#64) + 8#64 = spF + 0x338#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x338#64) (m := 296) (n := 48) (by decide),
      show (spF + 0x338#64) + 296#64 = spF + 0x460#64 by rw [BitVec.add_assoc]; rfl]

private theorem uninit40_8_8_8_16 (q : BitVec 64) :
    ptsToUninit q 40 =
      (ptsToUninit q 8 ∗ ptsToUninit (q + 8#64) 8 ∗
        ptsToUninit (q + 16#64) 8 ∗ ptsToUninit (q + 24#64) 16) := by
  rw [AtomSep.ptsToUninit_add (addr := q) (m := 8) (n := 32) (by decide),
      AtomSep.ptsToUninit_add (addr := q + 8#64) (m := 8) (n := 24) (by decide),
      show (q + 8#64) + 8#64 = q + 16#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 8) (n := 16) (by decide),
      show (q + 16#64) + 8#64 = q + 24#64 by rw [BitVec.add_assoc]; rfl]

private theorem uninit32_8x4 (q : BitVec 64) :
    ptsToUninit q 32 =
      (ptsToUninit q 8 ∗ ptsToUninit (q + 8#64) 8 ∗
        ptsToUninit (q + 16#64) 8 ∗ ptsToUninit (q + 24#64) 8) := by
  rw [AtomSep.ptsToUninit_add (addr := q) (m := 8) (n := 24) (by decide),
      AtomSep.ptsToUninit_add (addr := q + 8#64) (m := 8) (n := 16) (by decide),
      show (q + 8#64) + 8#64 = q + 16#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 8) (n := 8) (by decide),
      show (q + 16#64) + 8#64 = q + 24#64 by rw [BitVec.add_assoc]; rfl]

private theorem split_320_stores_320 (spF : BitVec 64) :
    ptsToUninit (spF + 0x320#64) 320 =
      (ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x328#64) 8 ∗
        ptsToUninit (spF + 0x330#64) 8 ∗ ptsToUninit (spF + 0x338#64) 8 ∗
        ptsToUninit (spF + 0x340#64) 8 ∗ ptsToUninit (spF + 0x348#64) 8 ∗
        ptsToUninit (spF + 0x350#64) 8 ∗ ptsToUninit (spF + 0x358#64) 8 ∗
        ptsToUninit (spF + 0x360#64) 8 ∗ ptsToUninit (spF + 0x368#64) 16 ∗
        ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x388#64) 8 ∗ ptsToUninit (spF + 0x390#64) 16 ∗
        ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 8 ∗
        ptsToUninit (spF + 0x3b0#64) 8 ∗ ptsToUninit (spF + 0x3b8#64) 16 ∗
        ptsToUninit (spF + 0x3c8#64) 8 ∗ ptsToUninit (spF + 0x3d0#64) 8 ∗
        ptsToUninit (spF + 0x3d8#64) 8 ∗ ptsToUninit (spF + 0x3e0#64) 16 ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗
        ptsToUninit (spF + 0x400#64) 8 ∗ ptsToUninit (spF + 0x408#64) 16 ∗
        ptsToUninit (spF + 0x418#64) 8 ∗ ptsToUninit (spF + 0x420#64) 8 ∗
        ptsToUninit (spF + 0x428#64) 8 ∗ ptsToUninit (spF + 0x430#64) 16 ∗
        ptsToUninit (spF + 0x440#64) 8 ∗ ptsToUninit (spF + 0x448#64) 8 ∗
        ptsToUninit (spF + 0x450#64) 8 ∗ ptsToUninit (spF + 0x458#64) 8) := by
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x320#64) (m := 32) (n := 288) (by decide),
      show (spF + 0x320#64) + 32#64 = spF + 0x340#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x340#64) (m := 16) (n := 272) (by decide),
      AtomSep.ptsToUninit_add (addr := spF + 0x340#64) (m := 8) (n := 8) (by decide),
      show (spF + 0x340#64) + 8#64 = spF + 0x348#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x340#64) + 16#64 = spF + 0x350#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x350#64) (m := 40) (n := 232) (by decide),
      show (spF + 0x350#64) + 40#64 = spF + 0x378#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x378#64) (m := 40) (n := 192) (by decide),
      show (spF + 0x378#64) + 40#64 = spF + 0x3a0#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x3a0#64) (m := 40) (n := 152) (by decide),
      show (spF + 0x3a0#64) + 40#64 = spF + 0x3c8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x3c8#64) (m := 40) (n := 112) (by decide),
      show (spF + 0x3c8#64) + 40#64 = spF + 0x3f0#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x3f0#64) (m := 40) (n := 72) (by decide),
      show (spF + 0x3f0#64) + 40#64 = spF + 0x418#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x418#64) (m := 40) (n := 32) (by decide),
      show (spF + 0x418#64) + 40#64 = spF + 0x440#64 by rw [BitVec.add_assoc]; rfl,
      uninit32_8x4 (spF + 0x320#64), uninit40_8_8_8_16 (spF + 0x350#64),
      uninit40_8_8_8_16 (spF + 0x378#64), uninit40_8_8_8_16 (spF + 0x3a0#64),
      uninit40_8_8_8_16 (spF + 0x3c8#64), uninit40_8_8_8_16 (spF + 0x3f0#64),
      uninit40_8_8_8_16 (spF + 0x418#64), uninit32_8x4 (spF + 0x440#64)]
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

private theorem join_dirHdr40 (p pp : BitVec 64) (plen : Nat) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 8#64) ∗
      ptsTo (p + 16#64) .full (leBytes64 0#64) ∗ ptsTo (p + 24#64) .full (leBytes64 pp) ∗
      ptsTo (p + 32#64) .full (leBytes64 (BitVec.ofNat 64 plen))) =
    ptsTo p .full (dirHdrBytes 0 8#64 0 pp plen) := by
  dsimp only [dirHdrBytes]
  rw [ptsTo_append (by change 32 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 24 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 16 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64).length = 16#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64).length = 24#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64 ++ leBytes64 pp).length = 32#64 from rfl]
  simp only [AtomSep.sepConj_assoc]

private theorem split_simd_cst16 (q : BitVec 64) (bs : List (BitVec 8)) (plen : Nat)
    (heq : leBytes128 (word128OfBytesLE bs 0) =
      leBytes64 (BitVec.ofNat 64 plen) ++ leBytes64 0#64 := by decide) :
    ptsTo q .full (leBytes128 (word128OfBytesLE bs 0)) =
      (ptsTo q .full (leBytes64 (BitVec.ofNat 64 plen)) ∗ ptsTo (q + 8#64) .full (leBytes64 0#64)) := by
  rw [heq, ← ptsToU64_pair_eq]; rfl

private theorem rodata_cst16 {ctx : SepProp} (atom : ObjDataAtom)
    (hctx : ctx ⊢ RODataAtomLoaded atom bug17Pl)
    (hal16 : Nat.max atom.align 1 = 16 := by decide)
    (hsz16 : atom.size = 16 := by decide)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    (ctx ⊢ ⌜(bug17Pl.atomAddr atom.id).toNat % 16 = 0 ∧
      (bug17Pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ ptsTo (bug17Pl.atomAddr atom.id) .discarded atom.bytes) := by
  refine ⟨Entails.trans hctx (Entails.trans (roDataAtomLoaded_bounds atom bug17Pl) ?_),
    Entails.trans hctx (roDataAtomLoaded_noRelocs hnorel hlen)⟩
  rw [hal16, hsz16]
  exact AtomSep.pure_elim fun ⟨ha, hb⟩ => AtomSep.pure_intro ⟨ha, by omega⟩

private theorem ctx_dup {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B := by
  conv => lhs; rw [pers_dup (P := ctx)]
  exact sepConj_mono hA hB

private theorem ctx_pure_and {ctx : SepProp} [SepPersistent ctx] {P Q : Prop}
    (hP : ctx ⊢ ⌜P⌝) (hQ : ctx ⊢ ⌜Q⌝) : ctx ⊢ ⌜P ∧ Q⌝ := by
  refine Entails.trans (ctx_dup hP hQ) ?_
  exact pure_sepConj_elim_left fun hp =>
    AtomSep.pure_elim fun hq => AtomSep.pure_intro ⟨hp, hq⟩

private abbrev Bug17Cst16Ro : SepProp :=
  ptsTo (bug17Pl.atomAddr cst16_off40Atom.id) .discarded cst16_off40Atom.bytes ∗
  ptsTo (bug17Pl.atomAddr cst16_off50Atom.id) .discarded cst16_off50Atom.bytes ∗
  ptsTo (bug17Pl.atomAddr cst16_off60Atom.id) .discarded cst16_off60Atom.bytes ∗
  ptsTo (bug17Pl.atomAddr cst16_off70Atom.id) .discarded cst16_off70Atom.bytes ∗
  ptsTo (bug17Pl.atomAddr cst16_off80Atom.id) .discarded cst16_off80Atom.bytes ∗
  ptsTo (bug17Pl.atomAddr cst16_off90Atom.id) .discarded cst16_off90Atom.bytes

private theorem pack_empty_stores_at_320 (block : BitVec 64 → Nat → SepProp)
    {spF : BitVec 64} (hst320 : (spF + 0x320#64).toNat + 320 ≤ 2 ^ 64) :
    (ptsTo (spF + 0x320#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x328#64) .full (leBytes64 8#64) ∗
      ptsTo (spF + 0x330#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x338#64) .full (leBytes64 1#64) ∗
      ptsTo (spF + 0x340#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x348#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x350#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x358#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x360#64) .full (leBytes64 (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id)) ∗
      ptsTo ((spF + 0x320#64) + 0x48#64) .full (leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0)) ∗
      ptsTo (spF + 0x378#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x380#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x388#64) .full (leBytes64 (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)) ∗
      ptsTo (spF + 0x390#64) .full (leBytes128 (word128OfBytesLE cst16_off50Atom.bytes 0)) ∗
      ptsTo (spF + 0x3a0#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x3a8#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x3b0#64) .full (leBytes64 (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)) ∗
      ptsTo ((spF + 0x320#64) + 0x98#64) .full (leBytes128 (word128OfBytesLE cst16_off60Atom.bytes 0)) ∗
      ptsTo (spF + 0x3c8#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x3d0#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x3d8#64) .full (leBytes64 (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)) ∗
      ptsTo (spF + 0x3e0#64) .full (leBytes128 (word128OfBytesLE cst16_off70Atom.bytes 0)) ∗
      ptsTo (spF + 0x3f0#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x3f8#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x400#64) .full (leBytes64 (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id)) ∗
      ptsTo ((spF + 0x320#64) + 0xe8#64) .full (leBytes128 (word128OfBytesLE cst16_off80Atom.bytes 0)) ∗
      ptsTo (spF + 0x418#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x420#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x428#64) .full (leBytes64 (bug17Pl.atomAddr cst8Atom.id)) ∗
      ptsTo (spF + 0x430#64) .full (leBytes128 (word128OfBytesLE cst16_off90Atom.bytes 0)) ∗
      ptsTo (spF + 0x440#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x448#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x450#64) .full (leBytes64 (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)) ∗
      ptsTo (spF + 0x458#64) .full (leBytes64 6#64)) ⊢
    StoresOwn bug17Pl block (spF + 0x320#64) .full {} := by
  have hd : ∀ (off p8 p16 p24 p32 pp : BitVec 64) (plen : Nat) (R : SepProp),
      (spF + off) + 8#64 = spF + p8 → (spF + off) + 16#64 = spF + p16 →
      (spF + off) + 24#64 = spF + p24 → (spF + off) + 32#64 = spF + p32 →
      (ptsTo (spF + off) .full (leBytes64 0#64) ∗ ptsTo (spF + p8) .full (leBytes64 8#64) ∗
        ptsTo (spF + p16) .full (leBytes64 0#64) ∗ ptsTo (spF + p24) .full (leBytes64 pp) ∗
        ptsTo (spF + p32) .full (leBytes64 (BitVec.ofNat 64 plen)) ∗ R) =
      (ptsTo (spF + off) .full (dirHdrBytes 0 8#64 0 pp plen) ∗ R) :=
    fun _ _ _ _ _ _ _ _ h8 h16 h24 h32 => by
      rw [← h8, ← h16, ← h24, ← h32, ← join_dirHdr40]; simp only [AtomSep.sepConj_assoc]
  rw [split_simd_cst16 ((spF + 0x320#64) + 0x48#64) cst16_off40Atom.bytes 10,
      split_simd_cst16 (spF + 0x390#64) cst16_off50Atom.bytes 15,
      split_simd_cst16 ((spF + 0x320#64) + 0x98#64) cst16_off60Atom.bytes 23,
      split_simd_cst16 (spF + 0x3e0#64) cst16_off70Atom.bytes 26,
      split_simd_cst16 ((spF + 0x320#64) + 0xe8#64) cst16_off80Atom.bytes 17,
      split_simd_cst16 (spF + 0x430#64) cst16_off90Atom.bytes 8,
      show (spF + 0x320#64) + 0x48#64 = spF + 0x368#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x368#64) + 8#64 = spF + 0x370#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x390#64) + 8#64 = spF + 0x398#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x320#64) + 0x98#64 = spF + 0x3b8#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x3b8#64) + 8#64 = spF + 0x3c0#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x320#64) + 0xe8#64 = spF + 0x408#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x408#64) + 8#64 = spF + 0x410#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x430#64) + 8#64 = spF + 0x438#64 by rw [BitVec.add_assoc]; rfl]
  simp only [AtomSep.sepConj_assoc]
  rw [hd 0x320#64 0x328#64 0x330#64 0x338#64 0x340#64 _ 0 _
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x348#64 0x350#64 0x358#64 0x360#64 0x368#64 _ 10 _
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x370#64 0x378#64 0x380#64 0x388#64 0x390#64 _ 15 _
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x398#64 0x3a0#64 0x3a8#64 0x3b0#64 0x3b8#64 _ 23 _
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x3c0#64 0x3c8#64 0x3d0#64 0x3d8#64 0x3e0#64 _ 26 _
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x3e8#64 0x3f0#64 0x3f8#64 0x400#64 0x408#64 _ 17 _
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x410#64 0x418#64 0x420#64 0x428#64 0x430#64 _ 8 _
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      show spF + 0x440#64 = (spF + 0x438#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x448#64 = (spF + 0x438#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x450#64 = (spF + 0x438#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x458#64 = (spF + 0x438#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
      join_dirHdr40 (spF + 0x438#64)
        (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6,
      show spF + 0x348#64 = (spF + 0x320#64) + 40#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x370#64 = (spF + 0x320#64) + 80#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x398#64 = (spF + 0x320#64) + 120#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x3c0#64 = (spF + 0x320#64) + 160#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x3e8#64 = (spF + 0x320#64) + 200#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x410#64 = (spF + 0x320#64) + 240#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x438#64 = (spF + 0x320#64) + 280#64 by rw [BitVec.add_assoc]; rfl]
  exact empty_storesOwn_of_hdrs bug17Pl block hst320

private theorem pack_send_callOwn_at_88 (block : BitVec 64 → Nat → SepProp)
    {spF namePtr devWord wB0 wB8 : BitVec 64} {nameCap : Nat}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    (hcall56 : (spF + 0x88#64).toNat + 56 ≤ 2 ^ 64)
    (hdev : devWord.truncate 8 = rDev) :
    (ptsTo (spF + 0x88#64) .full (leBytes64 0x8000000000000002#64 ++ leBytes64 (BitVec.ofNat 64 nameCap)) ∗
      ptsTo (spF + 0x98#64) .full (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 rName.length)) ∗
      ptsTo (spF + 0xa8#64) .full (leBytes64 devWord ++ leBytes64 wB0) ∗
      ptsTo (spF + 0xb8#64) .full (leBytes64 wB8) ∗
      VecHeapOwn block nameCap namePtr rName) ⊢
    CliCallOwn block (spF + 0x88#64) .full (.send rName rDev) := by
  have haddr32 : (spF + 0x90#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [← ptsToU64_pair_eq (spF + 0x88#64), ← ptsToU64_pair_eq (spF + 0x98#64),
      ← ptsToU64_pair_eq (spF + 0xa8#64)]
  rw [show (spF + 0x88#64) + 8#64 = spF + 0x90#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0xa8#64) + 8#64 = spF + 0xb0#64 by rw [BitVec.add_assoc]; rfl]
  have htail : (ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsTo (spF + 0xb8#64) .full (leBytes64 wB8)) =
      ptsTo ((spF + 0x88#64) + 40#64) .full (leBytes64 wB0 ++ leBytes64 wB8) := by
    have h1 : (spF + 0x88#64) + 40#64 = spF + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
    have h2 : (spF + 0xb0#64) + 8#64 = spF + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1, ← ptsToU64_pair_eq (spF + 0xb0#64), h2]; rfl
  have haddr_pack :
      (ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 nameCap) ∗
        ptsToU64 (spF + 0x98#64) .full namePtr ∗
        ptsToU64 (spF + 0xa0#64) .full (BitVec.ofNat 64 rName.length) ∗
        ptsToU64 (spF + 0xa8#64) .full devWord ∗
        VecHeapOwn block nameCap namePtr rName) ⊢
      CliAddressOwn block ((spF + 0x88#64) + 8#64) .full rName rDev := by
    rw [show (spF + 0x88#64) + 8#64 = spF + 0x90#64 by rw [BitVec.add_assoc]; rfl]
    have h := cliAddressOwn_of_words block (ptr := spF + 0x90#64) (name := rName)
      (cap := nameCap) (bufPtr := namePtr) haddr32 hdev
    rwa [show (spF + 0x90#64) + 8#64 = spF + 0x98#64 by rw [BitVec.add_assoc]; rfl,
         show (spF + 0x90#64) + 16#64 = spF + 0xa0#64 by rw [BitVec.add_assoc]; rfl,
         show (spF + 0x90#64) + 24#64 = spF + 0xa8#64 by rw [BitVec.add_assoc]; rfl] at h
  unfold CliCallOwn
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 wB0 ++ leBytes64 wB8))
  refine pure_sepConj_intro_left ⟨hcall56, rfl⟩ ?_
  have htag : (speTagBaseWord + 2#64 : BitVec 64) = 0x8000000000000002#64 := by decide
  rw [htag]
  refine Entails.trans (Q := ptsToU64 (spF + 0x88#64) .full 0x8000000000000002#64 ∗
    (ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 nameCap) ∗
      ptsToU64 (spF + 0x98#64) .full namePtr ∗
      ptsToU64 (spF + 0xa0#64) .full (BitVec.ofNat 64 rName.length) ∗
      ptsToU64 (spF + 0xa8#64) .full devWord ∗ VecHeapOwn block nameCap namePtr rName) ∗
    (ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsTo (spF + 0xb8#64) .full (leBytes64 wB8)))
    (by sep_perm) ?_
  rw [htail]
  exact sepConj_mono Entails.rfl (sepConj_mono haddr_pack Entails.rfl)

/-! ## 3. Stage 1 (`+0x000 .. +0x540`): 2-Arg `["send", peerAddr]` Collection & Parse -/

set_option maxHeartbeats 1200000 in
private theorem bug17_main_collect_cstrs {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr sendPtr addrPtr : BitVec 64}
    {addrBs : List (BitVec 8)}
    {physAvail slotsAvail : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 3#64) (hx1 : rb0.x1 = argv0Ptr)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (hphys : IO_STEP_PHYS ≤ physAvail) (hslots : IO_STEP_SLOTS ≤ slotsAvail)
    (hk : ∀ (rbc0 : MachineRegs) (cstrBufPtr : BitVec 64) (pa1 sa1 : Nat),
      pa1 = physAvail - mallocPhysCost 32 → sa1 = slotsAvail - mallocSlotsCost 32 →
      cstrBufPtr ≠ 0#64 → cstrBufPtr.toNat % 8 = 0 → cstrBufPtr.toNat + 32 ≤ 2 ^ 64 →
      rbc0.sp = rb0.sp - 1264#64 → rbc0.x19 = cstrBufPtr →
      rbc0.x22 = cstrBufPtr + 32#64 → rbc0.x23 = 2#64 → rbc0.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0xc0#64)
        (ctx ∗ regsOwn rbc0 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo (rb0.sp - 1264#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x48#64) 8 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x50#64) 8 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x58#64) 16 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x68#64) 8 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1e0#64) 8 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1e8#64) 312 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x320#64) 8 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x328#64) 8 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x330#64) 8 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x338#64) 296 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
          ptsTo cstrBufPtr .full (leBytes64 sendPtr ++ leBytes64 (BitVec.ofNat 64 cmdSendBytes.length)) ∗
          ptsTo (cstrBufPtr + 16#64) .full (leBytes64 addrPtr ++ leBytes64 (BitVec.ofNat 64 addrBs.length)) ∗
          m.Heap pa1 sa1 ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m rstk) ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  have hcode := deps.codeMain
  have hven_68 := bug17_veneer_none 0x68
  have hven_78 := bug17_veneer_none 0x78
  have hven_ac := bug17_veneer_none 0xac
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hsp96_sub : (rb0.sp - 96#64) - 1168#64 = spF := by dsimp [spF]; bv_omega
  have hstk_split1 : bug17MainStackNeed m rstk = 96 + (1168 + bug17MainStackRem m rstk) := by
    dsimp [bug17MainStackNeed, bug17MainStackRem]; omega
  rw [hstk_split1]
  sym_stack_alloc 96
  sym_steps 7
  sym_stack_alloc 1168
  have hstk_rem_eq : 96 + (1168 + bug17MainStackRem m rstk) - 96 - 1168 =
      bug17MainStackRem m rstk := by omega
  rw [hstk_rem_eq, hsp96_sub, split_frame_1168 spF, hx0, hx1]
  sym_steps 3
  rw [hsp96_sub,
      show (3#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = 3#64 by decide]
  sym_steps 3
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 by decide]
  sym_steps 4
  have hubfm : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  rw [hubfm]
  simp only [decide_true, Bool.and_self, ↓reduceIte]
  refine step_bug17_ccmp_44 hcode ?_
  rw [bug17_ccmp_44_pstate _ _ rfl rfl rfl]
  sym_branch hbr_ls
  sym_branch hbr_empty
  sym_steps 2
  sym_call (deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx)
  sym_steps 3
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide]
  have halloc_stk : m.mallocStackNeed ≤ bug17MainStackRem m rstk := by
    dsimp [bug17MainStackRem]; omega
  have hmp32 : mallocPhysCost 32 ≤ IO_STEP_PHYS :=
    mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; decide)
  have hms32 : mallocSlotsCost 32 ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step 32
  have hal1_p : mallocPhysCost 32 ≤ physAvail := by omega
  have hal1_s : mallocSlotsCost 32 ≤ slotsAvail := by omega
  sym_call (deps.runtime.rust_alloc_ok m physAvail slotsAvail deps.runtimeCtx deps.mallocCtx)
  let cstrBufPtr := rb_ret.x0
  sym_open_inv as ⟨hcstr_nz, hcstr_al, _, hcstr_bnd⟩
  let pa1 := physAvail - mallocPhysCost 32
  let sa1 := slotsAvail - mallocSlotsCost 32
  sym_branch hbr_oom1
  · exact absurd (beq_iff_eq.mp hbr_oom1) hcstr_nz
  · sym_steps 4; sym_branch hbr_lo2; sym_steps 4
    have hu32 : ptsToUninit cstrBufPtr 32 =
        (ptsToUninit cstrBufPtr 16 ∗ ptsToUninit (cstrBufPtr + 16#64) 16) :=
      AtomSep.ptsToUninit_add (addr := cstrBufPtr) (m := 16) (n := 16) (by decide)
    rw [hu32]
    have hget0 := Entails.trans hctx_argv
      (cliArgvCstrsOwn_getElem (k := 0) (by simp) hargv_bnd)
    have hget1 := Entails.trans hctx_argv
      (cliArgvCstrsOwn_getElem (k := 1) (by simp) hargv_bnd)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
      Nat.mul_one, List.getElem_cons_succ] at hget0 hget1
    have hstk64 : 64 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
    -- `strlen` iter 0 (`"send"`)
    refine reaches_add_exists hget0 fun pad0 => ?_
    sym_steps 2
    have hto0 : (ctx ∗ ptsToU64 (argv0Ptr + 8#64) .discarded sendPtr ∗
        cstrPaddedPtsTo sendPtr .discarded cmdSendBytes pad0) ⊢ ctx :=
      sepConj_elim_left _ _
    have hcode0 : (ctx ∗ ptsToU64 (argv0Ptr + 8#64) .discarded sendPtr ∗
        cstrPaddedPtsTo sendPtr .discarded cmdSendBytes pad0) ⊢
        CodeAtomLoaded bug17MainAtom bug17Pl := Entails.trans hto0 hcode
    sym_call (AbiCallOk.mono_ctx hto0
      (deps.runtime.strlen_ok sendPtr .discarded cmdSendBytes pad0 deps.runtimeCtx))
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 cmdSendBytes.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hlen0 => ?_
    rw [hlen0]; sym_steps 3; sym_branch hbr_ne0
    -- `strlen` iter 1 (`addrBs`)
    refine reaches_add_exists hget1 fun pad1 => ?_
    sym_steps 2
    have hto1 : (ctx ∗ ptsToU64 ((argv0Ptr + 8#64) + 8#64) .discarded addrPtr ∗
        cstrPaddedPtsTo addrPtr .discarded addrBs pad1 ∗
        ptsToU64 (argv0Ptr + 8#64) .discarded sendPtr ∗
        cstrPaddedPtsTo sendPtr .discarded cmdSendBytes pad0) ⊢ ctx :=
      sepConj_elim_left _ _
    have hcode1 : (ctx ∗ ptsToU64 ((argv0Ptr + 8#64) + 8#64) .discarded addrPtr ∗
        cstrPaddedPtsTo addrPtr .discarded addrBs pad1 ∗
        ptsToU64 (argv0Ptr + 8#64) .discarded sendPtr ∗
        cstrPaddedPtsTo sendPtr .discarded cmdSendBytes pad0) ⊢
        CodeAtomLoaded bug17MainAtom bug17Pl := Entails.trans hto1 hcode
    sym_call (AbiCallOk.mono_ctx hto1
      (deps.runtime.strlen_ok addrPtr .discarded addrBs pad1 deps.runtimeCtx))
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 addrBs.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hlen1 => ?_
    rw [hlen1]; sym_steps 3; sym_branch hbr_ne1
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbc0 hrbc0 => ?_
    exact reaches_perm
      (hk rbc0 cstrBufPtr pa1 sa1 rfl rfl hcstr_nz (by dsimp [cstrBufPtr]; omega)
        (by dsimp [cstrBufPtr]; omega)
        (by rw [hrbc0]) (by rw [hrbc0]) (by rw [hrbc0])
        (by rw [hrbc0]) (by rw [hrbc0]))
      (by sep_cancel)

set_option maxHeartbeats 1600000 in
private theorem bug17_main_parse_utf8_addr {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rbc0 : MachineRegs} {argv0Ptr sendPtr addrPtr cstrBufPtr : BitVec 64}
    {addrBs rName : List (BitVec 8)} {rDev : BitVec 8}
    {pa1 sa1 : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (haddr_len : addrBs.length ≤ 16384)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (hphys : 2 * IO_STEP_PHYS ≤ pa1) (hslots : 2 * IO_STEP_SLOTS ≤ sa1)
    (hsp : rbc0.sp = rb0.sp - 1264#64) (h19 : rbc0.x19 = cstrBufPtr)
    (h22 : rbc0.x22 = cstrBufPtr + 32#64) (h23 : rbc0.x23 = 2#64) (h29 : rbc0.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb540 : MachineRegs) (nameCap pa' sa' : Nat) (namePtr devWord : BitVec 64),
      pa1 - 2 * IO_STEP_PHYS ≤ pa' → sa1 - 2 * IO_STEP_SLOTS ≤ sa' →
      nameCap < 2 ^ 63 → devWord.truncate 8 = rDev →
      rb540.sp = rb0.sp - 1264#64 → rb540.x20 = BitVec.ofNat 64 rName.length →
      rb540.x23 = 0#64 → rb540.x24 = BitVec.ofNat 64 nameCap →
      rb540.x26 = namePtr → rb540.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x540#64)
        (ctx ∗ regsOwn rb540 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo (rb0.sp - 1264#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x48#64) 8 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x50#64) .full (leBytes64 devWord) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x58#64) 16 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x320#64) 320 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
          VecHeapOwn m.Block nameCap namePtr rName ∗
          m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0xc0#64)
      (ctx ∗ regsOwn rbc0 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        ptsTo (rb0.sp - 1264#64) .full (leBytes64 0#64) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x48#64) 8 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x50#64) 8 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x58#64) 16 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x68#64) 8 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x1e0#64) 8 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x1e8#64) 312 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x320#64) 8 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x328#64) 8 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x330#64) 8 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x338#64) 296 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
        ptsTo cstrBufPtr .full (leBytes64 sendPtr ++ leBytes64 (BitVec.ofNat 64 cmdSendBytes.length)) ∗
        ptsTo (cstrBufPtr + 16#64) .full (leBytes64 addrPtr ++ leBytes64 (BitVec.ofNat 64 addrBs.length)) ∗
        m.Heap pa1 sa1 ∗ rest) post := by
  have hcode := deps.codeMain
  have hven_c8 := bug17_veneer_none 0xc8
  have hven_dc := bug17_veneer_none 0xdc
  have hven_e8 := bug17_veneer_none 0xe8
  have hven_12c := bug17_veneer_none 0x12c
  have hven_360 := bug17_veneer_none 0x360
  have hven_53c := bug17_veneer_none 0x53c
  let spF := rb0.sp - 1264#64
  change Reaches onExit _
    (ctx ∗ regsOwn rbc0 ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
      ptsTo spF .full (leBytes64 0#64) ∗
      ptsToUninit (spF + 0x08#64) 64 ∗ ptsToUninit (spF + 0x48#64) 8 ∗
      ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x58#64) 16 ∗
      ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x70#64) 24 ∗
      ptsToUninit (spF + 0x88#64) 320 ∗ ptsToUninit (spF + 0x1c8#64) 24 ∗
      ptsToUninit (spF + 0x1e0#64) 8 ∗ ptsToUninit (spF + 0x1e8#64) 312 ∗
      ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x328#64) 8 ∗
      ptsToUninit (spF + 0x330#64) 8 ∗ ptsToUninit (spF + 0x338#64) 296 ∗
      ptsToUninit (spF + 0x460#64) 48 ∗
      ptsTo cstrBufPtr .full (leBytes64 sendPtr ++ leBytes64 (BitVec.ofNat 64 cmdSendBytes.length)) ∗
      ptsTo (cstrBufPtr + 16#64) .full (leBytes64 addrPtr ++ leBytes64 (BitVec.ofNat 64 addrBs.length)) ∗
      m.Heap pa1 sa1 ∗ rest) post
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  let r_in : MachineRegs :=
    { rbc0 with sp := spF, x19 := cstrBufPtr, x22 := cstrBufPtr + 32#64, x23 := 2#64, x29 := rb0.sp - 96#64 }
  have hr_eq : rbc0 = r_in := by
    cases rbc0; dsimp only [r_in] at hsp h19 h22 h23 h29 ⊢; subst hsp h19 h22 h23 h29; rfl
  rw [show regsOwn rbc0 = regsOwn r_in from congrArg regsOwn hr_eq]; clear hr_eq
  have halloc_stk : m.mallocStackNeed ≤ bug17MainStackRem m rstk := by
    dsimp [bug17MainStackRem]; omega
  have hmp64 : mallocPhysCost 64 ≤ IO_STEP_PHYS :=
    mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; decide)
  have hms64 : mallocSlotsCost 64 ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step 64
  have hsl0 := Entails.trans hctx_argv
    (cliArgvCstrsOwn_slice_ptsTo (k := 0) (by simp) hargv_bnd)
  have hsl1 := Entails.trans hctx_argv
    (cliArgvCstrsOwn_slice_ptsTo (k := 1) (by simp) hargv_bnd)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsl0 hsl1
  have hsend_p : ctx ⊢ ⌜sendPtr ≠ 0#64 ∧ 0#8 ∉ cmdSendBytes ∧
      sendPtr.toNat + cmdSendBytes.length < 2 ^ 64⌝ :=
    Entails.trans hsl0 (AtomSep.sepConj_elim_left _ _)
  have hsend_ro : ctx ⊢ ptsTo sendPtr .discarded cmdSendBytes :=
    Entails.trans hsl0 (AtomSep.sepConj_elim_right _ _)
  have haddr_p : ctx ⊢ ⌜addrPtr ≠ 0#64 ∧ 0#8 ∉ addrBs ∧
      addrPtr.toNat + addrBs.length < 2 ^ 64⌝ :=
    Entails.trans hsl1 (AtomSep.sepConj_elim_left _ _)
  have haddr_ro : ctx ⊢ ptsTo addrPtr .discarded addrBs :=
    Entails.trans hsl1 (AtomSep.sepConj_elim_right _ _)
  refine reaches_add_ro hsend_p hsend_ro fun ⟨hsend_nz, _, hsend_bnd⟩ => ?_
  refine reaches_add_ro haddr_p haddr_ro fun ⟨haddr_nz, _, haddr_bnd⟩ => ?_
  have htoS : (ctx ∗ ptsTo addrPtr .discarded addrBs ∗ ptsTo sendPtr .discarded cmdSendBytes) ⊢ ctx :=
    sepConj_elim_left _ _
  have hcodeS : (ctx ∗ ptsTo addrPtr .discarded addrBs ∗ ptsTo sendPtr .discarded cmdSendBytes) ⊢
      CodeAtomLoaded bug17MainAtom bug17Pl := Entails.trans htoS hcode
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz
  change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 at h1c8_bnd
  have hutf8_send : utf8Validate cmdSendBytes = none :=
    utf8Validate_eq_none_of_ascii (by decide)
  sym_steps 2
  sym_call (AbiCallOk.mono_ctx htoS
    (deps.runtime.from_utf8_ok sendPtr (spF + 0x1c8#64) .discarded cmdSendBytes deps.runtimeCtx))
  rw [hutf8_send]; dsimp only [FromUtf8ResultOwn]
  have hp1d0 :
      (ptsToU64 (spF + 0x1c8#64 + 8#64) .full sendPtr ∗
        ptsToU64 (spF + 0x1c8#64 + 16#64) .full (BitVec.ofNat 64 cmdSendBytes.length)) =
      ptsTo (spF + 0x1d0#64) .full
        (leBytes64 sendPtr ++ leBytes64 (BitVec.ofNat 64 cmdSendBytes.length)) := by
    rw [show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 0x1c8#64) + 16#64 = (spF + 0x1d0#64) + 8#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        ← ptsTo_leBytes64_pair]
  rw [AtomSep.sepConj_assoc, hp1d0]; unfold ptsToU64 at *
  sym_steps 2; sym_branch hbr_u0; sym_steps 1
  have hfu0_uninit :
      (ptsTo (spF + 0x1c8#64) .full (leBytes64 0#64) ∗
        ptsTo (spF + 0x1d0#64) .full
          (leBytes64 sendPtr ++ leBytes64 (BitVec.ofNat 64 cmdSendBytes.length))) ⊢
      |==> ptsToUninit (spF + 0x1c8#64) 24 := by
    have h24 := out24_to_uninit (spF + 0x1c8#64) 0#64 sendPtr (BitVec.ofNat 64 cmdSendBytes.length)
    dsimp only [ptsToU64] at h24; rw [← hp1d0]; exact h24
  refine reaches_bupd_focus hfu0_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
  sym_call (AbiCallOk.mono_ctx htoS (deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx))
  sym_steps 2
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide]
  have hal2_p : mallocPhysCost 64 ≤ pa1 := by omega
  have hal2_s : mallocSlotsCost 64 ≤ sa1 := by omega
  sym_call (AbiCallOk.mono_ctx htoS
    (deps.runtime.rust_alloc_ok m pa1 sa1 deps.runtimeCtx deps.mallocCtx))
  let strBufPtr := rb_ret.x0
  sym_open_inv as ⟨hstr_nz, hstr_al, _, hstr_bnd⟩
  let pa2 := pa1 - mallocPhysCost 64
  let sa2 := sa1 - mallocSlotsCost 64
  sym_branch hbr_oom2
  · exact absurd (beq_iff_eq.mp hbr_oom2) hstr_nz
  · have hu64 : ptsToUninit strBufPtr 64 =
        (ptsToUninit strBufPtr 16 ∗ ptsToUninit (strBufPtr + 16#64) 16 ∗
          ptsToUninit (strBufPtr + 32#64) 32) := by
      rw [AtomSep.ptsToUninit_add (addr := strBufPtr) (m := 16) (n := 48) (by decide),
          AtomSep.ptsToUninit_add (addr := strBufPtr + 16#64) (m := 16) (n := 32) (by decide),
          show (strBufPtr + 16#64) + 16#64 = strBufPtr + 32#64 by rw [BitVec.add_assoc]; rfl]
    rw [hu64]
    sym_steps 8; sym_branch hbr_eq1; sym_steps 6
    -- `from_utf8` #2 (`addrBs`)
    sym_call (AbiCallOk.mono_ctx htoS
      (deps.runtime.from_utf8_ok addrPtr (spF + 0x1c8#64) .discarded addrBs deps.runtimeCtx))
    rw [hutf8_addr]; dsimp only [FromUtf8ResultOwn]
    have hp1d0_1 :
        (ptsToU64 (spF + 0x1c8#64 + 8#64) .full addrPtr ∗
          ptsToU64 (spF + 0x1c8#64 + 16#64) .full (BitVec.ofNat 64 addrBs.length)) =
        ptsTo (spF + 0x1d0#64) .full
          (leBytes64 addrPtr ++ leBytes64 (BitVec.ofNat 64 addrBs.length)) := by
      rw [show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
          show (spF + 0x1c8#64) + 16#64 = (spF + 0x1d0#64) + 8#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
          ← ptsTo_leBytes64_pair]
    have hu4_split : ptsTo (spF + 0x1c8#64) .full (leBytes64 0#64) =
        (ptsTo (spF + 0x1c8#64) .full (leBytes32 0#32) ∗
          ptsTo (spF + 0x1cc#64) .full (leBytes32 0#32)) := by
      have h := AtomSep.ptsTo_append (addr := spF + 0x1c8#64) (dq := .full)
        (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
      rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl,
          show (spF + 0x1c8#64) + 4#64 = spF + 0x1cc#64 by rw [BitVec.add_assoc]; rfl] at h
      exact h
    rw [AtomSep.sepConj_assoc, hp1d0_1]; unfold ptsToU64 at *
    rw [hu4_split]
    sym_steps 1; sym_branch hbr_u1
    sym_steps 3; sym_branch hbr_grow
    sym_steps 7
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) + 1#64 = 2#64 by decide,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 by decide]
    sym_branch hbr_loop
    sym_steps 3; sym_branch hbr_cmn25
    sym_steps 2; sym_branch hbr_ne2
    -- Match `"send"` (`4` B, `0x646e6573`)
    rw [ptsTo_leBytes64_pair strBufPtr sendPtr (BitVec.ofNat 64 cmdSendBytes.length)]
    unfold ptsToU64 at *
    sym_steps 2; sym_branch hbr_len4
    have hsend_w32 : cmdSendBytes = leBytes32 0x646e6573#32 := by decide
    sym_steps 5; sym_branch hbr_send
    -- `libsignal_cli::address(spF + 0x1c8, addrPtr, addrBs.length)`
    have hfu1_uninit :
        (ptsTo (spF + 0x1c8#64) .full (leBytes32 0#32) ∗
          ptsTo (spF + 0x1cc#64) .full (leBytes32 0#32) ∗
          ptsTo (spF + 0x1d0#64) .full
            (leBytes64 addrPtr ++ leBytes64 (BitVec.ofNat 64 addrBs.length)) ∗
          ptsToUninit (spF + 0x1e0#64) 8) ⊢
        |==> ptsToUninit (spF + 0x1c8#64) 32 := by
      rw [← AtomSep.sepConj_assoc, ← hu4_split,
          AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 24) (n := 8) (by decide),
          show (spF + 0x1c8#64) + 24#64 = spF + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
      have h24 := out24_to_uninit (spF + 0x1c8#64) 0#64 addrPtr (BitVec.ofNat 64 addrBs.length)
      dsimp only [ptsToU64] at h24; rw [← hp1d0_1]
      exact Entails.trans (by sep_perm)
        (Entails.trans (AtomSep.sepConj_mono_left _ h24) (AtomSep.bupd_frame_r _ _))
    refine reaches_bupd_focus hfu1_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
    sym_steps 2
    have haddr_stk : 1200 + m.mallocStackNeed ≤ bug17MainStackRem m rstk := by
      dsimp [bug17MainStackRem]; omega
    have haddr_alloc_le : cliAddressAllocLen addrBs ≤ addrBs.length := by
      unfold cliAddressAllocLen; rw [hparse_addr]
      unfold parseCliAddress at hparse_addr
      split at hparse_addr
      · cases hparse_addr
      · split at hparse_addr
        · cases hparse_addr
        · split at hparse_addr
          · cases hparse_addr
          · injection hparse_addr with hp; cases hp
            dsimp only; rw [List.length_take]; exact Nat.min_le_right _ _
    have hopt_p : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ IO_STEP_PHYS := by
      unfold optAllocPhysCost; split
      · exact Nat.zero_le _
      · exact mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega)
    have hopt_s : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ IO_STEP_SLOTS := by
      unfold optAllocSlotsCost; split
      · exact Nat.zero_le _
      · exact mallocSlotsCost_le_io_step _
    have haddr_p : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa2 := by
      dsimp [pa2]; omega
    have haddr_s : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa2 := by
      dsimp [sa2]; omega
    have h1c8_bnd32 : (spF + 0x1c8#64).toNat + 32 ≤ 2 ^ 64 :=
      (spF1264_off_props 0x1c8 32 hspF_al hspF_ge hspF_bnd).2.2
    have htoS' : (ctx ∗ ptsTo sendPtr .discarded cmdSendBytes ∗ ptsTo addrPtr .discarded addrBs) ⊢ ctx :=
      sepConj_elim_left _ _
    have hcodeS' : (ctx ∗ ptsTo sendPtr .discarded cmdSendBytes ∗ ptsTo addrPtr .discarded addrBs) ⊢
        CodeAtomLoaded bug17MainAtom bug17Pl := Entails.trans htoS' hcode
    have hcall_addr := AbiCallOk.mono_ctx htoS'
      (deps.address_ok (spF + 0x1c8#64) addrPtr .discarded addrBs pa2 sa2)
    rw [← bug17_addr_address] at hcall_addr
    sym_call hcall_addr
    rw [hparse_addr]; dsimp only [CliOptAddressOwn]
    refine reaches_ent1 (cliAddressOwn_to_words m.Block (spF + 0x1c8#64) rName rDev)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨nameCap, namePtr, devWord, _, hnc63, hdev_eq⟩
    have hp_addr_mid :
        (ptsToU64 (spF + 0x1c8#64 + 8#64) .full namePtr ∗
          ptsToU64 (spF + 0x1c8#64 + 16#64) .full (BitVec.ofNat 64 rName.length)) =
        ptsTo (spF + 0x1d0#64) .full
          (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 rName.length)) := by
      rw [show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
          show (spF + 0x1c8#64) + 16#64 = (spF + 0x1d0#64) + 8#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
          ← ptsTo_leBytes64_pair]
    rw [show (spF + 0x1c8#64) + 24#64 = spF + 0x1e0#64 by rw [BitVec.add_assoc]; rfl,
        ← AtomSep.sepConj_assoc (ptsToU64 (spF + 0x1c8#64 + 8#64) _ _), hp_addr_mid]
    unfold ptsToU64 at *
    sym_steps 2; sym_branch hbr_addr_none
    · exact absurd (beq_iff_eq.mp hbr_addr_none) (ofNat_add_one_ne_zero hnc63)
    · sym_steps 9; sym_branch hbr_x25_0
      -- Free `strBufPtr` (64 B) and re-merge `spF + 0x1c8` (344 B) & `spF + 0x320` (320 B)
      have hstr_uninit :
          (ptsTo strBufPtr .full (leBytes64 sendPtr) ∗
            ptsTo (strBufPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cmdSendBytes.length)) ∗
            ptsTo (strBufPtr + 16#64) .full
              (leBytes64 addrPtr ++ leBytes64 (BitVec.ofNat 64 addrBs.length)) ∗
            ptsToUninit (strBufPtr + 32#64) 32) ⊢ |==> ptsToUninit strBufPtr 64 := by
        rw [AtomSep.ptsToUninit_add (addr := strBufPtr) (m := 8) (n := 56) (by decide),
            AtomSep.ptsToUninit_add (addr := strBufPtr + 8#64) (m := 8) (n := 48) (by decide),
            show (strBufPtr + 8#64) + 8#64 = strBufPtr + 16#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := strBufPtr + 16#64) (m := 16) (n := 32) (by decide),
            show (strBufPtr + 16#64) + 16#64 = strBufPtr + 32#64 by rw [BitVec.add_assoc]; rfl]
        change _ ⊢ |==> (ptsToUninit _ (leBytes64 sendPtr).length ∗
          (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 cmdSendBytes.length)).length ∗
            (ptsToUninit _ (leBytes64 addrPtr ++ leBytes64 (BitVec.ofNat 64 addrBs.length)).length ∗
              ptsToUninit (strBufPtr + 32#64) 32)))
        sep_frame
      refine reaches_bupd_focus hstr_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
      sym_steps 3
      have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by
        dsimp [bug17MainStackRem]; omega
      let pa3 := pa2 - optAllocPhysCost (cliAddressAllocLen addrBs)
      let sa3 := sa2 - optAllocSlotsCost (cliAddressAllocLen addrBs)
      sym_call (AbiCallOk.mono_ctx htoS'
        (dealloc_no_refund_in_runtime_ctx m strBufPtr 64 pa3 sa3
          bug17FullPlacement.cliAll.storesDrop deps.runtimeCtx deps.mallocCtx))
      have h1c8_uninit :
          (ptsTo (spF + 0x1c8#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
            ptsTo (spF + 0x1d0#64) .full
              (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 rName.length)) ∗
            ptsTo (spF + 0x1e0#64) .full (leBytes64 devWord) ∗
            ptsToUninit (spF + 0x1e8#64) 312) ⊢ |==> ptsToUninit (spF + 0x1c8#64) 344 := by
        rw [AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 8) (n := 336) (by decide),
            show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x1d0#64) (m := 16) (n := 320) (by decide),
            show (spF + 0x1d0#64) + 16#64 = spF + 0x1e0#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x1e0#64) (m := 8) (n := 312) (by decide),
            show (spF + 0x1e0#64) + 8#64 = spF + 0x1e8#64 by rw [BitVec.add_assoc]; rfl]
        change _ ⊢ |==> (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 nameCap)).length ∗
          (ptsToUninit _ (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 rName.length)).length ∗
            (ptsToUninit _ (leBytes64 devWord).length ∗ ptsToUninit (spF + 0x1e8#64) 312)))
        sep_frame
      have h320_uninit :
          (ptsTo (spF + 0x320#64) .full (leBytes64 4#64) ∗
            ptsTo (spF + 0x328#64) .full (leBytes64 strBufPtr) ∗
            ptsTo (spF + 0x330#64) .full (leBytes64 2#64) ∗
            ptsToUninit (spF + 0x338#64) 296) ⊢ |==> ptsToUninit (spF + 0x320#64) 320 := by
        rw [AtomSep.ptsToUninit_add (addr := spF + 0x320#64) (m := 24) (n := 296) (by decide),
            show (spF + 0x320#64) + 24#64 = spF + 0x338#64 by rw [BitVec.add_assoc]; rfl]
        have h24 := out24_to_uninit (spF + 0x320#64) 4#64 strBufPtr 2#64
        dsimp only [ptsToU64] at h24
        rw [show (spF + 0x320#64) + 8#64 = spF + 0x328#64 by rw [BitVec.add_assoc]; rfl,
            show (spF + 0x320#64) + 16#64 = spF + 0x330#64 by rw [BitVec.add_assoc]; rfl] at h24
        exact Entails.trans (by sep_perm)
          (Entails.trans (AtomSep.sepConj_mono_left _ h24) (AtomSep.bupd_frame_r _ _))
      refine reaches_bupd_focus h1c8_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
      refine reaches_bupd_focus h320_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb540 hrb540 => ?_
      exact reaches_perm
        (hk rb540 nameCap pa3 sa3 namePtr devWord
          (by dsimp [pa3, pa2]; omega) (by dsimp [sa3, sa2]; omega)
          hnc63 hdev_eq (by rw [hrb540]) (by rw [hrb540]) (by rw [hrb540])
          (by rw [hrb540]) (by rw [hrb540]) (by rw [hrb540]))
        (by sep_cancel)

private theorem bug17_main_parse_send {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr sendPtr addrPtr : BitVec 64}
    {addrBs rName : List (BitVec 8)} {rDev : BitVec 8}
    {physAvail slotsAvail : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 3#64) (hx1 : rb0.x1 = argv0Ptr)
    (haddr_len : addrBs.length ≤ 16384)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (hphys : 3 * IO_STEP_PHYS ≤ physAvail) (hslots : 3 * IO_STEP_SLOTS ≤ slotsAvail)
    (hk : ∀ (rb540 : MachineRegs) (nameCap pa' sa' : Nat) (namePtr devWord : BitVec 64),
      physAvail - 3 * IO_STEP_PHYS ≤ pa' → slotsAvail - 3 * IO_STEP_SLOTS ≤ sa' →
      nameCap < 2 ^ 63 → devWord.truncate 8 = rDev →
      rb540.sp = rb0.sp - 1264#64 → rb540.x20 = BitVec.ofNat 64 rName.length →
      rb540.x23 = 0#64 → rb540.x24 = BitVec.ofNat 64 nameCap →
      rb540.x26 = namePtr → rb540.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x540#64)
        (ctx ∗ regsOwn rb540 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo (rb0.sp - 1264#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x48#64) 8 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x50#64) .full (leBytes64 devWord) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x58#64) 16 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x320#64) 320 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
          VecHeapOwn m.Block nameCap namePtr rName ∗
          m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m rstk) ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  have hmp32 : mallocPhysCost 32 ≤ IO_STEP_PHYS :=
    mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; decide)
  have hms32 : mallocSlotsCost 32 ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step 32
  refine bug17_main_collect_cstrs deps hsp0_al hsp0_bnd hx0 hx1 hargv_bnd hctx_argv
    (by omega) (by omega) fun rbc0 cstrBufPtr pa1 sa1 hpa1 hsa1 _ _ _ a0 a1 a2 a3 a4 => ?_
  refine bug17_main_parse_utf8_addr deps hsp0_al hsp0_bnd haddr_len hargv_bnd hutf8_addr hparse_addr
    hctx_argv (by omega) (by omega) a0 a1 a2 a3 a4
    fun rb540 nameCap pa' sa' namePtr devWord hpa' hsa' =>
      hk rb540 nameCap pa' sa' namePtr devWord (by omega) (by omega)

/-! ## 4. Stage 2 (`+0x540 .. +0x778`): `read_stdin`, `read_file("coins")`, & `Stores::open()` -/

private def Bug17StoresPartBUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x330#64) 8 ∗
  ptsToUninit (spF + 0x340#64) 8 ∗ ptsToUninit (spF + 0x348#64) 8 ∗
  ptsToUninit (spF + 0x350#64) 8 ∗ ptsToUninit (spF + 0x358#64) 8 ∗
  ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 8 ∗
  ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 8 ∗
  ptsToUninit (spF + 0x3c8#64) 8 ∗ ptsToUninit (spF + 0x3d0#64) 8 ∗
  ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗
  ptsToUninit (spF + 0x418#64) 8 ∗ ptsToUninit (spF + 0x420#64) 8 ∗
  ptsToUninit (spF + 0x428#64) 8 ∗ ptsToUninit (spF + 0x430#64) 16 ∗
  ptsToUninit (spF + 0x440#64) 8 ∗ ptsToUninit (spF + 0x448#64) 8 ∗
  ptsToUninit (spF + 0x450#64) 8 ∗ ptsToUninit (spF + 0x458#64) 8

set_option maxHeartbeats 3200000 in
private theorem bug17_main_open_stores_64c {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {inPtr namePtr devWord : BitVec 64}
    {inCap nameCap : Nat} {rName stdinBs : List (BitVec 8)} {rDev : BitVec 8}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hdev : devWord.truncate 8 = rDev)
    (hsp : rb.sp = rb0.sp - 1264#64) (h20 : rb.x20 = BitVec.ofNat 64 rName.length)
    (h24 : rb.x24 = BitVec.ofNat 64 nameCap) (h25 : rb.x25 = 0x8000000000000002#64)
    (h26 : rb.x26 = namePtr) (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ rb778 : MachineRegs,
      rb778.sp = rb0.sp - 1264#64 →
      rb778.x0 = (rb0.sp - 1264#64) + 0x1c8#64 →
      rb778.x1 = (rb0.sp - 1264#64) + 0x88#64 →
      rb778.x2 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x3 = inPtr →
      rb778.x4 = BitVec.ofNat 64 stdinBs.length →
      rb778.x20 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x22 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x23 = (rb0.sp - 1264#64) + 0x88#64 →
      rb778.x25 = 0x8000000000000002#64 →
      rb778.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x778#64)
        (ctx ∗ regsOwn rb778 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x50#64) .full (leBytes64 devWord) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x58#64) .full (leBytes64 inPtr) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
          CliCallOwn m.Block ((rb0.sp - 1264#64) + 0x88#64) .full (.send rName rDev) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0xc0#64) 264 ∗
          StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x320#64) .full {} ∗
          rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x64c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x50#64) .full (leBytes64 devWord) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x58#64) .full (leBytes64 inPtr) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x320#64) 320 ∗
        VecHeapOwn m.Block nameCap namePtr rName ∗
        rest) post := by
  let spF := rb0.sp - 1264#64
  change Reaches onExit _
    (ctx ∗ regsOwn rb ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
      ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 devWord) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 inPtr) ∗
      ptsTo (spF + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
      ptsToUninit (spF + 0x88#64) 320 ∗
      ptsToUninit (spF + 0x320#64) 320 ∗
      VecHeapOwn m.Block nameCap namePtr rName ∗
      rest) post
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  have hmd1 : ctx ⊢ CliMainDataCtxPart1 bug17Pl :=
    Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx; sep_cancel)
  have hc40 := rodata_cst16 cst16_off40Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc50 := rodata_cst16 cst16_off50Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc60 := rodata_cst16 cst16_off60Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc70 := rodata_cst16 cst16_off70Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc80 := rodata_cst16 cst16_off80Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc90 := rodata_cst16 cst16_off90Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hcp := ctx_pure_and hc40.1 (ctx_pure_and hc50.1 (ctx_pure_and hc60.1
    (ctx_pure_and hc70.1 (ctx_pure_and hc80.1 hc90.1))))
  have hcro : ctx ⊢ Bug17Cst16Ro :=
    ctx_dup hc40.2 (ctx_dup hc50.2 (ctx_dup hc60.2 (ctx_dup hc70.2 (ctx_dup hc80.2 hc90.2))))
  refine reaches_add_ro hcp hcro fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => ?_
  have h88_split : ptsToUninit (spF + 0x88#64) 320 =
      (ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 16 ∗
        ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
        ptsToUninit (spF + 0xc0#64) 264) := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x88#64) (m := 16) (n := 304) (by decide),
        show (spF + 0x88#64) + 16#64 = spF + 0x98#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x98#64) (m := 16) (n := 288) (by decide),
        show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0xa8#64) (m := 16) (n := 272) (by decide),
        show (spF + 0xa8#64) + 16#64 = spF + 0xb8#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0xb8#64) (m := 8) (n := 264) (by decide),
        show (spF + 0xb8#64) + 8#64 = spF + 0xc0#64 by rw [BitVec.add_assoc]; rfl]
  have hp50 : (ptsTo (spF + 0x50#64) .full (leBytes64 devWord) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 inPtr)) =
      ptsTo (spF + 0x50#64) .full (leBytes64 devWord ++ leBytes64 inPtr) := by
    rw [show spF + 0x58#64 = (spF + 0x50#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact ptsToU64_pair_eq (spF + 0x50#64) devWord inPtr
  rw [h88_split, split_320_stores_320 spF]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ Bug17Cst16Ro ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
      ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 devWord ++ leBytes64 inPtr) ∗
      ptsTo (spF + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
      ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 16 ∗
      ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
      ptsToUninit (spF + 0x328#64) 8 ∗ ptsToUninit (spF + 0x338#64) 8 ∗
      ptsToUninit (spF + 0x360#64) 8 ∗ ptsToUninit (spF + 0x368#64) 16 ∗
      ptsToUninit (spF + 0x388#64) 8 ∗ ptsToUninit (spF + 0x390#64) 16 ∗
      ptsToUninit (spF + 0x3b0#64) 8 ∗ ptsToUninit (spF + 0x3b8#64) 16 ∗
      ptsToUninit (spF + 0x3d8#64) 8 ∗ ptsToUninit (spF + 0x3e0#64) 16 ∗
      ptsToUninit (spF + 0x400#64) 8 ∗ ptsToUninit (spF + 0x408#64) 16 ∗
      Bug17StoresPartBUninit spF ∗
      VecHeapOwn m.Block nameCap namePtr rName ∗
      ptsToUninit (spF + 0xc0#64) 264 ∗ rest)
    (by unfold Bug17StoresPartBUninit; rw [← hp50]; sep_perm) ?_
  let rb_in : MachineRegs :=
    { rb with sp := spF, x20 := BitVec.ofNat 64 rName.length, x24 := BitVec.ofNat 64 nameCap,
              x25 := 0x8000000000000002#64, x26 := namePtr, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h20 h24 h25 h26 h29 ⊢; subst hsp h20 h24 h25 h26 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  dsimp only [Bug17Cst16Ro]
  rw [← bug17_addr_cst40, ← bug17_addr_cst50, ← bug17_addr_cst60,
      ← bug17_addr_cst70, ← bug17_addr_cst80, ← bug17_addr_cst90]
  sym_steps 45
  unfold Bug17StoresPartBUninit
  sym_steps 30
  have hcall56 : (spF + 0x88#64).toNat + 56 ≤ 2 ^ 64 :=
    (spF1264_off_props 0x88 56 hspF_al hspF_ge hspF_bnd).2.2
  have hst320 : (spF + 0x320#64).toNat + 320 ≤ 2 ^ 64 :=
    (spF1264_off_props 0x320 320 hspF_al hspF_ge hspF_bnd).2.2
  have hpack := pack_empty_stores_at_320 m.Block hst320
  rw [show bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id = 0x2047b8#64 by decide,
      show bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id = 0x20475b#64 by decide,
      show bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id = 0x20477b#64 by decide,
      show bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id = 0x204792#64 by decide,
      show bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id = 0x20476a#64 by decide,
      show bug17Pl.atomAddr cst8Atom.id = 0x204938#64 by decide,
      show bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id = 0x204980#64 by decide] at hpack
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 6#64) = 6#64 by decide,
      show AtomSep.Pure.readSlice cst16_off40Atom.bytes 0 16 = cst16_off40Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off50Atom.bytes 0 16 = cst16_off50Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off60Atom.bytes 0 16 = cst16_off60Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off70Atom.bytes 0 16 = cst16_off70Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off80Atom.bytes 0 16 = cst16_off80Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off90Atom.bytes 0 16 = cst16_off90Atom.bytes by decide]
  refine reaches_ent1 (pack_send_callOwn_at_88 m.Block hcall56 hdev)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_ent1 hpack
    (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb778 hrb778 => ?_
  exact reaches_perm
    (hk rb778 (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778])
      (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778])
      (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778]))
    (by rw [← hp50]; sep_cancel)

/-! ## 5. Combined Prefix (`+0x000 .. +0x778` `bl libsignal_cli::run`) -/

private theorem reaches_drop_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx Ro R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ Ro ∗ R) post :=
  Reaches.mono_pre (sepConj_mono_right _ (AtomSep.sepConj_elim_right Ro R)) h

set_option maxHeartbeats 1200000 in
private theorem bug17_main_read_stdin_coins {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb540 : MachineRegs} {namePtr devWord : BitVec 64} {nameCap pa1 sa1 : Nat}
    {rName stdinBs coinsBs : List (BitVec 8)}
    {entries : FsPath → Option FsEntry} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hcoins_file : entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs))
    (hcoins_anc : ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none)
    (hcoins_le : coinsBs.length ≤ FILE_CAP)
    (hpa1 : 2 * IO_CALL_PHYS ≤ pa1) (hsa1 : 2 * IO_CALL_SLOTS ≤ sa1)
    (hsp540 : rb540.sp = rb0.sp - 1264#64)
    (h20_540 : rb540.x20 = BitVec.ofNat 64 rName.length)
    (h23_540 : rb540.x23 = 0#64)
    (h24_540 : rb540.x24 = BitVec.ofNat 64 nameCap)
    (h26_540 : rb540.x26 = namePtr)
    (h29_540 : rb540.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb5a4 : MachineRegs) (inPtr cPtr : BitVec 64) (inCap cCap pa3 sa3 : Nat),
      pa1 - 2 * IO_CALL_PHYS ≤ pa3 → sa1 - 2 * IO_CALL_SLOTS ≤ sa3 →
      inCap ≤ STDIN_CAP → cCap ≤ FILE_CAP →
      rb5a4.sp = rb0.sp - 1264#64 →
      rb5a4.x20 = BitVec.ofNat 64 rName.length →
      rb5a4.x24 = BitVec.ofNat 64 nameCap →
      rb5a4.x25 = 0x8000000000000002#64 →
      rb5a4.x26 = namePtr →
      rb5a4.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x5a4#64)
        (ctx ∗ regsOwn rb5a4 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x50#64) .full (leBytes64 devWord) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x58#64) .full (leBytes64 inPtr) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x1c8#64) .full
            (leBytes64 (BitVec.ofNat 64 cCap) ++ leBytes64 cPtr) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x1d8#64) .full (leBytes64 (BitVec.ofNat 64 coinsBs.length)) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1e0#64) 320 ∗
          RustVecU8Buf m.Block inCap inPtr stdinBs ∗
          RustVecU8Buf m.Block cCap cPtr coinsBs ∗
          fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream [] ∗
          m.Heap pa3 sa3 ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x540#64)
      (ctx ∗ regsOwn rb540 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x48#64) 8 ∗
        ptsTo ((rb0.sp - 1264#64) + 0x50#64) .full (leBytes64 devWord) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x58#64) 16 ∗
        ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream stdinBs ∗
        m.Heap pa1 sa1 ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  change Reaches onExit _
    (ctx ∗ regsOwn rb540 ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
      ptsToUninit (spF + 0x48#64) 8 ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 devWord) ∗
      ptsToUninit (spF + 0x58#64) 16 ∗
      ptsTo (spF + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
      ptsToUninit (spF + 0x70#64) 24 ∗
      ptsToUninit (spF + 0x1c8#64) 344 ∗
      fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream stdinBs ∗
      m.Heap pa1 sa1 ∗ rest) post
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  have hven_578 := bug17_veneer_none 0x578
  have hven_5a0 := bug17_veneer_none 0x5a0
  let rb_in : MachineRegs :=
    { rb540 with sp := spF, x20 := BitVec.ofNat 64 rName.length, x23 := 0#64,
                 x24 := BitVec.ofNat 64 nameCap, x26 := namePtr, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb540 = rb_in := by
    cases rb540; dsimp only [rb_in] at hsp540 h20_540 h23_540 h24_540 h26_540 h29_540 ⊢
    subst hsp540 h20_540 h23_540 h24_540 h26_540 h29_540; rfl
  rw [show regsOwn rb540 = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 4
  rw [show (if (0x8000000000000002#64).msb = true then (2#64 : BitVec 64) else 1#64) = 2#64 by decide]
  sym_steps 1; sym_branch hbr_hi
  sym_steps 1
  obtain ⟨h70_nz, h70_al, h70_bnd⟩ := spF1264_off_props 0x70 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x70#64 ≠ 0#64 at h70_nz
  change (spF + 0x70#64).toNat % 8 = 0 at h70_al
  change (spF + 0x70#64).toNat + 24 ≤ 2 ^ 64 at h70_bnd
  have hstdin_stk : 4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤
      bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hpa1_call : IO_CALL_PHYS ≤ pa1 := by omega
  have hsa1_call : IO_CALL_SLOTS ≤ sa1 := by omega
  sym_call (read_stdin_sym_ok m (spF + 0x70#64) stdinBs pa1 sa1
    bug17FullPlacement.cliAll.hrm.io deps.ioCtx deps.mallocCtx)
  have hstdin_cap : stdinBs.length ≤ STDIN_CAP := by
    dsimp [STDIN_CAP, MAX_SEND_PLAINTEXT] at *; omega
  simp only [hstdin_cap, ↓reduceIte]
  sym_open_inv as ⟨inCap, inPtr, pa2, sa2, hinCap_le, hpa2, hsa2⟩
  unfold ptsToU64 at *
  refine reaches_join_pair (spF + 0x70#64) (spF + 0x78#64) (BitVec.ofNat 64 inCap) inPtr
    (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) ?_
  have h1c8_split : ptsToUninit (spF + 0x1c8#64) 344 =
      (ptsToUninit (spF + 0x1c8#64) 24 ∗ ptsToUninit (spF + 0x1e0#64) 320) := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 24) (n := 320) (by decide),
        show (spF + 0x1c8#64) + 24#64 = spF + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
  rw [h1c8_split]
  sym_steps 9
  have hro97 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_97Atom coinsPathBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart2; sep_cancel))
  refine reaches_add_ro hro97.1 hro97.2 fun h97_bnd => ?_
  rw [show (0x204d38#64 : BitVec 64) =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 5#64) = 5#64 by decide]
  generalize bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id = p97 at h97_bnd ⊢
  have hto97 : (ctx ∗ ptsTo p97 .discarded coinsPathBytes) ⊢ ctx := sepConj_elim_left _ _
  have hcode97 : (ctx ∗ ptsTo p97 .discarded coinsPathBytes) ⊢ CodeAtomLoaded bug17MainAtom bug17Pl :=
    Entails.trans hto97 hcode
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz
  change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 at h1c8_bnd
  have hrf_stk : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤
      bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hpa2_call : IO_CALL_PHYS ≤ pa2 := by omega
  have hsa2_call : IO_CALL_SLOTS ≤ sa2 := by omega
  have h97_valid : ValidRelFilePath (cStringOfBytes coinsPathBytes) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h97_nnul : 0#8 ∉ coinsPathBytes := by decide
  sym_call (AbiCallOk.mono_ctx hto97
    (read_file_existing_sym_ok m (spF + 0x1c8#64) p97 .full .discarded
      entries coinsPathBytes coinsBs pa2 sa2
      bug17FullPlacement.cliAll.hrm.io deps.ioCtx deps.mallocCtx))
  simp only [hcoins_le, ↓reduceIte]
  sym_open_inv as ⟨cCap, cPtr, pa3, sa3, hcCap_le, hpa3, hsa3⟩
  refine reaches_drop_ro ?_
  rw [← ptsToU64_pair_eq (spF + 0x58#64),
      show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  unfold ptsToU64 at *
  refine reaches_join_pair (spF + 0x1c8#64) (spF + 0x1d0#64) (BitVec.ofNat 64 cCap) cPtr
    (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb5a4 hrb5a4 => ?_
  have h70_uninit :
      (ptsTo (spF + 0x70#64) .full (leBytes64 (BitVec.ofNat 64 inCap) ++ leBytes64 inPtr) ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length))) ⊢
      |==> ptsToUninit (spF + 0x70#64) 24 := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x70#64) (m := 16) (n := 8) (by decide),
        show (spF + 0x70#64) + 16#64 = spF + 0x80#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 inCap) ++ leBytes64 inPtr).length ∗
      ptsToUninit _ (leBytes64 (BitVec.ofNat 64 stdinBs.length)).length)
    sep_frame
  refine reaches_bupd_focus h70_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
  exact reaches_perm
    (hk rb5a4 inPtr cPtr inCap cCap pa3 sa3 (by omega) (by omega) hinCap_le hcCap_le
      (by rw [hrb5a4]) (by rw [hrb5a4]) (by rw [hrb5a4]) (by rw [hrb5a4])
      (by rw [hrb5a4]) (by rw [hrb5a4])) (by dsimp only [spF]; sep_perm)

set_option maxHeartbeats 2400000 in
private theorem bug17_main_coins_check_64c {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb5a4 : MachineRegs} {inPtr cPtr namePtr next0 : BitVec 64}
    {inCap cCap nameCap left0 : Nat} {rName stdinBs coinsBs : List (BitVec 8)}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hinCap_le : inCap ≤ STDIN_CAP) (hcCap_le : cCap ≤ FILE_CAP)
    (hsp5a4 : rb5a4.sp = rb0.sp - 1264#64)
    (h20_5a4 : rb5a4.x20 = BitVec.ofNat 64 rName.length)
    (h24_5a4 : rb5a4.x24 = BitVec.ofNat 64 nameCap)
    (h25_5a4 : rb5a4.x25 = 0x8000000000000002#64)
    (h26_5a4 : rb5a4.x26 = namePtr)
    (h29_5a4 : rb5a4.x29 = rb0.sp - 96#64)
    (hk : ∀ rb64c : MachineRegs,
      rb64c.sp = rb0.sp - 1264#64 →
      rb64c.x20 = BitVec.ofNat 64 rName.length →
      rb64c.x24 = BitVec.ofNat 64 nameCap →
      rb64c.x25 = 0x8000000000000002#64 →
      rb64c.x26 = namePtr →
      rb64c.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x64c#64)
        (ctx ∗ regsOwn rb64c ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x58#64) .full (leBytes64 inPtr) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
          CoinsState bug17Pl .discarded cPtr coinsBs ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x5a4#64)
      (ctx ∗ regsOwn rb5a4 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x58#64) .full (leBytes64 inPtr) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x1c8#64) .full
          (leBytes64 (BitVec.ofNat 64 cCap) ++ leBytes64 cPtr) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x1d8#64) .full (leBytes64 (BitVec.ofNat 64 coinsBs.length)) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x1e0#64) 320 ∗
        CoinsGlobalsOwn bug17Pl next0 left0 ∗
        RustVecU8Buf m.Block cCap cPtr coinsBs ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  change Reaches onExit _
    (ctx ∗ regsOwn rb5a4 ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
      ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 inPtr) ∗
      ptsTo (spF + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
      ptsTo (spF + 0x1c8#64) .full (leBytes64 (BitVec.ofNat 64 cCap) ++ leBytes64 cPtr) ∗
      ptsTo (spF + 0x1d8#64) .full (leBytes64 (BitVec.ofNat 64 coinsBs.length)) ∗
      ptsToUninit (spF + 0x1e0#64) 320 ∗
      CoinsGlobalsOwn bug17Pl next0 left0 ∗
      RustVecU8Buf m.Block cCap cPtr coinsBs ∗ rest) post
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  let rb_in : MachineRegs :=
    { rb5a4 with sp := spF, x20 := BitVec.ofNat 64 rName.length, x24 := BitVec.ofNat 64 nameCap,
                 x25 := 0x8000000000000002#64, x26 := namePtr, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb5a4 = rb_in := by
    cases rb5a4; dsimp only [rb_in] at hsp5a4 h20_5a4 h24_5a4 h25_5a4 h26_5a4 h29_5a4 ⊢
    subst hsp5a4 h20_5a4 h24_5a4 h25_5a4 h26_5a4 h29_5a4; rfl
  rw [show regsOwn rb5a4 = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 3; sym_branch hbr_c_err
  · exact absurd (beq_iff_eq.mp hbr_c_err) (ofNat_add_one_ne_zero (by dsimp [FILE_CAP] at hcCap_le; omega))
  · sym_steps 1; sym_branch hbr_in_err
    · exact absurd (beq_iff_eq.mp hbr_in_err) (ofNat_add_one_ne_zero (by dsimp [STDIN_CAP] at hinCap_le; omega))
    · have hnext_al :
          (bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0AtomId).toNat % 8 = 0 ∧
          (bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0AtomId).toNat + 8 ≤ 2 ^ 64 := by
        decide
      have hleft_al :
          (bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0AtomId).toNat % 8 = 0 ∧
          (bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0AtomId).toNat + 8 ≤ 2 ^ 64 := by
        decide
      unfold CoinsGlobalsOwn ptsToU64
      rw [← bug17_addr_next, ← bug17_addr_left]
      sym_steps 8; sym_branch hbr_ne_send
      sym_steps 4; sym_branch hbr_over1m
      · rw [bug17_addr_next, bug17_addr_left]
        have hcoins_inst :
            (ptsTo (bug17Pl.atomAddr nextGlobalAtom.id) .full (leBytes64 cPtr) ∗
              ptsTo (bug17Pl.atomAddr leftGlobalAtom.id) .full (leBytes64 (BitVec.ofNat 64 coinsBs.length)) ∗
              RustVecU8Buf m.Block cCap cPtr coinsBs) ⊢
            |==> CoinsState bug17Pl .discarded cPtr coinsBs := by
          have h := rustVecU8Buf_leak_persist bug17Pl m.Block (cap := cCap) (ptr := cPtr) (bs := coinsBs)
            (by dsimp [FILE_CAP] at hcCap_le; omega)
          unfold CoinsGlobalsOwn ptsToU64 at h
          exact Entails.trans (by sep_perm) h
        have h1c8_uninit :
            (ptsTo (spF + 0x1c8#64) .full (leBytes64 (BitVec.ofNat 64 cCap) ++ leBytes64 cPtr) ∗
              ptsTo (spF + 0x1d8#64) .full (leBytes64 (BitVec.ofNat 64 coinsBs.length)) ∗
              ptsToUninit (spF + 0x1e0#64) 320) ⊢ |==> ptsToUninit (spF + 0x1c8#64) 344 := by
          rw [AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 16) (n := 328) (by decide),
              show (spF + 0x1c8#64) + 16#64 = spF + 0x1d8#64 by rw [BitVec.add_assoc]; rfl,
              AtomSep.ptsToUninit_add (addr := spF + 0x1d8#64) (m := 8) (n := 320) (by decide),
              show (spF + 0x1d8#64) + 8#64 = spF + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
          change _ ⊢ |==> (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 cCap) ++ leBytes64 cPtr).length ∗
            (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 coinsBs.length)).length ∗
              ptsToUninit (spF + 0x1e0#64) 320))
          sep_frame
        refine reaches_bupd_focus hcoins_inst (by sep_frame; exact Entails.rfl) Entails.rfl ?_
        refine reaches_bupd_focus h1c8_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb64c hrb64c => ?_
        exact reaches_perm
          (hk rb64c (by rw [hrb64c]) (by rw [hrb64c]) (by rw [hrb64c])
            (by rw [hrb64c]) (by rw [hrb64c]) (by rw [hrb64c])) (by dsimp only [spF]; sep_perm)
      · exfalso
        simp only [decide_eq_false_iff_not, BitVec.le_def] at hbr_over1m
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MAX_SEND_PLAINTEXT] at *; omega)] at hbr_over1m
        exact hbr_over1m (Nat.le_trans hstdin_le (by decide))

/-- Steps mutated `Bug17` `main` from entry (`+0x000`) to `bl libsignal_cli::run` (`+0x778`) on
`["send", peerAddr]` with valid `stdin` (`≤ 1_000_000` B) and existing `"coins"` file (`≤ FILE_CAP`). -/
theorem bug17_main_to_run_778 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr sendPtr addrPtr next0 : BitVec 64}
    {addrBs rName stdinBs coinsBs : List (BitVec 8)} {rDev : BitVec 8}
    {entries : FsPath → Option FsEntry} {left0 physAvail slotsAvail : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 3#64) (hx1 : rb0.x1 = argv0Ptr)
    (haddr_len : addrBs.length ≤ 16384)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hcoins_file : entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs))
    (hcoins_anc : ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none)
    (hcoins_le : coinsBs.length ≤ FILE_CAP)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (hphys : 3 * IO_STEP_PHYS + 2 * IO_CALL_PHYS ≤ physAvail)
    (hslots : 3 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS ≤ slotsAvail)
    (hk : ∀ (rb778 : MachineRegs) (inPtr cPtr : BitVec 64) (inCap pa' sa' : Nat),
      physAvail - (3 * IO_STEP_PHYS + 2 * IO_CALL_PHYS) ≤ pa' →
      slotsAvail - (3 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS) ≤ sa' →
      inCap ≤ STDIN_CAP →
      rb778.sp = rb0.sp - 1264#64 →
      rb778.x0 = (rb0.sp - 1264#64) + 0x1c8#64 →
      rb778.x1 = (rb0.sp - 1264#64) + 0x88#64 →
      rb778.x2 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x3 = inPtr →
      rb778.x4 = BitVec.ofNat 64 stdinBs.length →
      rb778.x20 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x22 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x23 = (rb0.sp - 1264#64) + 0x88#64 →
      rb778.x25 = 0x8000000000000002#64 →
      rb778.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x778#64)
        (ctx ∗ regsOwn rb778 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo (rb0.sp - 1264#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x50#64) 8 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x58#64) .full (leBytes64 inPtr) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
          CliCallOwn m.Block ((rb0.sp - 1264#64) + 0x88#64) .full (.send rName rDev) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0xc0#64) 264 ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
          StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x320#64) .full {} ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
          RustVecU8Buf m.Block inCap inPtr stdinBs ∗
          CoinsState bug17Pl .discarded cPtr coinsBs ∗
          fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream [] ∗
          m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m rstk) ∗
        CoinsGlobalsOwn bug17Pl next0 left0 ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream stdinBs ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  refine reaches_perm
    (bug17_main_parse_send deps hsp0_al hsp0_bnd hx0 hx1 haddr_len hargv_bnd hutf8_addr hparse_addr
      hctx_argv (physAvail := physAvail) (slotsAvail := slotsAvail) (by omega) (by omega)
      (rest := CoinsGlobalsOwn bug17Pl next0 left0 ∗ fdCredit 1 ∗
        fsEntries .full entries ∗ stdinStream stdinBs ∗ rest)
      fun rb540 nameCap pa1 sa1 namePtr devWord hpa1 hsa1 hnc63 hdev_eq
        hsp540 h20_540 h23_540 h24_540 h26_540 h29_540 => ?_) (by sep_perm)
  refine reaches_perm
    (bug17_main_read_stdin_coins deps hsp0_al hsp0_bnd hstdin_le hcoins_file hcoins_anc hcoins_le
      (devWord := devWord) (pa1 := pa1) (sa1 := sa1) (by omega) (by omega)
      hsp540 h20_540 h23_540 h24_540 h26_540 h29_540
      (rest := ptsTo spF .full (leBytes64 0#64) ∗
        ptsToUninit (spF + 0x08#64) 64 ∗
        ptsToUninit (spF + 0x88#64) 320 ∗
        ptsToUninit (spF + 0x320#64) 320 ∗
        ptsToUninit (spF + 0x460#64) 48 ∗
        VecHeapOwn m.Block nameCap namePtr rName ∗
        CoinsGlobalsOwn bug17Pl next0 left0 ∗ rest)
      fun rb5a4 inPtr cPtr inCap cCap pa3 sa3 hpa3 hsa3 hinCap_le hcCap_le
        hsp5a4 h20_5a4 h24_5a4 h25_5a4 h26_5a4 h29_5a4 => ?_) (by dsimp only [spF]; sep_perm)
  refine reaches_perm
    (bug17_main_coins_check_64c deps hsp0_al hsp0_bnd hstdin_le hinCap_le hcCap_le
      (inPtr := inPtr) (cPtr := cPtr) (next0 := next0) (left0 := left0) (coinsBs := coinsBs)
      hsp5a4 h20_5a4 h24_5a4 h25_5a4 h26_5a4 h29_5a4
      (rest := ptsTo spF .full (leBytes64 0#64) ∗
        ptsToUninit (spF + 0x08#64) 64 ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 devWord) ∗
        ptsTo (spF + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
        ptsToUninit (spF + 0x70#64) 24 ∗
        ptsToUninit (spF + 0x88#64) 320 ∗
        ptsToUninit (spF + 0x320#64) 320 ∗
        ptsToUninit (spF + 0x460#64) 48 ∗
        VecHeapOwn m.Block nameCap namePtr rName ∗
        RustVecU8Buf m.Block inCap inPtr stdinBs ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream [] ∗
        m.Heap pa3 sa3 ∗ rest)
      fun rb64c hsp64c h20_64c h24_64c h25_64c h26_64c h29_64c => ?_) (by dsimp only [spF]; sep_perm)
  refine reaches_perm
    (bug17_main_open_stores_64c deps hsp0_al hsp0_bnd hdev_eq
      (inPtr := inPtr) (inCap := inCap) (stdinBs := stdinBs)
      hsp64c h20_64c h24_64c h25_64c h26_64c h29_64c
      (rest := ptsTo spF .full (leBytes64 0#64) ∗
        ptsToUninit (spF + 0x08#64) 64 ∗
        ptsTo (spF + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
        ptsToUninit (spF + 0x70#64) 24 ∗
        ptsToUninit (spF + 0x1c8#64) 344 ∗
        ptsToUninit (spF + 0x460#64) 48 ∗
        RustVecU8Buf m.Block inCap inPtr stdinBs ∗
        CoinsState bug17Pl .discarded cPtr coinsBs ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream [] ∗
        m.Heap pa3 sa3 ∗ rest)
      fun rb778 a0 a1 a2 a3 a4 a5 a6 a7 a8 a25 a9 => ?_) (by dsimp only [spF]; sep_perm)
  refine reaches_forget_ptsTo (spF + 0x50#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_perm
    (hk rb778 inPtr cPtr inCap pa3 sa3 (by omega) (by omega) hinCap_le
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a25 a9) (by dsimp only [spF]; sep_cancel)

end BugInjection.Proofs.Computational.Bug17.MainSend1
