/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5MainDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse4
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecParse6

/-!
# `libsignal-cli` `main` Malformed-`argv` Rejection in ProofLib V5 (`Cli.MainExecParse`)

Proves `cliMainMalformedSpec` (`cli_exec_main_malformed_atom_ok` / `cli_exec_main_malformed_ok`)
directly on `CliV5MainDecomp.cliMain_l2` via ProofLib V5 `MidProg` (`0` legacy `sym_*` tactics) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs
  emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  pers_dup bupd_mono
)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val AllocaId BlockId SymId CallConvId V4Fn V4CallSpec wpBlockTerm)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx wpProgCall leBytes64_len)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc arm64V4Arch FrameChunksAbLayout
  aapcs64CallConv aapcs64Sret
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty mkV4SretSpec aapcs64GprVals
  abiCallOk_of_wpProgCall_gpr
  wpBlockTerm_frame wpBlockTerm_frame_r wpBlockTerm_mono_sep
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec
  rustAllocSym rdlAllocSpec rustDeallocSym
  doReserveGrowSpec rawVecGrowCapGen
)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack ArgvShapeOk)
open LibsignalBinary.Proofs.Runtime.Defs (
  cstrPaddedPtsTo strlenPaddedSpec utf8Validate FromUtf8ResultOwn fromUtf8Spec
)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_parse)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS
  mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  reallocPhysCost_le_io_step reallocSlotsCost_le_io_step
  bv_add_nat64
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliDoReserveAtom cli_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps MAIN_MALFORMED_PHYS MAIN_MALFORMED_SLOTS mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  printableAsciiArg_bytesOfString argvFitsInitialStack_count_and_len utf8Validate_eq_none_of_ascii
  remArgvGrowSteps remArgvGrowSteps_four_of_le_four remArgvGrowSteps_le_nine remArgvGrowSteps_step
  CliArgvCstrsOwn cliArgvCstrsOwn_getElem cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes sliceDescsBytes_nil sliceDescsBytes_length sliceDescsBytes_take_succ
  MainCstrBufOwn MainStrVecOwn mainCstrBufOwn_dealloc mainStrVecOwn_dealloc
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (
  sliceDescsBytes_split_at sliceDescsBytes_head_drop1 sliceDescsBytes_take1
  rawVecGrowCapGen_argv mal_len2 mal_len3 list_eq_of_len4 list_eq_of_len6
)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (
  mainStackRem split_frame_1152 ptsTo_u64_to_uninit8 words3_to_uninit24_8
)
open LibsignalBinary.Proofs.Cli.MainExecParse4 (ab0_off_props split_frame_argv_collect)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  strVec_head_eq four_bytes_eq_of_word32 six_bytes_eq_of_words
)
open LibsignalBinary.Proofs.Cli.MainExecParse6 (
  word32_ne_send word32_ne_recv word32_ne_init words_ne_keygen
)
open LibsignalBinary.Generated.Cli (mainAtom)
open GeneratedLean.VDec.CliV5MainDecomp (
  cliMain_l2 cliMain_cc cliMain_ccTable cliMain_hints cliMain_lowerSoundWith
)

/-- `AbiSpec` for `main` rejecting any malformed command line (`ArgvShapeOk args = false`) with exit code `2`. -/
@[expose] def cliMainMalformedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rstk : Nat) (argv0Ptr : BitVec 64)
    (args : List String) (pairs : List (BitVec 64 × List (BitVec 8)))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m rstk
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧ pairs.length = args.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < args.length), pairs[k].2 = bytesOfString args[k]) ∧
      (∀ a ∈ args, PrintableAsciiArg a) ∧ ArgvFitsInitialStack args ∧ ArgvShapeOk args = false ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧ MAIN_MALFORMED_PHYS ≤ physAvail ∧ MAIN_MALFORMED_SLOTS ≤ slotsAvail⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap physAvail slotsAvail
  post := fun _ rbOut =>
    ∃ₛ (pa' sa' : Nat),
      ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧ rbOut.x0 = 2#64⌝ ∗
      m.Heap pa' sa'

#derive_abi_frames cliMainMalformedSpec

private abbrev ENTRY_SYM : SymId := 99

private def mainTargetRef : SymId → TargetRef
  | 0 => .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false
  | 1 => .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false
  | 2 => .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false
  | 3 => .sym "strlen" false
  | 4 => .sym "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" false
  | 5 => .atom { unit := "libsignal_cli", idx := 22 } 0
  | 6 => .atom { unit := "libsignal_cli", idx := 42 } 0
  | 7 => .atom { unit := "libsignal_cli", idx := 50 } 0
  | 8 => .sym "memcpy" false
  | 9 => .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
  | 10 => .sym "_RNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdin" false
  | 11 => .atom { unit := "libsignal_cli", idx := 169 } 0
  | 12 => .sym "_RNvCs4gLz47EVBAN_16libsignal_cli_io9read_file" false
  | 13 => .atom { unit := "libsignal_cli", idx := 137 } 0
  | 14 => .atom { unit := "libsignal_cli", idx := 136 } 0
  | 15 => .atom { unit := "libsignal_cli", idx := 175 } 0
  | 16 => .atom { unit := "libsignal_cli", idx := 174 } 0
  | 17 => .atom { unit := "libsignal_cli", idx := 127 } 0
  | 18 => .atom { unit := "libsignal_cli", idx := 122 } 0
  | 19 => .atom { unit := "libsignal_cli", idx := 177 } 0
  | 20 => .atom { unit := "libsignal_cli", idx := 176 } 0
  | 21 => .atom { unit := "libsignal_cli", idx := 124 } 0
  | 22 => .atom { unit := "libsignal_cli", idx := 179 } 0
  | 23 => .atom { unit := "libsignal_cli", idx := 125 } 0
  | 24 => .atom { unit := "libsignal_cli", idx := 178 } 0
  | 25 => .atom { unit := "libsignal_cli", idx := 123 } 0
  | 26 => .atom { unit := "libsignal_cli", idx := 128 } 0
  | 27 => .atom { unit := "libsignal_cli", idx := 129 } 0
  | 28 => .atom { unit := "libsignal_cli", idx := 41 } 0
  | 29 => .sym "_RNvCs4gLz47EVBAN_16libsignal_cli_io10write_file" false
  | 30 => .sym "_RNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdout" false
  | _ => .atom mainAtom.id 0

private def mainSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  pl.resolveTarget (mainTargetRef s) 0

private theorem main_callees_check :
    (cliMain_hints.callees.all fun d =>
      decide (d.sym ≠ 99) && decide (d.flavor = .sysv) &&
      decide (d.addend = 0) && decide (d.target = mainTargetRef d.sym) &&
      match d.target with | .sym _ true => false | _ => true) = true := by
  decide +kernel

private theorem main_syms_check :
    (cliMain_hints.syms.all fun d =>
      decide (d.addend = 0) && decide (d.target = mainTargetRef d.sym)) = true := by
  decide +kernel

private theorem main_dataRefs_check :
    (cliMain_hints.dataRefs.all fun d =>
      decide (d.addend = 0) && decide (d.symAddend = 0) &&
      decide (d.target = mainTargetRef d.sym)) = true := by
  decide +kernel

private def malStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rstk : Nat) : SymId → Nat
  | 99 => mainStackNeed m rstk
  | _ => mainStackRem m rstk

private def malBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := mainSymAddr pl
    callConvs := cliMain_ccTable
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False }

private def malExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  (malBaseEnv pl)
    |>.withCallFam 1 2 (fun (_ : Unit) =>
        mkV4GprSpec 2 0 0
          (fun _ => emp) (fun _ _ => emp))
    |>.withCallFam 2 3 (fun (p : Nat × Nat) =>
        mkV4GprSpec 3 2 1
          (fun xs => match xs with
            | [sizeW, alignW] =>
              ⌜1 ≤ sizeW.toNat ∧ sizeW.toNat ≤ MAX_MALLOC_REQ ∧
                (alignW = 1#64 ∨ alignW = 2#64 ∨ alignW = 4#64 ∨ alignW = 8#64 ∨ alignW = 16#64) ∧
                alignW.toNat ≤ sizeW.toNat ∧
                mallocPhysCost sizeW.toNat ≤ p.1 ∧ mallocSlotsCost sizeW.toNat ≤ p.2⌝ ∗
              m.Heap p.1 p.2
            | _ => ⌜False⌝)
          (fun xs rs => match xs, rs with
            | [sizeW, _], [ptr] =>
              ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sizeW.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit ptr sizeW.toNat ∗ m.Block ptr sizeW.toNat ∗
              m.Heap (p.1 - mallocPhysCost sizeW.toNat) (p.2 - mallocSlotsCost sizeW.toNat)
            | _, _ => ⌜False⌝))
    |>.withCallFam 3 4 (fun (p : BitVec 64 × List (BitVec 8) × List (BitVec 8)) =>
        mkV4GprSpec 4 1 1
          (fun xs => match xs with
            | [sPtr] => ⌜sPtr = p.1⌝ ∗ cstrPaddedPtsTo p.1 .discarded p.2.1 p.2.2
            | _ => ⌜False⌝)
          (fun _ rs => match rs with
            | [lenW] => ⌜lenW = BitVec.ofNat 64 p.2.1.length⌝ ∗ cstrPaddedPtsTo p.1 .discarded p.2.1 p.2.2
            | _ => ⌜False⌝))
    |>.withCallFam 4 5 (fun (p : BitVec 64 × BitVec 64 × List (BitVec 8)) =>
        mkV4SretSpec 5 2
          (fun sretPtr xs => match xs with
            | [slicePtr, lenW] =>
              ⌜slicePtr = p.1 ∧ lenW = BitVec.ofNat 64 p.2.2.length ∧ sretPtr = p.2.1 ∧
                p.1 ≠ 0#64 ∧ p.1.toNat + p.2.2.length ≤ 2 ^ 64 ∧
                p.2.1 ≠ 0#64 ∧ p.2.1.toNat % 8 = 0 ∧ p.2.1.toNat + 24 ≤ 2 ^ 64 ∧
                p.2.2.length < 2 ^ 63⌝ ∗
              ptsTo p.1 .discarded p.2.2 ∗ ptsToUninit p.2.1 24
            | _ => ⌜False⌝)
          (fun _ _ =>
            ptsTo p.1 .discarded p.2.2 ∗ FromUtf8ResultOwn p.2.1 p.1 p.2.2.length (utf8Validate p.2.2)))
    |>.withCallFam 5 6 (fun (p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat) =>
        mkV4GprSpec 6 5 0
          (fun xs => match xs with
            | [selfPtr, lenW, addW, alignW, elemW] =>
              let oldCap := p.2.2.1; let bs := p.2.2.2.1; let pa := p.2.2.2.2.1; let sa := p.2.2.2.2.2
              let newCap := rawVecGrowCapGen 16 oldCap (lenW.toNat + addW.toNat)
              ⌜selfPtr = p.1 ∧ p.1.toNat + 16 ≤ 2 ^ 64 ∧
                alignW = 8#64 ∧ elemW = 16#64 ∧
                1 ≤ oldCap ∧ p.2.1 ≠ 0#64 ∧ bs.length ≤ 16 * oldCap ∧
                16 * newCap ≤ MAX_MALLOC_REQ ∧
                reallocPhysCost (16 * newCap) ≤ pa ∧ reallocSlotsCost (16 * newCap) ≤ sa⌝ ∗
              ptsToU64 p.1 .full (BitVec.ofNat 64 oldCap) ∗
              ptsToU64 (p.1 + 8#64) .full p.2.1 ∗
              ptsTo p.2.1 .full bs ∗
              ptsToUninit (p.2.1 + BitVec.ofNat 64 bs.length) (16 * oldCap - bs.length) ∗
              m.Block p.2.1 (16 * oldCap) ∗ m.Heap pa sa
            | _ => ⌜False⌝)
          (fun xs _ => match xs with
            | [_, lenW, addW, _, _] =>
              let oldCap := p.2.2.1; let bs := p.2.2.2.1; let pa := p.2.2.2.2.1; let sa := p.2.2.2.2.2
              let newCap := rawVecGrowCapGen 16 oldCap (lenW.toNat + addW.toNat)
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 16 * newCap ≤ 2 ^ 64⌝ ∗
                ptsToU64 p.1 .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (p.1 + 8#64) .full newPtr ∗
                ptsTo newPtr .full bs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (16 * newCap - bs.length) ∗
                m.Block newPtr (16 * newCap) ∗
                m.Heap (pa - reallocPhysCost (16 * newCap)) (sa - reallocSlotsCost (16 * newCap))
            | _ => ⌜False⌝))
    |>.withCallFam 9 7 (fun (p : BitVec 64 × Nat × Nat × Nat) =>
        mkV4GprSpec 7 3 0
          (fun xs => match xs with
            | [ptr, sizeW, _alignW] =>
              ⌜ptr = p.1 ∧ sizeW = BitVec.ofNat 64 p.2.1 ∧ p.1 ≠ 0#64 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ MAX_MALLOC_REQ⌝ ∗
              ptsToUninit p.1 p.2.1 ∗ m.Block p.1 p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2
            | _ => ⌜False⌝)
          (fun _ _ => m.Heap (p.2.2.1 + freePhysRefund p.2.1) p.2.2.2))

private def malProg : MidProg :=
  MidProg.empty.add ENTRY_SYM
    { cc := 0
      fn := cliMain_l2
      abPred := FrameChunksAbLayout cliMain_hints.frameSize cliMain_hints.chunks }

private theorem malExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    Arm64ExtSound onExit ctx (malExt m) (malStackOf m rstk) .sysv := by
  have h0 : Arm64ExtSound onExit ctx (malBaseEnv pl) (malStackOf m rstk) .sysv := by
    intro _ _ _ _ _ h; cases h
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Unit) (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
    (abiSpec := fun _ => rustNoAllocShimSpec)
    (preFn := fun _ _ => emp) (postFn := fun _ _ _ => emp) h0 rfl
    (fun _ => by change rustNoAllocShimSpec.stackNeed ≤ mainStackRem m rstk; dsimp [rustNoAllocShimSpec, mainStackRem]; omega)
    (fun _ _ => by dsimp [rustNoAllocShimSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp [rustNoAllocShimSpec]; exact Entails.rfl)
    (fun _ => by simpa [malBaseEnv, mainSymAddr, mainTargetRef, rustNoAllocShimSym] using
      rust_no_alloc_shim_in_runtime_ctx deps.placement.hrm.runtime deps.runtimeCtx)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Nat × Nat) (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p => rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed)
    (preFn := fun p xs => match xs with
      | [sizeW, alignW] =>
        ⌜1 ≤ sizeW.toNat ∧ sizeW.toNat ≤ MAX_MALLOC_REQ ∧
          (alignW = 1#64 ∨ alignW = 2#64 ∨ alignW = 4#64 ∨ alignW = 8#64 ∨ alignW = 16#64) ∧
          alignW.toNat ≤ sizeW.toNat ∧
          mallocPhysCost sizeW.toNat ≤ p.1 ∧ mallocSlotsCost sizeW.toNat ≤ p.2⌝ ∗
        m.Heap p.1 p.2
      | _ => ⌜False⌝)
    (postFn := fun p xs rs => match xs, rs with
      | [sizeW, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sizeW.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr sizeW.toNat ∗ m.Block ptr sizeW.toNat ∗
        m.Heap (p.1 - mallocPhysCost sizeW.toNat) (p.2 - mallocSlotsCost sizeW.toNat)
      | _, _ => ⌜False⌝) h1 rfl
    (fun p => by change (rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed).stackNeed ≤ mainStackRem m rstk; dsimp [rdlAllocSpec, mainStackRem]; omega)
    (fun p rb => by
      dsimp only [rdlAllocSpec, aapcs64GprVals]
      apply pure_sepConj_elim_left; intro ⟨ha, hb, hc, hd, he, hf⟩
      refine pure_sepConj_intro_left ⟨ha, hb, ?_, hd, he, hf⟩ Entails.rfl
      rcases hc with h | h | h | h | h <;> rw [h] <;> simp)
    (fun p rb rb' => by
      dsimp only [rdlAllocSpec, aapcs64GprVals]
      apply pure_sepConj_elim_left; intro ⟨hnz, hal, _, hbnd⟩
      exact pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl)
    (fun p => by simpa [malBaseEnv, mainSymAddr, mainTargetRef, rustAllocSym] using
      rust_alloc_in_runtime_ctx m p.1 p.2 deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × List (BitVec 8) × List (BitVec 8)) (sym := 3) (ccId := 4) (nArgs := 1) (nRets := 1)
    (abiSpec := fun p => strlenPaddedSpec p.1 .discarded p.2.1 p.2.2)
    (preFn := fun p xs => match xs with
      | [sPtr] => ⌜sPtr = p.1⌝ ∗ cstrPaddedPtsTo p.1 .discarded p.2.1 p.2.2
      | _ => ⌜False⌝)
    (postFn := fun p _ rs => match rs with
      | [lenW] => ⌜lenW = BitVec.ofNat 64 p.2.1.length⌝ ∗ cstrPaddedPtsTo p.1 .discarded p.2.1 p.2.2
      | _ => ⌜False⌝) h2 rfl
    (fun p => by change (strlenPaddedSpec p.1 .discarded p.2.1 p.2.2).stackNeed ≤ mainStackRem m rstk; dsimp [strlenPaddedSpec, mainStackRem]; omega)
    (fun _ _ => by dsimp [strlenPaddedSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ _ => by dsimp [strlenPaddedSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun p => by simpa [malBaseEnv, mainSymAddr, mainTargetRef] using
      deps.runtime.strlen_ok p.1 .discarded p.2.1 p.2.2 deps.runtimeCtx)
  have h4 := arm64ExtSound_withCallFam_sret
    (α := BitVec 64 × BitVec 64 × List (BitVec 8)) (sym := 4) (ccId := 5) (nArgs := 2)
    (abiSpec := fun p => fromUtf8Spec p.1 p.2.1 .discarded p.2.2)
    (preFn := fun p sretPtr xs => match xs with
      | [slicePtr, lenW] =>
        ⌜slicePtr = p.1 ∧ lenW = BitVec.ofNat 64 p.2.2.length ∧ sretPtr = p.2.1 ∧
          p.1 ≠ 0#64 ∧ p.1.toNat + p.2.2.length ≤ 2 ^ 64 ∧
          p.2.1 ≠ 0#64 ∧ p.2.1.toNat % 8 = 0 ∧ p.2.1.toNat + 24 ≤ 2 ^ 64 ∧
          p.2.2.length < 2 ^ 63⌝ ∗
        ptsTo p.1 .discarded p.2.2 ∗ ptsToUninit p.2.1 24
      | _ => ⌜False⌝)
    (postFn := fun p _ _ =>
      ptsTo p.1 .discarded p.2.2 ∗ FromUtf8ResultOwn p.2.1 p.1 p.2.2.length (utf8Validate p.2.2)) h3 rfl
    (fun p => by change (fromUtf8Spec p.1 p.2.1 .discarded p.2.2).stackNeed ≤ mainStackRem m rstk; dsimp [fromUtf8Spec, mainStackRem]; omega)
    (fun _ _ => by dsimp [fromUtf8Spec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ _ => by dsimp [fromUtf8Spec, aapcs64GprVals]; exact Entails.rfl)
    (fun p => by simpa [malBaseEnv, mainSymAddr, mainTargetRef] using
      deps.runtime.from_utf8_ok p.1 p.2.1 .discarded p.2.2 deps.runtimeCtx)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat) (sym := 5) (ccId := 6) (nArgs := 5) (nRets := 0)
    (abiSpec := fun p => doReserveGrowSpec m.Heap m.Block p.1 p.2.1 8 16 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 (Nat.max 64 m.reallocStackNeed))
    (preFn := fun p xs => match xs with
      | [selfPtr, lenW, addW, alignW, elemW] =>
        let oldCap := p.2.2.1; let bs := p.2.2.2.1; let pa := p.2.2.2.2.1; let sa := p.2.2.2.2.2
        let newCap := rawVecGrowCapGen 16 oldCap (lenW.toNat + addW.toNat)
        ⌜selfPtr = p.1 ∧ p.1.toNat + 16 ≤ 2 ^ 64 ∧
          alignW = 8#64 ∧ elemW = 16#64 ∧
          1 ≤ oldCap ∧ p.2.1 ≠ 0#64 ∧ bs.length ≤ 16 * oldCap ∧
          16 * newCap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (16 * newCap) ≤ pa ∧ reallocSlotsCost (16 * newCap) ≤ sa⌝ ∗
        ptsToU64 p.1 .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (p.1 + 8#64) .full p.2.1 ∗
        ptsTo p.2.1 .full bs ∗
        ptsToUninit (p.2.1 + BitVec.ofNat 64 bs.length) (16 * oldCap - bs.length) ∗
        m.Block p.2.1 (16 * oldCap) ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (postFn := fun p xs _ => match xs with
      | [_, lenW, addW, _, _] =>
        let oldCap := p.2.2.1; let bs := p.2.2.2.1; let pa := p.2.2.2.2.1; let sa := p.2.2.2.2.2
        let newCap := rawVecGrowCapGen 16 oldCap (lenW.toNat + addW.toNat)
        ∃ₛ newPtr : BitVec 64,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 16 * newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 p.1 .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (p.1 + 8#64) .full newPtr ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (16 * newCap - bs.length) ∗
          m.Block newPtr (16 * newCap) ∗
          m.Heap (pa - reallocPhysCost (16 * newCap)) (sa - reallocSlotsCost (16 * newCap))
      | _ => ⌜False⌝) h4 rfl
    (fun p => by
      change (doReserveGrowSpec m.Heap m.Block p.1 p.2.1 8 16 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2 (Nat.max 64 m.reallocStackNeed)).stackNeed ≤ mainStackRem m rstk
      dsimp [doReserveGrowSpec, mainStackRem]; simp only [Nat.max_def]; split <;> omega)
    (fun p rb => by
      dsimp only [doReserveGrowSpec, aapcs64GprVals]
      apply pure_sepConj_elim_left; intro ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj⟩
      exact pure_sepConj_intro_left
        ⟨ha, hb, hc, hd, by decide, by decide, by decide, he, hf, hg, hh, hi, hj⟩ Entails.rfl)
    (fun p rb rb' => by
      dsimp only [doReserveGrowSpec, aapcs64GprVals]
      apply sepExists_elim; intro newPtr
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      apply pure_sepConj_elim_left; intro ⟨hnz, hal, _, hbnd⟩
      refine pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ ?_
      repeat apply sepConj_mono_right
      exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (fun p => by
      have hid : cliDoReserveAtom.id = { unit := "libsignal_cli", idx := 22 } := rfl
      have h := cli_do_reserve_grow_atom_ok m p.1 p.2.1 8 16 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2 deps.placement.parse
        (cliAllLoadedCtx_to_parse deps.loadedCtx) deps.runtimeCtx deps.mallocCtx
      rw [hid] at h
      simpa [malBaseEnv, mainSymAddr, mainTargetRef] using h)
  have h6 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × Nat × Nat × Nat) (sym := 9) (ccId := 7) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p => freeBlockBudgetSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := fun p xs => match xs with
      | [ptr, sizeW, _alignW] =>
        ⌜ptr = p.1 ∧ sizeW = BitVec.ofNat 64 p.2.1 ∧ p.1 ≠ 0#64 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ MAX_MALLOC_REQ⌝ ∗
        ptsToUninit p.1 p.2.1 ∗ m.Block p.1 p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2
      | _ => ⌜False⌝)
    (postFn := fun p _ _ => m.Heap (p.2.2.1 + freePhysRefund p.2.1) p.2.2.2)
    h5 rfl
    (fun p => by
      change (freeBlockBudgetSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed).stackNeed ≤ mainStackRem m rstk
      dsimp [freeBlockBudgetSpec, mainStackRem]; omega)
    (fun p rb => by
      dsimp only [freeBlockBudgetSpec, aapcs64GprVals]
      apply pure_sepConj_elim_left; intro ⟨ha, _, hc, _, _⟩
      exact pure_sepConj_intro_left ⟨ha, hc⟩ Entails.rfl)
    (fun _ _ _ => by dsimp [freeBlockBudgetSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun p => by
      have h := rust_dealloc_block_in_runtime_ctx m p.1 p.2.1 p.2.2.1 p.2.2.2
        deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx
      simpa [malBaseEnv, mainSymAddr, mainTargetRef, rustDeallocSym] using h)
  exact h6

private theorem malLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    Arm64ProgLinked onExit ctx malProg (malExt m) (malStackOf m rstk) .sysv := by
  refine (arm64ProgLinked_empty (malExtSound deps)).add rfl ?_
  intro envCtx hAddr hInd hCc hCalls
  have hven : ctx ⊢ AtomVeneersLoaded mainAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (deps.placement.hrm.no_veneers mainAtom.id))
  have hLower := cliMain_lowerSoundWith onExit pl ctx envCtx (mainStackRem m rstk)
    (fun _ => mainStackRem m rstk) deps.mainCode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      have hall := List.all_eq_true.mp main_callees_check desc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨⟨⟨⟨hne99, hflav⟩, hadd⟩, htgt⟩, hnoweak⟩
      have hStackEq : malStackOf m rstk desc.sym = mainStackRem m rstk := by
        dsimp [malStackOf]; split
        · exact absurd ‹_› hne99
        · rfl
      have hAddrEq : (malExt m).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
        dsimp [malExt, malBaseEnv, mainSymAddr]; rw [htgt, hadd]
      have hWeak : pl.isUndefWeakTarget desc.target = false := by
        cases ht : desc.target with
        | atom _ _ => rfl
        | sym _ w =>
          rw [ht] at hnoweak
          cases w
          · rfl
          · cases hnoweak
      rw [hflav] at hSig
      rw [← hStackEq] at hSig
      have hFn := hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
      rw [← hAddrEq]
      exact ⟨hWeak, hFn⟩)
    (fun desc hmem => by
      have hall := List.all_eq_true.mp main_syms_check desc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      rw [hAddr]; dsimp [malExt, malBaseEnv, mainSymAddr]; rw [hall.1, hall.2])
    (fun desc hmem => by
      have hall := List.all_eq_true.mp main_dataRefs_check desc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      rw [hAddr]; dsimp [malExt, malBaseEnv, mainSymAddr]; rw [hall.1.1, hall.1.2, hall.2]; simp)
  have hsn : cliMain_hints.frameSize + mainStackRem m rstk = malStackOf m rstk ENTRY_SYM := by
    change 1248 + mainStackRem m rstk = mainStackNeed m rstk
    dsimp [mainStackNeed, mainStackRem]; omega
  simpa [hsn, malExt, malBaseEnv, mainSymAddr, mainTargetRef] using hLower

private theorem malCall_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sz pa sa : Nat) :
    (malExt m).calls 9 7 (mkV4GprSpec 7 3 0
      (fun xs => match xs with
        | [p, sizeW, _] =>
          ⌜p = ptr ∧ sizeW = BitVec.ofNat 64 sz ∧ ptr ≠ 0#64 ∧ 1 ≤ sz ∧ sz ≤ MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr sz ∗ m.Block ptr sz ∗ m.Heap pa sa
        | _ => ⌜False⌝)
      (fun _ _ => m.Heap (pa + freePhysRefund sz) sa)) :=
  Arm64EnvCtx.withCallFam_self _ 9 7 _ (ptr, sz, pa, sa)

private theorem malCall_doReserve {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (malExt m).calls 5 6 (mkV4GprSpec 6 5 0
      (fun xs => match xs with
        | [sP, lenW, addW, alignW, elemW] =>
          let newCap := rawVecGrowCapGen 16 oldCap (lenW.toNat + addW.toNat)
          ⌜sP = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
            alignW = 8#64 ∧ elemW = 16#64 ∧
            1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ 16 * oldCap ∧
            16 * newCap ≤ MAX_MALLOC_REQ ∧
            reallocPhysCost (16 * newCap) ≤ pa ∧ reallocSlotsCost (16 * newCap) ≤ sa⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsTo oldPtr .full bs ∗
          ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (16 * oldCap - bs.length) ∗
          m.Block oldPtr (16 * oldCap) ∗ m.Heap pa sa
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [_, lenW, addW, _, _] =>
          let newCap := rawVecGrowCapGen 16 oldCap (lenW.toNat + addW.toNat)
          ∃ₛ newPtr : BitVec 64,
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 16 * newCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (16 * newCap - bs.length) ∗
            m.Block newPtr (16 * newCap) ∗
            m.Heap (pa - reallocPhysCost (16 * newCap)) (sa - reallocSlotsCost (16 * newCap))
        | _ => ⌜False⌝)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 5 6 _ (selfPtr, oldPtr, oldCap, bs, pa, sa))

private theorem malCall_fromUtf8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slicePtr sretPtr : BitVec 64) (bs : List (BitVec 8)) :
    (malExt m).calls 4 5 (mkV4SretSpec 5 2
      (fun sr xs => match xs with
        | [sp, lenW] =>
          ⌜sp = slicePtr ∧ lenW = BitVec.ofNat 64 bs.length ∧ sr = sretPtr ∧
            slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            bs.length < 2 ^ 63⌝ ∗
          ptsTo slicePtr .discarded bs ∗ ptsToUninit sretPtr 24
        | _ => ⌜False⌝)
      (fun _ _ =>
        ptsTo slicePtr .discarded bs ∗ FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 4 5 _ (slicePtr, sretPtr, bs)))

private theorem malCall_strlen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs pad : List (BitVec 8)) :
    (malExt m).calls 3 4 (mkV4GprSpec 4 1 1
      (fun xs => match xs with
        | [sPtr] => ⌜sPtr = ptr⌝ ∗ cstrPaddedPtsTo ptr .discarded bs pad
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [lenW] => ⌜lenW = BitVec.ofNat 64 bs.length⌝ ∗ cstrPaddedPtsTo ptr .discarded bs pad
        | _ => ⌜False⌝)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 3 4 _ (ptr, bs, pad))))

private theorem malCall_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) :
    (malExt m).calls 2 3 (mkV4GprSpec 3 2 1
      (fun xs => match xs with
        | [sizeW, alignW] =>
          ⌜1 ≤ sizeW.toNat ∧ sizeW.toNat ≤ MAX_MALLOC_REQ ∧
            (alignW = 1#64 ∨ alignW = 2#64 ∨ alignW = 4#64 ∨ alignW = 8#64 ∨ alignW = 16#64) ∧
            alignW.toNat ≤ sizeW.toNat ∧
            mallocPhysCost sizeW.toNat ≤ pa ∧ mallocSlotsCost sizeW.toNat ≤ sa⌝ ∗
          m.Heap pa sa
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [sizeW, _], [ptr] =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sizeW.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr sizeW.toNat ∗ m.Block ptr sizeW.toNat ∗
          m.Heap (pa - mallocPhysCost sizeW.toNat) (sa - mallocSlotsCost sizeW.toNat)
        | _, _ => ⌜False⌝)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 3 _ (pa, sa)))))

private theorem malCall_noAllocShim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    (malExt m).calls 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 1 2 _ ())))))

private abbrev malBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (post : List Val → SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased malProg (malExt m) { tlsBase := tp }
      (fun o _ => onExit o))
    .erased (malExt m) { tlsBase := tp } cliMain_l2 ab
    (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ post rs))
    (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ post rs))
    (fun o _ => onExit o) blkId args

private theorem mal_exit_b149 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (cstrBufPtr : BitVec 64) (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (stackP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hn_le : pairs.length ≤ 2048)
    (hpa : physAvail - MAIN_MALFORMED_PHYS ≤ pa) (hsa : slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) :
    (stackP ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
      malBlk m ab tp
        (fun rs => match rs with
          | [.int .w64 r0] =>
            ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝)
        149 [.int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 cstrBufPtr, .int .w64 2#64] := by
  dsimp only [malBlk]
  prog_enter
  prog_steps_block
  by_cases h0 : pairs.length = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine Entails.trans (sepConj_mono_left _ hstack) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
    prog_reclaim
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    exact pure_sepConj_intro_left ⟨hpa, hsa, rfl⟩ Entails.rfl
  · have hne : pairs.isEmpty = false := by cases pairs <;> simp_all
    have hneq : (BitVec.ofNat 64 pairs.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64)] at htn
      exact h0 htn
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hshl4 : (BitVec.ofNat 64 pairs.length) <<< 4 = BitVec.ofNat 64 (16 * pairs.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hde := mainCstrBufOwn_dealloc m.Block (cstrBufPtr := cstrBufPtr) hne
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl
      (malCall_dealloc m cstrBufPtr (16 * pairs.length) pa sa)
      (xs := [cstrBufPtr, BitVec.ofNat 64 pairs.length <<< 4, 8#64])
      (F := ptsToUninit (ab 0) 1152) rfl rfl ?_ ?_
    · refine Entails.trans (sepConj_mono hstack (sepConj_mono_left _ hde)) ?_
      refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_frame : (ptsToUninit (ab 0) 1152 ∗
          (⌜cstrBufPtr ≠ 0#64⌝ ∗ ptsToUninit cstrBufPtr (16 * pairs.length) ∗
            m.Block cstrBufPtr (16 * pairs.length)) ∗ m.Heap pa sa) ⊢
          ⌜cstrBufPtr ≠ 0#64⌝ ∗
            ((ptsToUninit cstrBufPtr (16 * pairs.length) ∗
              m.Block cstrBufPtr (16 * pairs.length) ∗ m.Heap pa sa) ∗
              ptsToUninit (ab 0) 1152)) ?_
      apply pure_sepConj_elim_left; intro hnz
      dsimp only
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, hshl4, hnz, Nat.le_trans (by decide : 1 ≤ 16) (Nat.le_mul_of_pos_right 16 (Nat.pos_of_ne_zero h0)),
          by dsimp [MAX_MALLOC_REQ]; exact Nat.le_trans (Nat.mul_le_mul_left 16 hn_le) (by decide)⟩
        Entails.rfl)
    · prog_steps_block
      prog_reclaim
      refine Entails.trans ?_ (sepExists_intro _ (pa + freePhysRefund (16 * pairs.length)))
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨by omega, hsa, rfl⟩ Entails.rfl

private theorem mal_exit_b145 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (cstrBufPtr strPtr : BitVec 64) (strCap : Nat)
    (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (stackP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hn_le : pairs.length ≤ 2048)
    (hpa : physAvail - MAIN_MALFORMED_PHYS ≤ pa) (hsa : slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) :
    (stackP ∗
      MainStrVecOwn m.Block strCap strPtr pairs ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
      malBlk m ab tp
        (fun rs => match rs with
          | [.int .w64 r0] =>
            ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝)
        145 [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 pairs.length),
             .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 strCap)] := by
  dsimp only [malBlk]
  prog_enter
  prog_steps_block
  cases hpe : pairs.isEmpty
  · unfold MainStrVecOwn
    simp only [hpe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_frame : (stackP ∗
        (⌜4 ≤ strCap ∧ pairs.length ≤ strCap ∧ strCap ≤ 4096 ∧
          strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧ strPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
          ptsTo strPtr .full (sliceDescsBytes pairs) ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
          m.Block strPtr (16 * strCap)) ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
        ⌜4 ≤ strCap ∧ pairs.length ≤ strCap ∧ strCap ≤ 4096 ∧
          strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧ strPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
          (stackP ∗
            (ptsTo strPtr .full (sliceDescsBytes pairs) ∗
              ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length))) ∗
            m.Block strPtr (16 * strCap) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa)) ?_
    apply pure_sepConj_elim_left; intro ⟨h4, hle, hmax, hnz, _, hstrBnd⟩
    have hneq : (BitVec.ofNat 64 strCap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : strCap < 2 ^ 64)] at htn
      omega
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have hshl4 : (BitVec.ofNat 64 strCap) <<< 4 = BitVec.ofNat 64 (16 * strCap) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hlen : (sliceDescsBytes pairs).length = 16 * pairs.length := sliceDescsBytes_length pairs
    have hmerge : ptsToUninit strPtr (16 * strCap) =
        (ptsToUninit strPtr (sliceDescsBytes pairs).length ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length))) := by
      rw [hlen, show 16 * strCap = 16 * pairs.length + 16 * (strCap - pairs.length) by omega]
      exact AtomSep.ptsToUninit_add (addr := strPtr) (by omega)
    have hde : (ptsTo strPtr .full (sliceDescsBytes pairs) ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length))) ⊢
        |==> ptsToUninit strPtr (16 * strCap) := by
      rw [hmerge]
      sep_frame
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl
      (malCall_dealloc m strPtr (16 * strCap) pa sa)
      (xs := [strPtr, BitVec.ofNat 64 strCap <<< 4, 8#64])
      (F := ptsToUninit (ab 0) 1152 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs) rfl rfl ?_ ?_
    · refine Entails.trans (sepConj_mono hstack (sepConj_mono_left _ hde)) ?_
      refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
      dsimp only
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, hshl4, hnz, by clear hshl4 hde hmerge; omega,
          by dsimp [MAX_MALLOC_REQ]; exact Nat.le_trans (Nat.mul_le_mul_left 16 hmax) (by decide)⟩
        Entails.rfl))
      sep_frame
    · prog_steps_block
      refine Entails.trans (by sep_frame : (m.Heap (pa + freePhysRefund (16 * strCap)) sa ∗
          ptsToUninit (ab 0) 1152 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs) ⊢
          (ptsToUninit (ab 0) 1152 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
            m.Heap (pa + freePhysRefund (16 * strCap)) sa)) ?_
      exact mal_exit_b149 m ab tp physAvail slotsAvail cstrBufPtr pairs
        (pa + freePhysRefund (16 * strCap)) sa (ptsToUninit (ab 0) 1152) (AtomSep.bupd_intro _)
        hn_le (by omega) hsa hab
  · unfold MainStrVecOwn
    simp only [hpe, ↓reduceIte]
    refine Entails.trans (by sep_frame : (stackP ∗
        ⌜strCap = 0 ∧ strPtr = 8#64⌝ ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
        ⌜strCap = 0 ∧ strPtr = 8#64⌝ ∗
          (stackP ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa)) ?_
    apply pure_sepConj_elim_left; intro ⟨hc0, _⟩
    simp only [hc0, beq_self_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    exact mal_exit_b149 m ab tp physAvail slotsAvail cstrBufPtr pairs pa sa stackP hstack hn_le hpa hsa hab

private theorem mal_strlen_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (post : List Val → SepProp)
    (argvPlus8 cstrBufPtr : BitVec 64) (p1 p2 : Val)
    (pairs : List (BitVec 64 × List (BitVec 8))) (k : Nat) (R : SepProp)
    (hk : k < pairs.length) (hn_le : pairs.length ≤ 2048)
    (hargv_bnd : argvPlus8.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hcb_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hcont : (CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (sliceDescsBytes (pairs.drop k)) ∗ R) ⊢
      malBlk m ab tp post 8
        [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)), p1, p2,
         .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 pairs.length)]) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗
      ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (pairs.length - k)) ∗ R) ⊢
      malBlk m ab tp post 7
        [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * k)), p1, p2,
         .int .w64 argvPlus8, .int .w64 cstrBufPtr,
         .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 (BitVec.ofNat 64 k)] := by
  suffices hgen : ∀ rem k (R : SepProp), k + rem = pairs.length → 0 < rem →
      ∀ (hcont : (CliArgvCstrsOwn argvPlus8 pairs ∗
          ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (sliceDescsBytes (pairs.drop k)) ∗ R) ⊢
        malBlk m ab tp post 8
          [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)), p1, p2,
           .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 pairs.length)]),
      (CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * rem) ∗ R) ⊢
        malBlk m ab tp post 7
          [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * k)), p1, p2,
           .int .w64 argvPlus8, .int .w64 cstrBufPtr,
           .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 (BitVec.ofNat 64 k)] from
    hgen (pairs.length - k) k R (by omega) (by omega) hcont
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro k R hk_eq _ hcont
    have hk_lt : k < pairs.length := by omega
    have hcb_k : (cstrBufPtr + BitVec.ofNat 64 (16 * k)).toNat = cstrBufPtr.toNat + 16 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hadd16 : cstrBufPtr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 =
        cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    have hsplit_uninit : ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (rem' + 1)) =
        (ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) 8 ∗
          ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) 8 ∗
          ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) (16 * rem')) := by
      have h1 := AtomSep.ptsToUninit_add (addr := cstrBufPtr + BitVec.ofNat 64 (16 * k))
        (m := 16) (n := 16 * rem') (by omega)
      have h2 := AtomSep.ptsToUninit_add (addr := cstrBufPtr + BitVec.ofNat 64 (16 * k))
        (m := 8) (n := 8) (by omega)
      rw [show 16 * (rem' + 1) = 16 + 16 * rem' by omega, h1, hadd16,
        show (16 : Nat) = 8 + 8 by rfl, h2, AtomSep.sepConj_assoc]
    have hshl3 : (BitVec.ofNat 64 k) <<< 3 = BitVec.ofNat 64 (8 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hstep16 : (cstrBufPtr + BitVec.ofNat 64 (16 * k)) + 16#64 =
        cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add]; congr 1
    have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have hdrop_eq : sliceDescsBytes (pairs.drop k) =
        (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ++
          sliceDescsBytes (pairs.drop (k + 1)) := by
      rw [List.drop_eq_getElem_cons hk_lt]
      simp only [sliceDescsBytes, List.flatMap_cons, List.append_assoc]
    have hget := cliArgvCstrsOwn_getElem hk_lt hargv_bnd
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hget)) ?_
    rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro pad
    rw [hsplit_uninit]
    dsimp only [malBlk]
    prog_enter
    prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
      (malCall_strlen m pairs[k].1 pairs[k].2 pad)
      (xs := [pairs[k].1])
      (F := CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsToU64 (argvPlus8 + BitVec.ofNat 64 (8 * k)) .discarded pairs[k].1 ∗
        ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) 8 ∗
        ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) 8 ∗
        ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) (16 * rem') ∗ R) rfl rfl ?_ ?_
    · dsimp only
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      sep_frame
    · intro rlen
      dsimp only
      rw [AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; intro hrlen; subst hrlen
      prog_steps_block
      rw [hstep16, hk1]
      have hpts_pair : (ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
            (ProofLib.V4.Val.encodeLE .w64 (.int .w64 pairs[k].1)) ∗
          ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) .full
            (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 pairs[k].2.length)))) =
          ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
            (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) := by
        change (ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (leBytes64 pairs[k].1) ∗
          ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) .full
            (leBytes64 (BitVec.ofNat 64 pairs[k].2.length))) = _
        rw [ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len]
      cases rem' with
      | zero =>
        have hk1_eq : k + 1 = pairs.length := by omega
        simp only [hk1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdrop_nil : pairs.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hdrop_k : sliceDescsBytes (pairs.drop k) =
            leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length) := by
          rw [hdrop_eq, hdrop_nil, sliceDescsBytes_nil, List.append_nil]
        refine Entails.trans ?_ hcont
        rw [hdrop_k, ← hpts_pair]
        sep_frame
      | succ rem'' =>
        have hneq : (BitVec.ofNat 64 pairs.length != BitVec.ofNat 64 (k + 1)) = true := by
          rw [bne_iff_ne]
          intro heq
          have htn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at htn
          omega
        simp only [hneq, ↓reduceIte]
        refine Entails.trans ?_ (ih (k + 1)
          (ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
            (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ∗ R)
          (by omega) (by omega) ?_)
        · rw [← hpts_pair]
          sep_frame
        · refine Entails.trans ?_ hcont
          have hmerge_k : ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
              (sliceDescsBytes (pairs.drop k)) =
              (ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
                (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ∗
              ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) .full
                (sliceDescsBytes (pairs.drop (k + 1)))) := by
            have hdl : (sliceDescsBytes (pairs.drop (k + 1))).length = 16 * (pairs.length - (k + 1)) := by
              rw [sliceDescsBytes_length, List.length_drop]
            have hlen16 : (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)).length = 16 := by
              simp
            rw [hdrop_eq, ptsTo_append (by omega), hlen16, hadd16]
          rw [hmerge_k]
          sep_frame

private theorem mal_dispatch_b40 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (argvPlus8 cstrBufPtr strPtr : BitVec 64) (strCap : Nat) (q1 q5 : Val)
    (args : List String)
    (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (stackP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hmal : ArgvShapeOk args = false)
    (hargs_ascii : ∀ s ∈ args, PrintableAsciiArg s)
    (hpairs_bs : pairs.map Prod.snd = args.map bytesOfString)
    (hlens_lt : ∀ p ∈ pairs, p.2.length < 2 ^ 64)
    (hargv_bnd : argvPlus8.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hlen2 : pairs.length = 2)
    (hpa : physAvail - MAIN_MALFORMED_PHYS ≤ pa) (hsa : slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗ stackP ∗
      MainStrVecOwn m.Block strCap strPtr pairs ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
      malBlk m ab tp
        (fun rs => match rs with
          | [.int .w64 r0] =>
            ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝)
        40 [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 pairs.length), q1,
            .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 cstrBufPtr, q5,
            .int .w64 (BitVec.ofNat 64 strCap)] := by
  have hpe : pairs.isEmpty = false := by cases pairs <;> simp_all
  have hargs_len : args.length = 2 := by
    have h := congrArg List.length hpairs_bs; simp at h; omega
  have hne2 := mal_len2 hargs_len hmal (by omega)
  have h0_lt : 0 < pairs.length := by omega
  have ha0_lt : 0 < args.length := by omega
  have hs0_ascii : PrintableAsciiArg args[0] := hargs_ascii args[0] (List.getElem_mem ha0_lt)
  have hp0_bs : pairs[0].2 = bytesOfString args[0] := by
    have h := congrArg (fun l => l[0]?) hpairs_bs
    simp [h0_lt, ha0_lt] at h; exact h
  have hslice := Entails.trans (cliArgvCstrsOwn_slice_ptsTo h0_lt hargv_bnd) (sepConj_elim_right _ _)
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hslice)) ?_
  rw [AtomSep.sepConj_assoc]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  unfold MainStrVecOwn
  simp only [hpe, Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (by sep_frame : (ptsTo pairs[0].1 .discarded pairs[0].2 ∗ stackP ∗
      (⌜4 ≤ strCap ∧ pairs.length ≤ strCap ∧ strCap ≤ 4096 ∧
        strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧ strPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
        ptsTo strPtr .full (sliceDescsBytes pairs) ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
        m.Block strPtr (16 * strCap)) ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
      ⌜4 ≤ strCap ∧ pairs.length ≤ strCap ∧ strCap ≤ 4096 ∧
        strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧ strPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
      (ptsTo pairs[0].1 .discarded pairs[0].2 ∗ stackP ∗
        ptsTo strPtr .full (sliceDescsBytes pairs) ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
        m.Block strPtr (16 * strCap) ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa)) ?_
  apply pure_sepConj_elim_left; intro hstrProps
  have hstrBnd : strPtr.toNat + 16 * pairs.length ≤ 2 ^ 64 := by omega
  have hhead : ptsTo strPtr .full (sliceDescsBytes pairs) =
      (ptsToU64 strPtr .full pairs[0].1 ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
        ptsTo (strPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1))) := by
    have hdl : (sliceDescsBytes (pairs.drop 1)).length = 16 * (pairs.length - 1) := by
      rw [sliceDescsBytes_length, List.length_drop]
    rw [sliceDescsBytes_head_drop1 h0_lt,
      ptsTo_append (by simp only [List.length_append, leBytes64_len]; omega),
      ptsTo_append (by simp only [leBytes64_len]; omega)]
    simp only [leBytes64_len]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]
    rfl
  have hrestore : (ptsTo pairs[0].1 .discarded pairs[0].2 ∗ stackP ∗
      (ptsToU64 strPtr .full pairs[0].1 ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
        ptsTo (strPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1))) ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
      m.Block strPtr (16 * strCap) ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
      (stackP ∗ MainStrVecOwn m.Block strCap strPtr pairs ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) := by
    unfold MainStrVecOwn
    simp only [hpe, Bool.false_eq_true, ↓reduceIte]
    rw [hhead]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hstrProps Entails.rfl)))
    sep_frame
  rw [hhead]
  dsimp only [malBlk]
  prog_enter
  prog_steps_block
  by_cases hslen : pairs[0].2.length = 4
  · have hneq4_f : (BitVec.ofNat 64 pairs[0].2.length != 4#64) = false := by
      rw [hslen]; decide
    simp only [hneq4_f, Bool.false_eq_true, ↓reduceIte]
    rcases list_eq_of_len4 hslen with ⟨b0, b1, b2, b3, h4eq⟩
    have hne_s := word32_ne_send hs0_ascii hne2.1 (by rw [← hp0_bs]; exact hslen)
    have hne_r := word32_ne_recv hs0_ascii hne2.2 (by rw [← hp0_bs]; exact hslen)
    rw [← hp0_bs, h4eq] at hne_s hne_r
    have hpts4 : ptsTo pairs[0].1 .discarded pairs[0].2 =
        AtomSep.ptsToU32 pairs[0].1 .discarded (word32OfBytesLE [b0, b1, b2, b3] 0) := by
      rw [h4eq]
      change ptsTo pairs[0].1 .discarded [b0, b1, b2, b3] =
        ptsTo pairs[0].1 .discarded (leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0))
      rw [← four_bytes_eq_of_word32 (bs := [b0, b1, b2, b3]) (by simp) rfl]
    rw [hpts4]
    prog_enter; prog_steps_block
    have hne_s_beq : (word32OfBytesLE [b0, b1, b2, b3] 0 == 0x646e6573#32) = false :=
      beq_eq_false_iff_ne.mpr hne_s
    simp only [hne_s_beq, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hne_r_bne : (word32OfBytesLE [b0, b1, b2, b3] 0 != 0x76636572#32) = true :=
      bne_iff_ne.mpr hne_r
    simp only [hne_r_bne, ↓reduceIte]
    rw [← hpts4]
    refine Entails.trans hrestore ?_
    exact mal_exit_b145 m ab tp physAvail slotsAvail cstrBufPtr strPtr strCap pairs pa sa
      stackP hstack (by omega) hpa hsa hab
  · have hlen_lt : pairs[0].2.length < 2 ^ 64 := hlens_lt pairs[0] (List.getElem_mem h0_lt)
    have hneq4 : (BitVec.ofNat 64 pairs[0].2.length != 4#64) = true := by
      rw [bne_iff_ne]
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt] at htn
      exact hslen htn
    simp only [hneq4, ↓reduceIte]
    refine Entails.trans hrestore ?_
    exact mal_exit_b145 m ab tp physAvail slotsAvail cstrBufPtr strPtr strCap pairs pa sa
      stackP hstack (by omega) hpa hsa hab

private theorem mal_dispatch_b20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (argvPlus8 cstrBufPtr strPtr : BitVec 64) (strCap : Nat) (q1 : Val)
    (args : List String)
    (pairs : List (BitVec 64 × List (BitVec 8))) (pa sa : Nat)
    (stackP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hmal : ArgvShapeOk args = false)
    (hargs_ascii : ∀ s ∈ args, PrintableAsciiArg s)
    (hpairs_bs : pairs.map Prod.snd = args.map bytesOfString)
    (hn_le : pairs.length ≤ 2048)
    (hlens_lt : ∀ p ∈ pairs, p.2.length < 2 ^ 64)
    (hargv_bnd : argvPlus8.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hpa : physAvail - MAIN_MALFORMED_PHYS ≤ pa) (hsa : slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗ stackP ∗
      MainStrVecOwn m.Block strCap strPtr pairs ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
      malBlk m ab tp
        (fun rs => match rs with
          | [.int .w64 r0] =>
            ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝)
        20 [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 pairs.length), q1,
            .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 cstrBufPtr,
            .int .w64 (BitVec.ofNat 64 strCap)] := by
  dsimp only [malBlk]
  prog_enter
  prog_steps_block
  by_cases hlen3 : pairs.length = 3
  · have hneq3_f : (BitVec.ofNat 64 pairs.length != 3#64) = false := by
      rw [hlen3]; decide
    simp only [hneq3_f, Bool.false_eq_true, ↓reduceIte]
    have hpe : pairs.isEmpty = false := by cases pairs <;> simp_all
    have hargs_len : args.length = 3 := by
      have h := congrArg List.length hpairs_bs; simp at h; omega
    have hne3 := mal_len3 hargs_len hmal (by omega)
    have h0_lt : 0 < pairs.length := by omega
    have ha0_lt : 0 < args.length := by omega
    have hs0_ascii : PrintableAsciiArg args[0] := hargs_ascii args[0] (List.getElem_mem ha0_lt)
    have hp0_bs : pairs[0].2 = bytesOfString args[0] := by
      have h := congrArg (fun l => l[0]?) hpairs_bs
      simp [h0_lt, ha0_lt] at h; exact h
    have hp0_lt : pairs[0].2.length < 2 ^ 64 := hlens_lt pairs[0] (List.getElem_mem h0_lt)
    have hslice := cliArgvCstrsOwn_slice_ptsTo h0_lt hargv_bnd
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hslice)) ?_
    rw [AtomSep.sepConj_assoc]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    rw [AtomSep.sepConj_assoc]
    apply pure_sepConj_elim_left; intro ⟨_, _, hp0_bnd⟩
    unfold MainStrVecOwn
    simp only [hpe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_frame : (ptsTo pairs[0].1 .discarded pairs[0].2 ∗ stackP ∗
        (⌜4 ≤ strCap ∧ pairs.length ≤ strCap ∧ strCap ≤ 4096 ∧
          strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧ strPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
          ptsTo strPtr .full (sliceDescsBytes pairs) ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
          m.Block strPtr (16 * strCap)) ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
        ⌜4 ≤ strCap ∧ pairs.length ≤ strCap ∧ strCap ≤ 4096 ∧
          strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧ strPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
        (ptsTo pairs[0].1 .discarded pairs[0].2 ∗ stackP ∗
          ptsTo strPtr .full (sliceDescsBytes pairs) ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
          m.Block strPtr (16 * strCap) ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa)) ?_
    apply pure_sepConj_elim_left; intro hstrProps
    have hstrBnd : strPtr.toNat + 16 * pairs.length ≤ 2 ^ 64 := by omega
    have hhead : ptsTo strPtr .full (sliceDescsBytes pairs) =
        (ptsToU64 strPtr .full pairs[0].1 ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
          ptsTo (strPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1))) := by
      have hdl : (sliceDescsBytes (pairs.drop 1)).length = 16 * (pairs.length - 1) := by
        rw [sliceDescsBytes_length, List.length_drop]
      rw [sliceDescsBytes_head_drop1 h0_lt,
        ptsTo_append (by simp only [List.length_append, leBytes64_len]; omega),
        ptsTo_append (by simp only [leBytes64_len]; omega)]
      simp only [leBytes64_len]
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]
      rfl
    have hrestore : (ptsTo pairs[0].1 .discarded pairs[0].2 ∗ stackP ∗
        (ptsToU64 strPtr .full pairs[0].1 ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
          ptsTo (strPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1))) ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
        m.Block strPtr (16 * strCap) ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
        (stackP ∗ MainStrVecOwn m.Block strCap strPtr pairs ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) := by
      unfold MainStrVecOwn
      simp only [hpe, Bool.false_eq_true, ↓reduceIte]
      rw [hhead]
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hstrProps Entails.rfl)))
      sep_frame
    rw [hhead]
    prog_enter; prog_steps_block
    by_cases hslen4 : pairs[0].2.length = 4
    · have heq4_t : (BitVec.ofNat 64 pairs[0].2.length == 4#64) = true := by
        rw [hslen4]; decide
      simp only [heq4_t, ↓reduceIte]
      rcases list_eq_of_len4 hslen4 with ⟨b0, b1, b2, b3, h4eq⟩
      have hne_i := word32_ne_init hs0_ascii hne3.1 (by rw [← hp0_bs]; exact hslen4)
      rw [← hp0_bs, h4eq] at hne_i
      have hpts4 : ptsTo pairs[0].1 .discarded pairs[0].2 =
          AtomSep.ptsToU32 pairs[0].1 .discarded (word32OfBytesLE [b0, b1, b2, b3] 0) := by
        rw [h4eq]
        change ptsTo pairs[0].1 .discarded [b0, b1, b2, b3] =
          ptsTo pairs[0].1 .discarded (leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0))
        rw [← four_bytes_eq_of_word32 (bs := [b0, b1, b2, b3]) (by simp) rfl]
      rw [hpts4]
      prog_enter; prog_steps_block
      have hne_i_bne : (word32OfBytesLE [b0, b1, b2, b3] 0 != 0x74696e69#32) = true :=
        bne_iff_ne.mpr hne_i
      simp only [hne_i_bne, ↓reduceIte]
      rw [← hpts4]
      refine Entails.trans hrestore ?_
      exact mal_exit_b145 m ab tp physAvail slotsAvail cstrBufPtr strPtr strCap pairs pa sa
        stackP hstack hn_le hpa hsa hab
    · have hneq4 : (BitVec.ofNat 64 pairs[0].2.length == 4#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have htn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp0_lt] at htn; exact hslen4 htn
      simp only [hneq4, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      by_cases hslen6 : pairs[0].2.length = 6
      · have hneq6_f : (BitVec.ofNat 64 pairs[0].2.length != 6#64) = false := by
          rw [hslen6]; decide
        simp only [hneq6_f, Bool.false_eq_true, ↓reduceIte]
        rcases list_eq_of_len6 hslen6 with ⟨b0, b1, b2, b3, b4, b5, h6eq⟩
        have hne_k := words_ne_keygen hs0_ascii hne3.2 (by rw [← hp0_bs]; exact h6eq)
        have hpts6 : ptsTo pairs[0].1 .discarded pairs[0].2 =
            (AtomSep.ptsToU32 pairs[0].1 .discarded (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
             AtomSep.ptsToU16 (pairs[0].1 + 4#64) .discarded (word16OfBytesLE [b4, b5] 0)) := by
          rw [h6eq, show [b0, b1, b2, b3, b4, b5] = [b0, b1, b2, b3] ++ [b4, b5] from rfl,
            ptsTo_append (by rw [h6eq] at hp0_bnd; simp at hp0_bnd ⊢)]
          change (ptsTo pairs[0].1 .discarded [b0, b1, b2, b3] ∗
              ptsTo (pairs[0].1 + 4#64) .discarded [b4, b5]) =
            (ptsTo pairs[0].1 .discarded (leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0)) ∗
              ptsTo (pairs[0].1 + 4#64) .discarded (leBytes16 (word16OfBytesLE [b4, b5] 0)))
          rw [← four_bytes_eq_of_word32 (bs := [b0, b1, b2, b3]) (by simp) rfl]
          congr 2
          have h2 : leBytes16 (word16OfBytesLE [b4, b5] 0) = [b4, b5] := by
            have h6 := six_bytes_eq_of_words (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
              (b4 := b4) (b5 := b5) rfl rfl
            have h4' := four_bytes_eq_of_word32 (bs := [b0, b1, b2, b3]) (by simp) rfl
            have h6' : [b0, b1, b2, b3] ++ [b4, b5] =
                [b0, b1, b2, b3] ++ leBytes16 (word16OfBytesLE [b4, b5] 0) :=
              h6.trans (by rw [← h4'])
            exact (List.append_cancel_left h6').symm
          rw [h2]
        rw [hpts6]
        prog_enter; prog_steps_block
        have hcond_false :
            ((if (word32OfBytesLE [b0, b1, b2, b3] 0 == 0x6779656b#32) = true then
                (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0) == 0x00006e65#32)
              else false) = true) → False := by
          intro hcond
          rcases hne_k with h4ne | h2ne
          · have hf : (word32OfBytesLE [b0, b1, b2, b3] 0 == 0x6779656b#32) = false :=
              beq_eq_false_iff_ne.mpr h4ne
            simp [hf] at hcond
          · split at hcond
            · have heq := LawfulBEq.eq_of_beq hcond
              have htn := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_setWidth] at htn
              have hlt := (word16OfBytesLE [b4, b5] 0).isLt
              exact h2ne (BitVec.eq_of_toNat_eq (by
                change (word16OfBytesLE [b4, b5] 0).toNat = 0x6e65
                change (word16OfBytesLE [b4, b5] 0).toNat % 2 ^ 32 = 0x6e65 at htn
                omega))
            · simp at hcond
        have hcond_eq : (if (word32OfBytesLE [b0, b1, b2, b3] 0 == 0x6779656b#32) = true then
            (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0) == 0x00006e65#32)
            else false) = false := by
          cases h : (if (word32OfBytesLE [b0, b1, b2, b3] 0 == 0x6779656b#32) = true then
              (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0) == 0x00006e65#32)
              else false)
          · rfl
          · exact False.elim (hcond_false h)
        simp only [hcond_eq, Bool.false_eq_true, ↓reduceIte]
        rw [← hpts6]
        refine Entails.trans hrestore ?_
        exact mal_exit_b145 m ab tp physAvail slotsAvail cstrBufPtr strPtr strCap pairs pa sa
          stackP hstack hn_le hpa hsa hab
      · have hneq6 : (BitVec.ofNat 64 pairs[0].2.length != 6#64) = true := by
          rw [bne_iff_ne]; intro heq
          have htn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp0_lt] at htn; exact hslen6 htn
        simp only [hneq6, ↓reduceIte]
        refine Entails.trans hrestore ?_
        exact mal_exit_b145 m ab tp physAvail slotsAvail cstrBufPtr strPtr strCap pairs pa sa
          stackP hstack hn_le hpa hsa hab
  · have hneq3 : (BitVec.ofNat 64 pairs.length != 3#64) = true := by
      rw [bne_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64)] at htn
      exact hlen3 htn
    simp only [hneq3, ↓reduceIte]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact mal_exit_b145 m ab tp physAvail slotsAvail cstrBufPtr strPtr strCap pairs pa sa
      stackP hstack hn_le hpa hsa hab

private theorem mal_push_b14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (argvPlus8 cstrBufPtr : BitVec 64) (q1 : Val)
    (args : List String) (pairs : List (BitVec 64 × List (BitVec 8)))
    (pushed rem' strCap' : Nat) (strPtr' : BitVec 64) (pa' sa' : Nat)
    (hmal : ArgvShapeOk args = false)
    (hargs_ascii : ∀ s ∈ args, PrintableAsciiArg s)
    (hpairs_bs : pairs.map Prod.snd = args.map bytesOfString)
    (hn_le : pairs.length ≤ 2048)
    (hlens_lt : ∀ p ∈ pairs, p.2.length < 2 ^ 64)
    (hargv_bnd : argvPlus8.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hrem : pushed + (rem' + 1) = pairs.length)
    (hp_ge : 1 ≤ pushed) (hc4' : 4 ≤ strCap') (hpc' : pushed + 1 ≤ strCap') (hcle' : strCap' ≤ 4096)
    (hsnz' : strPtr' ≠ 0#64) (hsal' : strPtr'.toNat % 16 = 0)
    (hsbnd' : strPtr'.toNat + 16 * strCap' ≤ 2 ^ 64)
    (hcb_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hpa'' : physAvail - MAIN_MALFORMED_PHYS + remArgvGrowSteps pairs.length strCap' * IO_STEP_PHYS ≤ pa')
    (hsa'' : slotsAvail - MAIN_MALFORMED_SLOTS + remArgvGrowSteps pairs.length strCap' * IO_STEP_SLOTS ≤ sa')
    (hab_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hrec : ∀ (_ : 0 < rem'),
      (CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
        ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 448#64) .full (pairs[pushed]'(by omega)).1 ∗
        ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (pairs[pushed]'(by omega)).2.length) ∗
        ptsToUninit (ab 0 + 464#64) 320 ∗
        ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap') ∗
        ptsToU64 (ab 0 + 792#64) .full strPtr' ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 (pushed + 1)) ∗
        ptsToUninit (ab 0 + 808#64) 344 ∗
        ptsTo strPtr' .full (sliceDescsBytes (pairs.take (pushed + 1))) ∗
        ptsToUninit (strPtr' + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (strCap' - (pushed + 1))) ∗
        m.Block strPtr' (16 * strCap') ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa' sa') ⊢
      malBlk m ab tp
        (fun rs => match rs with
          | [.int .w64 r0] =>
            ∃ₛ (pa'' sa'' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa'' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa'' ∧
                r0 = 2#64⌝ ∗ m.Heap pa'' sa''
          | _ => ⌜False⌝)
        12 [.int .w64 strPtr', .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)),
            .int .w64 (BitVec.ofNat 64 pairs.length), q1,
            .int .w64 (BitVec.ofNat 64 (pushed + 1)), .int .w64 cstrBufPtr,
            .int .w64 (BitVec.ofNat 64 (16 * pushed)), .int .w64 (cstrBufPtr + 16#64)]) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
      ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 448#64) .full (pairs[pushed]'(by omega)).1 ∗
      ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (pairs[pushed]'(by omega)).2.length) ∗
      ptsToUninit (ab 0 + 464#64) 320 ∗
      ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap') ∗
      ptsToU64 (ab 0 + 792#64) .full strPtr' ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
      ptsToUninit (ab 0 + 808#64) 344 ∗
      ptsTo strPtr' .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsToUninit (strPtr' + BitVec.ofNat 64 (16 * pushed)) (16 * (strCap' - pushed)) ∗
      m.Block strPtr' (16 * strCap') ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa' sa') ⊢
    malBlk m ab tp
      (fun rs => match rs with
        | [.int .w64 r0] =>
          ∃ₛ (pa'' sa'' : Nat),
            ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa'' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa'' ∧
              r0 = 2#64⌝ ∗ m.Heap pa'' sa''
        | _ => ⌜False⌝)
      14 [.int .w64 strPtr', .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)),
          .int .w64 (BitVec.ofNat 64 pairs.length), q1,
          .int .w64 (BitVec.ofNat 64 pushed), .int .w64 cstrBufPtr,
          .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)),
          .int .w64 (BitVec.ofNat 64 (16 * (pushed - 1))),
          .int .w64 (cstrBufPtr + 16#64),
          .int .w64 (BitVec.ofNat 64 (pairs[pushed]'(by omega)).2.length),
          .int .w64 (pairs[pushed]'(by omega)).1] := by
  have hpk_lt : pushed < pairs.length := by omega
  have hpe : pairs.isEmpty = false := by cases pairs <;> simp_all
  have hstr_p : (strPtr' + BitVec.ofNat 64 (16 * pushed)).toNat = strPtr'.toNat + 16 * pushed := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * pushed < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hstr_add16 : strPtr' + BitVec.ofNat 64 (16 * pushed) + 16#64 =
      strPtr' + BitVec.ofNat 64 (16 * (pushed + 1)) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add]
    exact congrArg (strPtr' + BitVec.ofNat 64 ·) (by omega)
  have hsplit_str : ptsToUninit (strPtr' + BitVec.ofNat 64 (16 * pushed)) (16 * (strCap' - pushed)) =
      (ptsToUninit (strPtr' + BitVec.ofNat 64 (16 * pushed)) 8 ∗
        ptsToUninit (strPtr' + BitVec.ofNat 64 (16 * pushed) + 8#64) 8 ∗
        ptsToUninit (strPtr' + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (strCap' - (pushed + 1)))) := by
    have h1 := AtomSep.ptsToUninit_add (addr := strPtr' + BitVec.ofNat 64 (16 * pushed))
      (m := 16) (n := 16 * (strCap' - (pushed + 1))) (by omega)
    have h2 := AtomSep.ptsToUninit_add (addr := strPtr' + BitVec.ofNat 64 (16 * pushed))
      (m := 8) (n := 8) (by omega)
    rw [show 16 * (strCap' - pushed) = 16 + 16 * (strCap' - (pushed + 1)) by omega,
      h1, show BitVec.ofNat 64 16 = 16#64 from rfl, hstr_add16,
      show (16 : Nat) = 8 + 8 from rfl, h2, AtomSep.sepConj_assoc]
  rw [hsplit_str]
  dsimp only [malBlk]
  prog_enter
  prog_steps_block
  have htake_succ : (ptsTo strPtr' .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsTo (strPtr' + BitVec.ofNat 64 (16 * pushed)) .full (leBytes64 pairs[pushed].1) ∗
      ptsTo (strPtr' + BitVec.ofNat 64 (16 * pushed) + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length))) =
      ptsTo strPtr' .full (sliceDescsBytes (pairs.take (pushed + 1))) := by
    have htl : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by
      rw [sliceDescsBytes_length, List.length_take, Nat.min_eq_left (by omega)]
    have hml : (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)).length = 16 := by
      simp
    rw [sliceDescsBytes_take_succ pairs hpk_lt,
      ptsTo_append (by rw [htl, hml]; omega), htl,
      ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len]
  have hp1 : BitVec.ofNat 64 pushed + 1#64 = BitVec.ofNat 64 (pushed + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hbo1 : BitVec.ofNat 64 (16 * (pushed - 1)) + 16#64 = BitVec.ofNat 64 (16 * pushed) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hcb_step : cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 16#64 =
      cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
  rw [hp1, hbo1, hcb_step]
  cases rem' with
  | zero =>
    have hdone : pushed + 1 = pairs.length := by omega
    have hcf : (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length) !=
        cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) = false := by
      rw [hdone]; exact bne_self_eq_false _
    rw [hcf, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    have hcap_f : (BitVec.ofNat 64 strCap' + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : strCap' < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at htn
      omega
    rw [hcap_f, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    have htake_all : pairs.take (pushed + 1) = pairs := List.take_of_length_le (by omega)
    rw [htake_all] at htake_succ
    let stackP : SepProp :=
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
      ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 448#64) .full pairs[pushed].1 ∗
      ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pairs[pushed].2.length) ∗
      ptsToUninit (ab 0 + 464#64) 320 ∗
      ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap') ∗
      ptsToU64 (ab 0 + 792#64) .full strPtr' ∗
      ptsTo (ab 0 + 800#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (pushed + 1)))) ∗
      ptsToUninit (ab 0 + 808#64) 344
    have hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152 := by
      have hw440 : ptsToUninit (ab 0 + 440#64) 24 =
          (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8 ∗ ptsToUninit (ab 0 + 456#64) 8) := by
        have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 16) (by omega)
        have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 448#64) (m := 8) (n := 8) (by omega)
        have ha1 : ab 0 + 440#64 + 8#64 = ab 0 + 448#64 := by rw [BitVec.add_assoc]; rfl
        have ha2 : ab 0 + 448#64 + 8#64 = ab 0 + 456#64 := by rw [BitVec.add_assoc]; rfl
        rw [show (24 : Nat) = 8 + 16 from rfl, h1, ha1, show (16 : Nat) = 8 + 8 from rfl, h2, ha2]
      have hw784 : ptsToUninit (ab 0 + 784#64) 24 =
          (ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8) := by
        have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 784#64) (m := 8) (n := 16) (by omega)
        have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 792#64) (m := 8) (n := 8) (by omega)
        have ha1 : ab 0 + 784#64 + 8#64 = ab 0 + 792#64 := by rw [BitVec.add_assoc]; rfl
        have ha2 : ab 0 + 792#64 + 8#64 = ab 0 + 800#64 := by rw [BitVec.add_assoc]; rfl
        rw [show (24 : Nat) = 8 + 16 from rfl, h1, ha1, show (16 : Nat) = 8 + 8 from rfl, h2, ha2]
      rw [split_frame_argv_collect (ab 0) hab_bnd]
      change stackP ⊢ |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
        ptsToUninit (ab 0 + 440#64) 24 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
        ptsToUninit (ab 0 + 784#64) 24 ∗ ptsToUninit (ab 0 + 808#64) 344)
      rw [hw440, hw784]
      dsimp only [stackP, ProofLib.V4.Val.encodeLE]
      sep_frame
    have hpack : (ptsTo (ab 0 + 800#64) .full
        (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (pushed + 1)))) ∗
        ptsTo (strPtr' + BitVec.ofNat 64 (16 * pushed) + 8#64) .full
          (leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)) ∗
        ptsTo (strPtr' + BitVec.ofNat 64 (16 * pushed)) .full (leBytes64 pairs[pushed].1) ∗
        CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
        ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 448#64) .full pairs[pushed].1 ∗
        ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pairs[pushed].2.length) ∗
        ptsToUninit (ab 0 + 464#64) 320 ∗
        ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap') ∗
        ptsToU64 (ab 0 + 792#64) .full strPtr' ∗
        ptsToUninit (ab 0 + 808#64) 344 ∗
        ptsTo strPtr' .full (sliceDescsBytes (pairs.take pushed)) ∗
        ptsToUninit (strPtr' + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (strCap' - (pushed + 1))) ∗
        m.Block strPtr' (16 * strCap') ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa' sa') ⊢
        (CliArgvCstrsOwn argvPlus8 pairs ∗ stackP ∗
          MainStrVecOwn m.Block strCap' strPtr' pairs ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa' sa') := by
      unfold MainStrVecOwn
      simp only [hpe, Bool.false_eq_true, ↓reduceIte]
      rw [← htake_succ, ← hdone]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hc4', by omega, hcle', hsnz', hsal', hsbnd'⟩ Entails.rfl))))
      dsimp only [stackP]
      sep_frame
    rw [hdone]
    rw [hdone] at hpack
    by_cases hlen2 : pairs.length = 2
    · have h2f : (BitVec.ofNat 64 pairs.length != 2#64) = false := by
        rw [hlen2]; decide
      rw [h2f, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
      refine Entails.trans hpack ?_
      exact mal_dispatch_b40 m ab tp physAvail slotsAvail argvPlus8 cstrBufPtr strPtr' strCap'
        q1 (.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)))
        args pairs pa' sa' stackP hstack hmal hargs_ascii hpairs_bs hlens_lt hargv_bnd
        hlen2 (by omega) (by omega) hab_bnd
    · have h2t : (BitVec.ofNat 64 pairs.length != 2#64) = true := by
        rw [bne_iff_ne]; intro heq
        have htn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64)] at htn
        exact hlen2 htn
      rw [h2t, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
      refine Entails.trans hpack ?_
      exact mal_dispatch_b20 m ab tp physAvail slotsAvail argvPlus8 cstrBufPtr strPtr' strCap'
        q1 args pairs pa' sa' stackP hstack hmal hargs_ascii hpairs_bs hn_le hlens_lt hargv_bnd
        (by omega) (by omega) hab_bnd
  | succ rem'' =>
    have hneq_t : (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length) !=
        cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) = true := by
      rw [bne_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * pairs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * (pushed + 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      omega
    rw [hneq_t, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    refine Entails.trans ?_ (hrec (by omega))
    rw [← htake_succ]
    change ptsTo (ab 0 + 800#64) .full (leBytes64 (BitVec.ofNat 64 (pushed + 1))) ∗ _ ⊢ _
    sep_frame

private theorem mal_push_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (argvPlus8 cstrBufPtr : BitVec 64) (q1 : Val)
    (args : List String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (strPtr : BitVec 64) (strCap pushed pa sa : Nat) (w0 w1 w2 : BitVec 64)
    (hmal : ArgvShapeOk args = false)
    (hargs_ascii : ∀ s ∈ args, PrintableAsciiArg s)
    (hpairs_bs : pairs.map Prod.snd = args.map bytesOfString)
    (hn_le : pairs.length ≤ 2048)
    (hlens_lt : ∀ p ∈ pairs, p.2.length < 2 ^ 64)
    (hlens_63 : ∀ p ∈ pairs, p.2.length < 2 ^ 63)
    (hargv_bnd : argvPlus8.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hpushed_ge : 1 ≤ pushed) (hpushed_lt : pushed < pairs.length)
    (hcap_ge : 4 ≤ strCap) (hcap_pushed : pushed ≤ strCap) (hcap_le : strCap ≤ 4096)
    (hstr_nz : strPtr ≠ 0#64) (hstr_al : strPtr.toNat % 16 = 0)
    (hstr_bnd : strPtr.toNat + 16 * strCap ≤ 2 ^ 64)
    (hcb_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hpa : physAvail - MAIN_MALFORMED_PHYS + remArgvGrowSteps pairs.length strCap * IO_STEP_PHYS ≤ pa)
    (hsa : slotsAvail - MAIN_MALFORMED_SLOTS + remArgvGrowSteps pairs.length strCap * IO_STEP_SLOTS ≤ sa)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗
      ptsToU64 (ab 0) .full 0#64 ∗
      ptsToUninit (ab 0 + 8#64) 432 ∗
      ptsToU64 (ab 0 + 440#64) .full w0 ∗
      ptsToU64 (ab 0 + 448#64) .full w1 ∗
      ptsToU64 (ab 0 + 456#64) .full w2 ∗
      ptsToUninit (ab 0 + 464#64) 320 ∗
      ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap) ∗
      ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
      ptsToUninit (ab 0 + 808#64) 344 ∗
      ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (strCap - pushed)) ∗
      m.Block strPtr (16 * strCap) ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
      malBlk m ab tp
        (fun rs => match rs with
          | [.int .w64 r0] =>
            ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝)
        12 [.int .w64 strPtr, .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)),
            .int .w64 (BitVec.ofNat 64 pairs.length), q1,
            .int .w64 (BitVec.ofNat 64 pushed), .int .w64 cstrBufPtr,
            .int .w64 (BitVec.ofNat 64 (16 * (pushed - 1))), .int .w64 (cstrBufPtr + 16#64)] := by
  suffices hgen : ∀ rem pushed strCap strPtr pa sa w0 w1 w2,
      pushed + rem = pairs.length → 0 < rem → 1 ≤ pushed →
      4 ≤ strCap → pushed ≤ strCap → strCap ≤ 4096 →
      strPtr ≠ 0#64 → strPtr.toNat % 16 = 0 → strPtr.toNat + 16 * strCap ≤ 2 ^ 64 →
      physAvail - MAIN_MALFORMED_PHYS + remArgvGrowSteps pairs.length strCap * IO_STEP_PHYS ≤ pa →
      slotsAvail - MAIN_MALFORMED_SLOTS + remArgvGrowSteps pairs.length strCap * IO_STEP_SLOTS ≤ sa →
      (CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsToU64 (ab 0) .full 0#64 ∗
        ptsToUninit (ab 0 + 8#64) 432 ∗
        ptsToU64 (ab 0 + 440#64) .full w0 ∗
        ptsToU64 (ab 0 + 448#64) .full w1 ∗
        ptsToU64 (ab 0 + 456#64) .full w2 ∗
        ptsToUninit (ab 0 + 464#64) 320 ∗
        ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap) ∗
        ptsToU64 (ab 0 + 792#64) .full strPtr ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
        ptsToUninit (ab 0 + 808#64) 344 ∗
        ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (strCap - pushed)) ∗
        m.Block strPtr (16 * strCap) ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa) ⊢
        malBlk m ab tp
          (fun rs => match rs with
            | [.int .w64 r0] =>
              ∃ₛ (pa' sa' : Nat),
                ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                  r0 = 2#64⌝ ∗ m.Heap pa' sa'
            | _ => ⌜False⌝)
          12 [.int .w64 strPtr, .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)),
              .int .w64 (BitVec.ofNat 64 pairs.length), q1,
              .int .w64 (BitVec.ofNat 64 pushed), .int .w64 cstrBufPtr,
              .int .w64 (BitVec.ofNat 64 (16 * (pushed - 1))), .int .w64 (cstrBufPtr + 16#64)] from
    hgen (pairs.length - pushed) pushed strCap strPtr pa sa w0 w1 w2
      (by omega) (by omega) hpushed_ge hcap_ge hcap_pushed hcap_le hstr_nz hstr_al hstr_bnd hpa hsa
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ hpos; omega
  | succ rem' ih =>
    intro pushed strCap strPtr pa sa w0 w1 w2 hrem _ hp_ge hc4 hpc hcle hsnz hsal hsbnd hpa' hsa'
    have hpk_lt : pushed < pairs.length := by omega
    have hpe : pairs.isEmpty = false := by cases pairs <;> simp_all
    have hargs_len : args.length = pairs.length := by
      have h := congrArg List.length hpairs_bs; simp at h; omega
    have hap_lt : pushed < args.length := by omega
    have hpk_bs : pairs[pushed].2 = bytesOfString args[pushed] := by
      have h := congrArg (fun l => l[pushed]?) hpairs_bs
      simp [hpk_lt, hap_lt] at h; exact h
    have hpk_ascii : PrintableAsciiArg args[pushed] :=
      hargs_ascii args[pushed] (List.getElem_mem hap_lt)
    have hutf8 : utf8Validate pairs[pushed].2 = none := by
      rw [hpk_bs]; exact (printableAsciiArg_bytesOfString hpk_ascii).2.2.2.2
    have hcb_off : (cstrBufPtr + 16#64) + BitVec.ofNat 64 (16 * (pushed - 1)) =
        cstrBufPtr + BitVec.ofNat 64 (16 * pushed) := by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add]
      exact congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
    have hcb_split : ptsTo cstrBufPtr .full (sliceDescsBytes pairs) =
        (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full pairs[pushed].1 ∗
          ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full
            (BitVec.ofNat 64 pairs[pushed].2.length) ∗
          ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full
            (sliceDescsBytes (pairs.drop (pushed + 1)))) := by
      have htake_len : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by
        rw [sliceDescsBytes_length, List.length_take, Nat.min_eq_left (by omega)]
      have hdrop_len : (sliceDescsBytes (pairs.drop (pushed + 1))).length =
          16 * (pairs.length - (pushed + 1)) := by
        rw [sliceDescsBytes_length, List.length_drop]
      have hcb_p : (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)).toNat = cstrBufPtr.toNat + 16 * pushed := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * pushed < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have hadd16' : cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 16#64 =
          cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)) := by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          ← BitVec.ofNat_add]
        exact congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
      have hmid_len : (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)).length = 16 := by
        simp
      rw [sliceDescsBytes_split_at pairs hpk_lt,
        ptsTo_append (by simp only [List.length_append, htake_len, hmid_len]; omega),
        List.length_append, htake_len, hmid_len,
        show 16 * pushed + 16 = 16 * (pushed + 1) by omega,
        ptsTo_append (by simp only [htake_len, hmid_len]; omega),
        htake_len,
        ptsTo_append (by simp only [leBytes64_len]; omega),
        leBytes64_len, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      rfl
    have hab440_toNat : (ab 0 + 440#64).toNat = (ab 0).toNat + 440 := by
      rw [BitVec.toNat_add, show (440#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hab440_nz : (ab 0 + 440#64) ≠ 0#64 := by
      intro h0; have htn : (ab 0 + 440#64).toNat = 0 := by rw [h0]; rfl
      omega
    have hab440_al : (ab 0 + 440#64).toNat % 8 = 0 := by omega
    have hab440_bnd : (ab 0 + 440#64).toNat + 24 ≤ 2 ^ 64 := by omega
    have hab784_bnd : (ab 0 + 784#64).toNat + 16 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (784#64 : BitVec 64).toNat = 784 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hslice := cliArgvCstrsOwn_slice_ptsTo hpk_lt hargv_bnd
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hslice)) ?_
    refine Entails.trans (by sep_frame : ((CliArgvCstrsOwn argvPlus8 pairs ∗
        (⌜pairs[pushed].1 ≠ 0#64 ∧ 0#8 ∉ pairs[pushed].2 ∧
          pairs[pushed].1.toNat + pairs[pushed].2.length < 2 ^ 64⌝ ∗
          ptsTo pairs[pushed].1 .discarded pairs[pushed].2)) ∗
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
          ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗
          ptsToU64 (ab 0 + 456#64) .full w2 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
          ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap) ∗
          ptsToU64 (ab 0 + 792#64) .full strPtr ∗
          ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
          ptsToUninit (ab 0 + 808#64) 344 ∗
          ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (strCap - pushed)) ∗
          m.Block strPtr (16 * strCap) ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa)) ⊢
        ⌜pairs[pushed].1 ≠ 0#64 ∧ 0#8 ∉ pairs[pushed].2 ∧
          pairs[pushed].1.toNat + pairs[pushed].2.length < 2 ^ 64⌝ ∗
        (CliArgvCstrsOwn argvPlus8 pairs ∗ ptsTo pairs[pushed].1 .discarded pairs[pushed].2 ∗
          ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
          ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗
          ptsToU64 (ab 0 + 456#64) .full w2 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
          ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap) ∗
          ptsToU64 (ab 0 + 792#64) .full strPtr ∗
          ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
          ptsToUninit (ab 0 + 808#64) 344 ∗
          ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (strCap - pushed)) ∗
          m.Block strPtr (16 * strCap) ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa)) ?_
    apply pure_sepConj_elim_left; intro ⟨hp_nz, _, hp_bnd⟩
    unfold MainCstrBufOwn
    simp only [hpe, Bool.false_eq_true, ↓reduceIte]
    rw [hcb_split]
    dsimp only [malBlk]
    prog_enter
    prog_steps_block
    rw [hcb_off]
    have hw3 : ptsToUninit (ab 0 + 440#64) 24 =
        (ptsToUninit (ab 0 + 440#64) 8 ∗
          ptsToUninit (ab 0 + 448#64) 8 ∗
          ptsToUninit (ab 0 + 456#64) 8) := by
      have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 16) (by omega)
      have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 448#64) (m := 8) (n := 8) (by omega)
      have ha1 : ab 0 + 440#64 + 8#64 = ab 0 + 448#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : ab 0 + 448#64 + 8#64 = ab 0 + 456#64 := by rw [BitVec.add_assoc]; rfl
      rw [show (24 : Nat) = 8 + 16 from rfl, h1, ha1, show (16 : Nat) = 8 + 8 from rfl, h2, ha2]
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd rfl
      (malCall_fromUtf8 m pairs[pushed].1 (ab 0 + 440#64) pairs[pushed].2)
      (xs := [pairs[pushed].1, BitVec.ofNat 64 pairs[pushed].2.length])
      (sretPtr := ab 0 + 440#64)
      (F := CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
        ptsToUninit (ab 0 + 464#64) 320 ∗
        ptsToU64 (ab 0 + 784#64) .full (BitVec.ofNat 64 strCap) ∗
        ptsToU64 (ab 0 + 792#64) .full strPtr ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
        ptsToUninit (ab 0 + 808#64) 344 ∗
        ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (strCap - pushed)) ∗
        m.Block strPtr (16 * strCap) ∗
        (⌜cstrBufPtr ≠ 0#64 ∧ cstrBufPtr.toNat % 16 = 0 ∧
          cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64⌝ ∗
          (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
            ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full pairs[pushed].1 ∗
            ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full
              (BitVec.ofNat 64 pairs[pushed].2.length) ∗
            ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full
              (sliceDescsBytes (pairs.drop (pushed + 1)))) ∗
          m.Block cstrBufPtr (16 * pairs.length)) ∗ m.Heap pa sa) rfl rfl ?_ ?_
    · refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hp_nz, by omega, hab440_nz, hab440_al, hab440_bnd,
          hlens_63 pairs[pushed] (List.getElem_mem hpk_lt)⟩
          Entails.rfl)))
      rw [hw3]
      sep_frame
    · rw [hutf8]
      unfold FromUtf8ResultOwn
      dsimp only
      have h448 : ab 0 + 440#64 + 8#64 = ab 0 + 448#64 := by rw [BitVec.add_assoc]; rfl
      have h456 : ab 0 + 440#64 + 16#64 = ab 0 + 456#64 := by rw [BitVec.add_assoc]; rfl
      rw [h448, h456]
      prog_steps_block
      prog_branch_false
      prog_enter
      prog_steps_block
      by_cases hfull : pushed = strCap
      · prog_branch_true
        prog_enter; prog_steps_block
        have hnewCap_eq : rawVecGrowCapGen 16 strCap ((BitVec.ofNat 64 pushed).toNat + (1#64 : BitVec 64).toNat) = 2 * strCap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl, hfull]
          exact rawVecGrowCapGen_argv hc4
        have hstep_grow := remArgvGrowSteps_step (cap := strCap) (maxLen := pairs.length)
          (newCap := 2 * strCap) hn_le hc4 (by omega) (Nat.le_refl _)
        have hnewCap_le : 2 * strCap ≤ 4096 := by omega
        have hreq_le_cap : 16 * (2 * strCap) ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
        have hrealloc_p_le : reallocPhysCost (16 * (2 * strCap)) ≤ IO_STEP_PHYS :=
          reallocPhysCost_le_io_step hreq_le_cap
        have hrealloc_s_le : reallocSlotsCost (16 * (2 * strCap)) ≤ IO_STEP_SLOTS :=
          reallocSlotsCost_le_io_step (16 * (2 * strCap))
        have hrealloc_p : reallocPhysCost (16 * (2 * strCap)) ≤ pa := by
          have : 1 ≤ remArgvGrowSteps pairs.length strCap := by omega
          have : IO_STEP_PHYS ≤ remArgvGrowSteps pairs.length strCap * IO_STEP_PHYS :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hrealloc_s : reallocSlotsCost (16 * (2 * strCap)) ≤ sa := by
          have : 1 ≤ remArgvGrowSteps pairs.length strCap := by omega
          have : IO_STEP_SLOTS ≤ remArgvGrowSteps pairs.length strCap * IO_STEP_SLOTS :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        have htake_len : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by
          rw [sliceDescsBytes_length, List.length_take, Nat.min_eq_left (by omega)]
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
          (malCall_doReserve m (ab 0 + 784#64) strPtr strCap (sliceDescsBytes (pairs.take pushed)) pa sa)
          (xs := [ab 0 + 784#64, BitVec.ofNat 64 pushed, 1#64, 8#64, 16#64])
          (F := ptsTo pairs[pushed].1 .discarded pairs[pushed].2 ∗
            CliArgvCstrsOwn argvPlus8 pairs ∗
            ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
            ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 448#64) .full pairs[pushed].1 ∗
            ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pairs[pushed].2.length) ∗
            ptsToUninit (ab 0 + 464#64) 320 ∗
            ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
            ptsToUninit (ab 0 + 808#64) 344 ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs) rfl rfl ?_ ?_
        · dsimp only
          rw [hnewCap_eq]
          have h792 : ab 0 + 784#64 + 8#64 = ab 0 + 792#64 := by rw [BitVec.add_assoc]; rfl
          rw [h792, htake_len]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨rfl, hab784_bnd, rfl, rfl, by omega, hsnz, by omega,
              by dsimp [MAX_MALLOC_REQ]; omega, hrealloc_p, hrealloc_s⟩ Entails.rfl))
          unfold MainCstrBufOwn
          simp only [hpe, Bool.false_eq_true, ↓reduceIte]
          rw [hcb_split]
          have hsub0 : 16 * strCap - 16 * pushed = 16 * (strCap - pushed) := by omega
          rw [hsub0]
          sep_frame
        · dsimp only
          rw [hnewCap_eq]
          have h792 : ab 0 + 784#64 + 8#64 = ab 0 + 792#64 := by rw [BitVec.add_assoc]; rfl
          rw [h792, htake_len]
          rw [AtomSep.sepExists_sepConj_left]
          apply sepExists_elim; intro newPtr
          rw [AtomSep.sepConj_assoc]
          apply pure_sepConj_elim_left; intro ⟨hnnz, hnal, hnbnd⟩
          prog_steps_block
          have hsub' : 16 * (2 * strCap) - 16 * pushed = 16 * (2 * strCap - pushed) := by omega
          rw [hsub']
          have hpa_next : physAvail - MAIN_MALFORMED_PHYS +
              remArgvGrowSteps pairs.length (2 * strCap) * IO_STEP_PHYS ≤
              pa - reallocPhysCost (16 * (2 * strCap)) := by
            have hmul : (remArgvGrowSteps pairs.length (2 * strCap) + 1) * IO_STEP_PHYS ≤
                remArgvGrowSteps pairs.length strCap * IO_STEP_PHYS :=
              Nat.mul_le_mul_right _ hstep_grow
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          have hsa_next : slotsAvail - MAIN_MALFORMED_SLOTS +
              remArgvGrowSteps pairs.length (2 * strCap) * IO_STEP_SLOTS ≤
              sa - reallocSlotsCost (16 * (2 * strCap)) := by
            have hmul : (remArgvGrowSteps pairs.length (2 * strCap) + 1) * IO_STEP_SLOTS ≤
                remArgvGrowSteps pairs.length strCap * IO_STEP_SLOTS :=
              Nat.mul_le_mul_right _ hstep_grow
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          refine Entails.trans ?_ (mal_push_b14 m ab tp physAvail slotsAvail argvPlus8 cstrBufPtr q1
            args pairs pushed rem' (2 * strCap) newPtr
            (pa - reallocPhysCost (16 * (2 * strCap)))
            (sa - reallocSlotsCost (16 * (2 * strCap)))
            hmal hargs_ascii hpairs_bs hn_le hlens_lt hargv_bnd hrem hp_ge
            (by omega) (by omega) hnewCap_le hnnz hnal hnbnd hcb_bnd hpa_next hsa_next
            hab_bnd (fun hrem_pos => by
              have hbo_eq : 16 * (pushed + 1 - 1) = 16 * pushed := by omega
              rw [← hbo_eq]
              exact ih (pushed + 1) (2 * strCap) newPtr
                (pa - reallocPhysCost (16 * (2 * strCap)))
                (sa - reallocSlotsCost (16 * (2 * strCap)))
                0#64 pairs[pushed].1 (BitVec.ofNat 64 pairs[pushed].2.length)
                (by omega) hrem_pos (by omega) (by omega) (by omega) hnewCap_le hnnz hnal hnbnd
                hpa_next hsa_next))
          sep_frame
      · prog_branch_false
        refine Entails.trans ?_ (mal_push_b14 m ab tp physAvail slotsAvail argvPlus8 cstrBufPtr q1
          args pairs pushed rem' strCap strPtr pa sa
          hmal hargs_ascii hpairs_bs hn_le hlens_lt hargv_bnd hrem hp_ge
          hc4 (by omega) hcle hsnz hsal hsbnd hcb_bnd hpa' hsa' hab_bnd (fun hrem_pos => by
            have hbo_eq : 16 * (pushed + 1 - 1) = 16 * pushed := by omega
            rw [← hbo_eq]
            exact ih (pushed + 1) strCap strPtr pa sa
              0#64 pairs[pushed].1 (BitVec.ofNat 64 pairs[pushed].2.length)
              (by omega) hrem_pos (by omega) hc4 (by omega) hcle hsnz hsal hsbnd hpa' hsa'))
        unfold MainCstrBufOwn
        simp only [hpe, Bool.false_eq_true, ↓reduceIte]
        rw [hcb_split]
        sep_frame

/-- ProofLib V5 correctness theorem for malformed `argv` rejection (`exit 2`) in `main`. -/
theorem cli_exec_main_malformed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    (argv0Ptr : BitVec 64)
    (args : List String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (cliMainMalformedSpec m rstk argv0Ptr args pairs physAvail slotsAvail) .sysv := by
  have haddr_eq : (malExt m).symAddr ENTRY_SYM = pl.atomAddr mainAtom.id := by
    simp [malExt, malBaseEnv, mainSymAddr, mainTargetRef]
  rw [← haddr_eq]
  refine abiCallOk_of_wpProgCall_gpr (P := malProg) (ext := malExt m)
    (stackOf := malStackOf m rstk) (sym := ENTRY_SYM) (ccId := 0) (nArgs := 2) (nRets := 1)
    (tp := 0#64)
    (abiSpec := cliMainMalformedSpec m rstk argv0Ptr args pairs physAvail slotsAvail)
    (malLinked deps) rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ x1 = argv0Ptr ∧ pairs.length = args.length ∧
          (∀ k (hk : k < pairs.length) (hk' : k < args.length), pairs[k].2 = bytesOfString args[k]) ∧
          (∀ a ∈ args, PrintableAsciiArg a) ∧ ArgvFitsInitialStack args ∧ ArgvShapeOk args = false ∧
          (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
          MAIN_MALFORMED_PHYS ≤ physAvail ∧ MAIN_MALFORMED_SLOTS ≤ slotsAvail⌝ ∗
        CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ∃ₛ (pa' sa' : Nat),
          ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
            r0 = 2#64⌝ ∗ m.Heap pa' sa'
      | _ => ⌜False⌝)
    (fun rb => by
      dsimp only [cliMainMalformedSpec, aapcs64GprVals]
      exact Entails.rfl)
    (fun rb rb' => by
      dsimp only [cliMainMalformedSpec, aapcs64GprVals]
      exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (sepConj_elim_right _ _) ?_
  apply pure_sepConj_elim_left
  intro ⟨hx0, hx1, hlen_eq, hpair_k, hargs_ascii, hfit, hmal, hargv8_bnd, hphys, hslots⟩
  subst x0; subst x1
  have hpairs_bs : pairs.map Prod.snd = args.map bytesOfString := by
    apply List.ext_getElem (by simp [hlen_eq])
    intro k hk1 hk2
    simp only [List.getElem_map]
    exact hpair_k k (by simpa using hk1) (by simpa using hk2)
  have hfit_props := argvFitsInitialStack_count_and_len hfit
  have hn_le : pairs.length ≤ 2048 := by omega
  have hlens_63 : ∀ p ∈ pairs, p.2.length < 2 ^ 63 := by
    intro p hp
    have hmem : p.2 ∈ pairs.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hpairs_bs] at hmem
    rcases List.mem_map.mp hmem with ⟨s, hs, hbs⟩
    rw [← hbs]
    have hfit_s := hfit_props.2 s hs
    omega
  have hlens_lt : ∀ p ∈ pairs, p.2.length < 2 ^ 64 := fun p hp => by
    have := hlens_63 p hp; omega
  prog_inline
  intro ab hab_pred
  have hab_al : (ab 0).toNat % 16 = 0 := by
    rcases hab_pred with ⟨sp0, hsp0_al, hab_eq⟩
    rw [hab_eq]
    have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 cliMain_hints.frameSize cliMain_hints.chunks 0 =
        sp0 + BitVec.ofNat 64 (2 ^ 64 - 1248) := by
      dsimp [ProofLib.Arm64.V4.frameChunksAb, cliMain_hints, ProofLib.Arm64.V4.frameChunkAllocaOff,
        ProofLib.Arm64.V4.frameChunksAbOffsetAux, ProofLib.Arm64.V4.frameChunksLocalBaseOff]
      rfl
    rw [h0, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsp := sp0.isLt
    omega
  have halloc_eq : cliMain_l2.allocas = [{ size := 1152, align := 16 }] := by decide
  have hma_unfold : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliMain_l2.allocas ab =
      (⌜(ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1152 ∗ emp) := by
    rw [halloc_eq, ProofLib.Core.V5.midAllocaRes_singleton]; rfl
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hma_unfold)) ?_
  refine Entails.trans (by sep_frame : ((CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap physAvail slotsAvail) ∗
      (⌜(ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1152 ∗ emp)) ⊢
      ⌜(ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 1152 ∗ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap physAvail slotsAvail)) ?_
  apply pure_sepConj_elim_left; intro hab_bnd
  have hpost_eq : (fun rets =>
      |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliMain_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 1 rets (fun rs => match rs with
          | [r0] => ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝))) =
      (fun rs =>
        |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗
          match rs with
          | [.int .w64 r0] => ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝)) := by
    funext rs
    rcases rs with _ | ⟨v0, _ | _⟩
    · rfl
    · cases v0 with
      | int w _ => cases w <;> rfl
      | _ => rfl
    · cases v0 with
      | int w _ => cases w <;> rfl
      | _ => rfl
  rw [show (List.map (Val.int .w64) [BitVec.ofNat 64 (pairs.length + 1), argv0Ptr]) =
      [.int .w64 (BitVec.ofNat 64 (pairs.length + 1)), .int .w64 argv0Ptr] from rfl]
  dsimp only [ProofLib.V4.wpFnTerm]
  rw [hpost_eq]
  rw [split_frame_argv_collect (ab 0) hab_bnd]
  prog_enter
  prog_steps_block
  have hsext_argc :
      (BitVec.ofNat 64 (pairs.length + 1) <<< 32).sshiftRight 32 =
        BitVec.ofNat 64 (pairs.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : pairs.length + 1 < 2 ^ 31 := by omega
    have hshl_nat : ((BitVec.ofNat 64 (pairs.length + 1)) <<< 32).toNat = (pairs.length + 1) * 2 ^ 32 := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : pairs.length + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hmsb : ((BitVec.ofNat 64 (pairs.length + 1)) <<< 32).msb = false := by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega
    simp only [BitVec.toNat_sshiftRight, hmsb, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, hshl_nat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : pairs.length + 1 < 2 ^ 64)]
    omega
  rw [hsext_argc]
  have hargc_nz : (BitVec.ofNat 64 (pairs.length + 1) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pairs.length + 1 < 2 ^ 64)] at htn
    omega
  have hsub1 : BitVec.ofNat 64 (pairs.length + 1) - 1#64 = BitVec.ofNat 64 pairs.length := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 (pairs.length + 1)).toNat = pairs.length + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : (BitVec.ofNat 64 pairs.length).toNat = pairs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, h1, h2, show (1#64 : BitVec 64).toNat = 1 from rfl]
    omega
  have hlshr60 : BitVec.ofNat 64 pairs.length >>> 60 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64)]
    omega
  have hshl4 : BitVec.ofNat 64 pairs.length <<< 4 = BitVec.ofNat 64 (16 * pairs.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pairs.length * 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * pairs.length < 2 ^ 64)]
    omega
  have hno_ovf : (BitVec.ofNat 64 (16 * pairs.length)).toNat < (0x7ffffffffffffff8#64 : BitVec 64).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * pairs.length < 2 ^ 64)]
    change 16 * pairs.length < 0x7ffffffffffffff8
    omega
  have hnot_uge : BitVec.ule 0x7ffffffffffffff8#64 (BitVec.ofNat 64 (16 * pairs.length)) = false := by
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
    intro hle
    exact Nat.not_le_of_gt hno_ovf hle
  have hnot_eq_ovf : (BitVec.ofNat 64 (16 * pairs.length) == 0x7ffffffffffffff8#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    exact Nat.ne_of_lt hno_ovf (congrArg BitVec.toNat heq)
  rw [hargc_nz, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, hsub1, hlshr60, hshl4,
    beq_self_eq_true, hnot_eq_ovf, hnot_uge]
  rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
  rw [show (false && !if true = true then false else false) = false from rfl,
    ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  prog_enter; prog_steps_block
  by_cases hn0 : pairs.length = 0
  · have h0t : (BitVec.ofNat 64 (16 * pairs.length) == 0#64) = true := by rw [hn0]; rfl
    rw [h0t, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    prog_enter; prog_steps_block
    have hlt2 : BitVec.ule 2#32 (BitVec.truncate 32 (BitVec.ofNat 64 (pairs.length + 1))) = false := by
      rw [hn0]; decide
    rw [hlt2, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    let stackP : SepProp :=
      ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
      ptsToUninit (ab 0 + 0x1b8#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
      ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344
    have hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152 := by
      rw [split_frame_argv_collect (ab 0) hab_bnd]
      dsimp only [stackP]; sep_frame
    have hpe_t : pairs.isEmpty = true := by
      cases pairs with
      | nil => rfl
      | cons _ _ => simp at hn0
    have hzero_bv : (0#64 : BitVec 64) = BitVec.ofNat 64 pairs.length := by rw [hn0]
    have hdisp := mal_dispatch_b20 m ab 0#64 physAvail slotsAvail (argv0Ptr + 8#64)
      8#64 8#64 0 (.int .w64 (ab 0 + 1152#64)) args pairs physAvail slotsAvail stackP hstack
      hmal hargs_ascii hpairs_bs hn_le hlens_lt hargv8_bnd (by omega) (by omega) hab_bnd
    rw [← hzero_bv] at hdisp
    refine Entails.trans ?_ hdisp
    unfold MainStrVecOwn MainCstrBufOwn
    simp only [hpe_t, ↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left (⟨trivial, trivial⟩ : True ∧ True)
        (pure_sepConj_intro_left (trivial : True) Entails.rfl))))
    dsimp only [stackP]
    sep_frame
  · have hne0 : (BitVec.ofNat 64 (16 * pairs.length) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * pairs.length < 2 ^ 64)] at htn
      omega
    rw [hne0, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (malCall_noAllocShim m)
      (xs := []) (F := _) rfl rfl (by rw [AtomSep.emp_sepConj]; exact Entails.rfl) ?_
    rw [AtomSep.emp_sepConj]
    prog_steps_block
    have hcb_req_le : 16 * pairs.length ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
    have hcb_phys_le : mallocPhysCost (16 * pairs.length) ≤ IO_STEP_PHYS :=
      mallocPhysCost_le_io_step hcb_req_le
    have hcb_slots_le : mallocSlotsCost (16 * pairs.length) ≤ IO_STEP_SLOTS :=
      mallocSlotsCost_le_io_step (16 * pairs.length)
    have hcb_phys : mallocPhysCost (16 * pairs.length) ≤ physAvail := by
      dsimp [MAIN_MALFORMED_PHYS] at hphys; omega
    have hcb_slots : mallocSlotsCost (16 * pairs.length) ≤ slotsAvail := by
      dsimp [MAIN_MALFORMED_SLOTS] at hslots; omega
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (malCall_alloc m physAvail slotsAvail)
      (xs := [BitVec.ofNat 64 (16 * pairs.length), 8#64])
      (F := ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
        ptsToUninit (ab 0 + 0x1b8#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
        ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
        CliArgvCstrsOwn (argv0Ptr + 8#64) pairs) rfl rfl ?_ ?_
    · dsimp only
      have hcb_toNat : (BitVec.ofNat 64 (16 * pairs.length)).toNat = 16 * pairs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hcb_toNat]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega,
          Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          by change 8 ≤ 16 * pairs.length; omega, hcb_phys, hcb_slots⟩ Entails.rfl))
      sep_frame
    · intro cstrBufPtr
      dsimp only
      have hcb_toNat : (BitVec.ofNat 64 (16 * pairs.length)).toNat = 16 * pairs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hcb_toNat, AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; intro ⟨hcb_nz, hcb_al, hcb_bnd⟩
      prog_steps_block
      have hcb_nz_beq : (cstrBufPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hcb_nz
      rw [hcb_nz_beq, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
      prog_enter; prog_steps_block
      have hnot_lt2 : BitVec.ult (BitVec.truncate 32 (BitVec.ofNat 64 (pairs.length + 1))) 2#32 = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
        intro hlt
        have htn : (BitVec.truncate 32 (BitVec.ofNat 64 (pairs.length + 1))).toNat = pairs.length + 1 := by
          rw [show BitVec.truncate 32 (BitVec.ofNat 64 (pairs.length + 1)) =
              BitVec.setWidth 32 (BitVec.ofNat 64 (pairs.length + 1)) from rfl,
            BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pairs.length + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)]
        have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
        omega
      rw [hnot_lt2, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
      prog_enter; prog_steps_block
      rw [hsub1]
      have hloop := mal_strlen_loop m ab 0#64
        (fun rs => match rs with
          | [.int .w64 r0] =>
            ∃ₛ (pa' sa' : Nat),
              ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                r0 = 2#64⌝ ∗ m.Heap pa' sa'
          | _ => ⌜False⌝)
        (argv0Ptr + 8#64) cstrBufPtr
        (.int .w64 (BitVec.ofNat 64 pairs.length)) (.int .w64 (ab 0 + 1152#64))
        pairs 0
        (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
          ptsToUninit (ab 0 + 0x1b8#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
          ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
          m.Block cstrBufPtr (16 * pairs.length) ∗
          m.Heap (physAvail - mallocPhysCost (16 * pairs.length))
            (slotsAvail - mallocSlotsCost (16 * pairs.length)))
        (by omega) hn_le hargv8_bnd hcb_bnd
      have hcb_zero : cstrBufPtr + BitVec.ofNat 64 (16 * 0) = cstrBufPtr := by simp
      have hsub0 : pairs.length - 0 = pairs.length := Nat.sub_zero _
      have hzero0 : BitVec.ofNat 64 0 = 0#64 := rfl
      rw [hcb_zero, hsub0, hzero0, List.drop_zero] at hloop
      refine Entails.trans ?_ (hloop ?_)
      · sep_frame
      · have h0_lt : 0 < pairs.length := by omega
        have hpe_f : pairs.isEmpty = false := by
          cases pairs with
          | nil => simp at h0_lt
          | cons _ _ => rfl
        have ha0_lt : 0 < args.length := by omega
        have hp0_bs : pairs[0].2 = bytesOfString args[0] := by
          have h := congrArg (fun l => l[0]?) hpairs_bs
          simp [h0_lt, ha0_lt] at h; exact h
        have hp0_utf8 : utf8Validate pairs[0].2 = none := by
          rw [hp0_bs]; exact (printableAsciiArg_bytesOfString (hargs_ascii args[0] (List.getElem_mem ha0_lt))).2.2.2.2
        have hcb_head : ptsTo cstrBufPtr .full (sliceDescsBytes pairs) =
            (ptsToU64 cstrBufPtr .full pairs[0].1 ∗
              ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
              ptsTo (cstrBufPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1))) := by
          have hdl : (sliceDescsBytes (pairs.drop 1)).length = 16 * (pairs.length - 1) := by
            rw [sliceDescsBytes_length, List.length_drop]
          rw [sliceDescsBytes_head_drop1 h0_lt,
            ptsTo_append (by simp only [List.length_append, leBytes64_len]; omega),
            ptsTo_append (by simp only [leBytes64_len]; omega)]
          simp only [leBytes64_len]
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]
          rfl
        have hab440_toNat : (ab 0 + 440#64).toNat = (ab 0).toNat + 440 := by
          rw [BitVec.toNat_add, show (440#64 : BitVec 64).toNat = 440 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hab440_nz : (ab 0 + 440#64) ≠ 0#64 := by
          intro h0; have htn : (ab 0 + 440#64).toNat = 0 := by rw [h0]; rfl
          omega
        have hslice0 := cliArgvCstrsOwn_slice_ptsTo h0_lt hargv8_bnd
        refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hslice0)) ?_
        rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
        refine Entails.trans (sepConj_mono_right _ (by rw [← AtomSep.sepConj_assoc]; exact Entails.rfl)) ?_
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_left_comm _ _ _)) ?_
        rw [AtomSep.sepConj_assoc]
        apply pure_sepConj_elim_left; intro ⟨hp0_nz, _, hp0_bnd⟩
        rw [hcb_head]
        dsimp only [malBlk]
        prog_enter; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
          (malCall_fromUtf8 m pairs[0].1 (ab 0 + 440#64) pairs[0].2)
          (xs := [pairs[0].1, BitVec.ofNat 64 pairs[0].2.length])
          (sretPtr := ab 0 + 440#64)
          (F := CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗
            ptsToU64 cstrBufPtr .full pairs[0].1 ∗
            ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
            ptsTo (cstrBufPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1)) ∗
            ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
            ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
            ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
            m.Block cstrBufPtr (16 * pairs.length) ∗
            m.Heap (physAvail - mallocPhysCost (16 * pairs.length))
              (slotsAvail - mallocSlotsCost (16 * pairs.length))) rfl rfl ?_ ?_
        · dsimp only
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, hp0_nz, by omega, hab440_nz, by omega, by omega,
              hlens_63 pairs[0] (List.getElem_mem h0_lt)⟩ Entails.rfl))
          sep_frame
        · rw [hp0_utf8]
          unfold FromUtf8ResultOwn; dsimp only
          have h448 : ab 0 + 440#64 + 8#64 = ab 0 + 448#64 := by rw [BitVec.add_assoc]; rfl
          have h456 : ab 0 + 440#64 + 16#64 = ab 0 + 456#64 := by rw [BitVec.add_assoc]; rfl
          rw [h448, h456]
          prog_steps_block
          prog_enter; prog_steps_block
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (malCall_noAllocShim m)
            (xs := []) (F := _) rfl rfl (by rw [AtomSep.emp_sepConj]; exact Entails.rfl) ?_
          rw [AtomSep.emp_sepConj]
          prog_steps_block
          set pa1 := physAvail - mallocPhysCost (16 * pairs.length)
          set sa1 := slotsAvail - mallocSlotsCost (16 * pairs.length)
          have h64_phys_le : mallocPhysCost 64 ≤ IO_STEP_PHYS :=
            mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega)
          have h64_slots_le : mallocSlotsCost 64 ≤ IO_STEP_SLOTS :=
            mallocSlotsCost_le_io_step 64
          have h64_phys : mallocPhysCost 64 ≤ pa1 := by dsimp [pa1, MAIN_MALFORMED_PHYS] at *; omega
          have h64_slots : mallocSlotsCost 64 ≤ sa1 := by dsimp [sa1, MAIN_MALFORMED_SLOTS] at *; omega
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (malCall_alloc m pa1 sa1)
            (xs := [64#64, 8#64])
            (F := ptsTo pairs[0].1 .discarded pairs[0].2 ∗
              ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 448#64) .full pairs[0].1 ∗
              ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
              CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗
              ptsToU64 cstrBufPtr .full pairs[0].1 ∗
              ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
              ptsTo (cstrBufPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1)) ∗
              ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
              ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
              ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
              m.Block cstrBufPtr (16 * pairs.length)) rfl rfl ?_ ?_
          · dsimp only
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
              ⟨by decide, by dsimp [MAX_MALLOC_REQ]; decide,
                Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, h64_phys, h64_slots⟩ Entails.rfl))
            sep_frame
          · intro strPtr
            dsimp only
            rw [AtomSep.sepConj_assoc]
            apply pure_sepConj_elim_left; intro ⟨hstr_nz, hstr_al, hstr_bnd⟩
            prog_steps_block
            have hstr_nz_beq : (strPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hstr_nz
            rw [hstr_nz_beq, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
            have hsplit_str64 : ptsToUninit strPtr 64 =
                (ptsToUninit strPtr 8 ∗ ptsToUninit (strPtr + 8#64) 8 ∗ ptsToUninit (strPtr + 16#64) 48) := by
              have h1 := AtomSep.ptsToUninit_add (addr := strPtr) (m := 16) (n := 48) (by omega)
              have h2 := AtomSep.ptsToUninit_add (addr := strPtr) (m := 8) (n := 8) (by omega)
              change ptsToUninit strPtr (16 + 48) = _
              rw [h1]
              change (ptsToUninit strPtr (8 + 8) ∗ _) = _
              rw [h2, AtomSep.sepConj_assoc]
            have hsplit_784 : ptsToUninit (ab 0 + 0x310#64) 24 =
                (ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8) := by
              have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 784#64) (m := 8) (n := 16) (by omega)
              have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 792#64) (m := 8) (n := 8) (by omega)
              have ha1 : ab 0 + 784#64 + 8#64 = ab 0 + 792#64 := by rw [BitVec.add_assoc]; rfl
              have ha2 : ab 0 + 792#64 + 8#64 = ab 0 + 800#64 := by rw [BitVec.add_assoc]; rfl
              change ptsToUninit (ab 0 + 784#64) (8 + 16) = _
              rw [h1, ha1]
              change (_ ∗ ptsToUninit (ab 0 + 792#64) (8 + 8)) = _
              rw [h2, ha2]
            rw [show (64#64 : BitVec 64).toNat = 64 from rfl, hsplit_str64, hsplit_784]
            prog_enter; prog_steps_block
            have hstr_take1 : (ptsTo strPtr .full (leBytes64 pairs[0].1) ∗
                ptsTo (strPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 pairs[0].2.length))) =
                ptsTo strPtr .full (sliceDescsBytes (pairs.take 1)) := by
              rw [← sliceDescsBytes_take1 h0_lt,
                ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len]
            have hcb_pack : (ptsToU64 cstrBufPtr .full pairs[0].1 ∗
                ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
                ptsTo (cstrBufPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1)) ∗
                m.Block cstrBufPtr (16 * pairs.length)) ⊢ MainCstrBufOwn m.Block cstrBufPtr pairs := by
              unfold MainCstrBufOwn; simp only [hpe_f, Bool.false_eq_true, ↓reduceIte]
              rw [hcb_head]
              refine pure_sepConj_intro_left ⟨hcb_nz, hcb_al, hcb_bnd⟩ ?_
              sep_frame
            set pa2 := pa1 - mallocPhysCost 64
            set sa2 := sa1 - mallocSlotsCost 64
            by_cases hn1 : pairs.length = 1
            · have h1t : (BitVec.ofNat 64 pairs.length == 1#64) = true := by rw [hn1]; rfl
              rw [h1t, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
              prog_enter; prog_steps_block
              let stackP : SepProp :=
                ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
                ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 448#64) .full pairs[0].1 ∗
                ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
                ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
                ptsTo (ab 0 + 784#64) .full (leBytes64 4#64) ∗
                ptsTo (ab 0 + 792#64) .full (leBytes64 strPtr) ∗
                ptsTo (ab 0 + 800#64) .full (leBytes64 1#64) ∗
                ptsToUninit (ab 0 + 0x328#64) 344
              have hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152 := by
                have hw440 : ptsToUninit (ab 0 + 440#64) 24 =
                    (ptsToUninit (ab 0 + 440#64) 8 ∗ ptsToUninit (ab 0 + 448#64) 8 ∗ ptsToUninit (ab 0 + 456#64) 8) := by
                  have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 16) (by omega)
                  have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 448#64) (m := 8) (n := 8) (by omega)
                  have ha1 : ab 0 + 440#64 + 8#64 = ab 0 + 448#64 := by rw [BitVec.add_assoc]; rfl
                  have ha2 : ab 0 + 448#64 + 8#64 = ab 0 + 456#64 := by rw [BitVec.add_assoc]; rfl
                  rw [show (24 : Nat) = 8 + 16 from rfl, h1, ha1, show (16 : Nat) = 8 + 8 from rfl, h2, ha2]
                rw [split_frame_argv_collect (ab 0) hab_bnd, hsplit_784]
                change stackP ⊢ |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
                  ptsToUninit (ab 0 + 440#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
                  (ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8) ∗
                  ptsToUninit (ab 0 + 0x328#64) 344)
                rw [hw440]
                dsimp only [stackP]
                sep_frame
              have h1_bv : (1#64 : BitVec 64) = BitVec.ofNat 64 pairs.length := by rw [hn1]
              have htake_all : pairs.take 1 = pairs := List.take_of_length_le (by omega)
              have hdisp := mal_dispatch_b20 m ab 0#64 physAvail slotsAvail (argv0Ptr + 8#64)
                cstrBufPtr strPtr 4 (.int .w64 (ab 0 + 1152#64)) args pairs pa2 sa2 stackP hstack
                hmal hargs_ascii hpairs_bs hn_le hlens_lt hargv8_bnd
                (by dsimp [pa2, pa1, MAIN_MALFORMED_PHYS] at *; omega)
                (by dsimp [sa2, sa1, MAIN_MALFORMED_SLOTS] at *; omega) hab_bnd
              have hargs_eq : [Val.int .w64 strPtr, Val.int .w64 (BitVec.ofNat 64 pairs.length),
                  Val.int .w64 (ab 0 + 1152#64), Val.int .w64 1#64, Val.int .w64 cstrBufPtr,
                  Val.int .w64 4#64] =
                  [Val.int .w64 strPtr, Val.int .w64 (BitVec.ofNat 64 pairs.length),
                   Val.int .w64 (ab 0 + 1152#64), Val.int .w64 (BitVec.ofNat 64 pairs.length),
                   Val.int .w64 cstrBufPtr, Val.int .w64 (BitVec.ofNat 64 4)] := by
                rw [h1_bv]
              rw [hargs_eq]
              refine Entails.trans ?_ hdisp
              unfold MainStrVecOwn
              simp only [hpe_f, Bool.false_eq_true, ↓reduceIte]
              have hstr_uninit : ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (4 - pairs.length)) =
                  ptsToUninit (strPtr + 16#64) 48 := by rw [hn1]
              have hstr_pts : ptsTo strPtr .full (sliceDescsBytes pairs) =
                  (ptsTo strPtr .full (leBytes64 pairs[0].1) ∗
                    ptsTo (strPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 pairs[0].2.length))) :=
                (congrArg (fun l => ptsTo strPtr .full (sliceDescsBytes l)) htake_all.symm).trans hstr_take1.symm
              have hstr_bnd' : strPtr.toNat + 16 * 4 ≤ 2 ^ 64 := by
                rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hstr_bnd; omega
              rw [hstr_uninit, hstr_pts]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono (pure_sepConj_intro_left ⟨by omega, by omega, by omega, hstr_nz, hstr_al, hstr_bnd'⟩ Entails.rfl)
                  (sepConj_mono_left _ hcb_pack))))
              dsimp only [stackP]
              sep_frame
            · have h1f : (BitVec.ofNat 64 pairs.length == 1#64) = false := by
                rw [beq_eq_false_iff_ne]; intro heq
                have htn := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64)] at htn
                exact hn1 htn
              rw [h1f, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
              prog_enter; prog_steps_block
              have hrem9 := remArgvGrowSteps_le_nine pairs.length 4
              have hpa2_ok : physAvail - MAIN_MALFORMED_PHYS +
                  remArgvGrowSteps pairs.length 4 * IO_STEP_PHYS ≤ pa2 := by
                have hmul : remArgvGrowSteps pairs.length 4 * IO_STEP_PHYS ≤ 9 * IO_STEP_PHYS :=
                  Nat.mul_le_mul_right _ hrem9
                dsimp [pa2, pa1, MAIN_MALFORMED_PHYS] at *; omega
              have hsa2_ok : slotsAvail - MAIN_MALFORMED_SLOTS +
                  remArgvGrowSteps pairs.length 4 * IO_STEP_SLOTS ≤ sa2 := by
                have hmul : remArgvGrowSteps pairs.length 4 * IO_STEP_SLOTS ≤ 9 * IO_STEP_SLOTS :=
                  Nat.mul_le_mul_right _ hrem9
                dsimp [sa2, sa1, MAIN_MALFORMED_SLOTS] at *; omega
              have hstr_bnd' : strPtr.toNat + 16 * 4 ≤ 2 ^ 64 := by
                rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hstr_bnd; omega
              refine Entails.trans ?_ (mal_push_loop m ab 0#64 physAvail slotsAvail (argv0Ptr + 8#64)
                cstrBufPtr (.int .w64 (ab 0 + 1152#64)) args pairs strPtr 4 1 pa2 sa2
                0#64 pairs[0].1 (BitVec.ofNat 64 pairs[0].2.length)
                hmal hargs_ascii hpairs_bs hn_le hlens_lt hlens_63 hargv8_bnd
                (by omega) (by omega) (by omega) (by omega) (by omega)
                hstr_nz hstr_al hstr_bnd' hcb_bnd hpa2_ok hsa2_ok hab_al hab_bnd)
              rw [← hstr_take1]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_left _ hcb_pack)))))))))))))))
              change _ ⊢ _ ∗ ptsTo (ab 0) .full (leBytes64 0#64) ∗ _
              sep_frame

end LibsignalBinary.Proofs.Cli.MainExecParse
