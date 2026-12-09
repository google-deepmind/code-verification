/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
import LibsignalBinary.Proofs.Runtime.StartupCli.StackCarve
import LibsignalBinary.Proofs.Runtime.StartupCli.InitTpTid
import LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTid
import LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTid
import LibsignalBinary.Proofs.Runtime.StartupCli.StartTid

/-!
# Zero-Engine-Bump Transparent `execve` Stack & `td->tid` Startup Facade (`StartupCli.Top`)

Public entry point for [LibsignalBinary](../../../../README.md):
1. **Gap A (`TransparentExecveStackLayout` without `ExecveInfoUnfold`)**:
   - `world_init_transparent_at`, `loadState_transparent_stack_extract`, `loadState_transparent_sp`
   - `transparent_cstrPadded_at` (`0` `ExecveInfoUnfold` hypotheses), `transparent_argv_pairs`,
     `transparent_argvAddrs_eq`, `transparent_argvPairs_length`, `transparent_argvPtr_tail_bound`,
     `transparent_argvCstrsOwn`
   - `transparent_auxv_encode`, `transparent_auxv_props`, `transparent_random_ptsTo`,
     `transparent_valid_and_sp`
2. **Gap B (`ptsToU32 (tp - 0xa8#64) .discarded 1#32` `td->tid` persistence across CRT startup)**:
   - `init_tp_with_tid_sym_ok`, `tp_sub_0xa8_eq_td_add_0x20`
   - `init_tls_with_tid_sym_ok`
   - `init_libc_with_tid_sym_ok`, `init_libc_with_tid_atom_ok`
   - `start_with_tid_sym_ok`, `start_tid_sym_ok`, `start_c_with_tid_sym_ok`,
     `muslRust_start_tid_reaches`, `start_c_tid_reaches`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.Top

open Arm64 ProofLib
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome initFsState STACK_BASE_MIN)
open AtomSep (Dfrac SepProp SepPersistent VaGranularity Entails AbiSpec AbiCallOk Reaches
  MachineRegs CalleeSavedPreserved fullStateWorldAt memPool StackBelow
  ptsTo ptsToU32 ptsToU64 regsOwn tpidrOwn brkOwn physMem fdCredit vaSlotsAt
  sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn
  stdinStream fdOwn stdioOutFdEntry stdoutStream stderrStream fsEntries)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen)
open AtomSep.Process (initMachineRegs execveStackBaseNat execveStackBase
  execveArgvPtr execveEnvpPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (
  init_tpAtom set_thread_areaAtom init_tlsAtom copy_tlsAtom startAtom start_cAtom builtin_tlsAtom
  ErrnoOwn LibcPostInitCtx encodeAuxvPairs lookupAuxvFirst
  memsetUninitSpec memcpySpec
  MuslRustInitLibcPlacement MuslRustStartPlacement MuslRustStartupPlacement MuslRustTlsPhdrLayout
  startCRustCtx muslRustStartCtx initLibcRustCtx
  initLibcRustGlobalsInit initLibcRustGlobalsPost
  stage2StackNeed MuslRustStage2Hooks)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open LibsignalBinary.Proofs.Runtime.Defs (cstrPaddedPtsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  cstrAddrsFrom transparentRandomAddr transparentArgvStrBase transparentArgvAddrs
  transparentAuxvEntries transparentInitialSp transparentFrameBytes transparentArgvPairs
  ArgvCstrsOwn TransparentExecveStackLayout
  initTpTidSpec staticInitTlsTidSpec initLibcTidSpec startCTidSpec startTidSpec)

/-! ## 1. Process Initial World & Transparent Stack Carving -/

theorem loadState_transparent_sp {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    let stackRegion : Snapshot.Region :=
      { start := transparentInitialSp inputs
        perm  := Perm.rw
        bytes := transparentFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }
    img.WellFormed = true ∧
    s0.sp = transparentInitialSp inputs ∧
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize :=
  StackCarve.loadState_transparent_sp hvalid hbrk hload

theorem loadState_transparent_stack_extract {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      |==> (StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            TransparentExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) :=
  StackCarve.loadState_transparent_stack_extract hvalid hbrk hload

theorem world_init_transparent_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit))
    (hvalid : inputs.Valid)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            TransparentExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) :=
  StackCarve.world_init_transparent_at g hcarve hvalid hentry hphdr hphent hphnum hbrk hload

/-! ## 2. Transparent `argv` (`cstrPaddedPtsTo`) & `auxv` Extraction (`0` `ExecveInfoUnfold`) -/

theorem transparent_valid_and_sp {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = transparentInitialSp inputs ∧ sp.toNat % 16 = 0⌝ :=
  StackProj.valid_and_sp

theorem transparent_random_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (transparentRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
  StackProj.random_ptsTo

theorem transparent_argvAddrs_eq (inputs : ProcessInputs) :
    transparentArgvAddrs inputs = cstrAddrsFrom (transparentArgvStrBase inputs) 0 inputs.argv :=
  StackCarve.transparent_argvAddrs_eq inputs

theorem transparent_argv_pairs (inputs : ProcessInputs) :
    transparentArgvPairs inputs =
      ((cstrAddrsFrom (transparentArgvStrBase inputs) 0 inputs.argv).zip inputs.argv).drop 1 :=
  StackCarve.transparent_argv_pairs inputs

theorem transparent_argvPairs_length (inputs : ProcessInputs) :
    (transparentArgvPairs inputs).length = inputs.argv.length - 1 :=
  StackCarve.transparent_argvPairs_length inputs

theorem transparent_argvPtr_tail_bound {inputs : ProcessInputs} (hv : inputs.Valid) :
    (execveArgvPtr (transparentInitialSp inputs) + 8#64).toNat +
      8 * (transparentArgvPairs inputs).length ≤ 2 ^ 64 :=
  StackCarve.transparent_argvPtr_tail_bound hv

theorem transparent_cstrPadded_at {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.argv.length) :
    let argPtr := (transparentArgvAddrs inputs)[j]'(by
      rw [StackGeom.length_transparentArgvAddrs]; exact hj)
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ pad : List (BitVec 8),
        ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * j)) .discarded argPtr ∗
        cstrPaddedPtsTo argPtr .discarded inputs.argv[j] pad :=
  StackCarve.transparent_cstrPadded_at hj

theorem transparent_argvCstrsOwn {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ArgvCstrsOwn (execveArgvPtr sp + 8#64) (transparentArgvPairs inputs) :=
  StackCarve.transparent_argvCstrsOwn hv

theorem transparent_auxv_encode {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveAuxvPtr sp inputs) .discarded
        (encodeAuxvPairs (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr)) :=
  StackCarve.transparent_auxv_encode hv

theorem transparent_auxv_props {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    let sp := transparentInitialSp inputs
    let auxvPtr := execveAuxvPtr sp inputs
    let pairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
    (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
    (∀ p ∈ pairs, p.1 = 25#64 → p.2 = transparentRandomAddr inputs) ∧
    lookupAuxvFirst pairs 16#64 = inputs.init.auxv.hwcap ∧
    lookupAuxvFirst pairs 25#64 = transparentRandomAddr inputs ∧
    lookupAuxvFirst pairs 23#64 = 0#64 ∧
    auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    inputs.init.auxv.randomBytes.length = 16 ∧
    (transparentRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 :=
  StackCarve.transparent_auxv_props hv

/-! ## 3. `td->tid` (`ptsToU32 (tp - 0xa8#64) .discarded 1#32`) Startup Chain -/

theorem tp_sub_0xa8_eq_td_add_0x20 (td : BitVec 64) :
    (td + 0xc8#64) - 0xa8#64 = td + 0x20#64 :=
  InitTpTid.tp_sub_0xa8_eq_td_add_0x20 td

theorem init_tp_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym_init : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__init_tp")
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpTidSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) :=
  InitTpTid.init_tp_with_tid_sym_ok oldTp tdBs libcBs sysinfoDq sysinfoBs hsym_init hsym_set hven

theorem init_tls_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) :=
  StaticInitTlsTid.init_tls_with_tid_sym_ok oldTp phdrAddr phnum tdataVaddr tlsIdx
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hsym hsym_copy hsym_init_tp hsym_set_tp hven_copy hven_memcpy hven_init_tp hven_set_tp
    hcode_init hcode_copy hcode_tp hcode_set hgot hmemcpy

theorem init_libc_with_tid_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.atomAddr VerifiedLibraries.MuslRust.init_libcAtom.id) (initLibcRustCtx pl)
      (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp) :=
  InitLibcTid.init_libc_with_tid_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr
    tdataVaddr tlsIdx phdrBytes tdataBytes oldTp hpl hmemset hmemcpy

theorem init_libc_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp) :=
  InitLibcTid.init_libc_with_tid_sym_ok sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
    phdrBytes tdataBytes oldTp hpl hmemset hmemcpy

theorem start_c_tid_reaches {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ startCRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hx0 : rb.x0 = rb.sp)
    (hcap : max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = transparentArgvStrBase inputs →
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = transparentArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    Reaches onExit (pl.atomAddr start_cAtom.id)
      (ctx ∗ regsOwn rb ∗ TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
        StackBelow rb.sp cap ∗ preInit ∗ R) post :=
  StartTid.start_c_tid_reaches hpl hk hctx hx0 hcap hinit_libc hinit_pre hinit_post
    hpost_locks hmain hmain_x30 hmain_pre hmain_post

theorem muslRust_start_tid_reaches {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = transparentArgvStrBase inputs →
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = transparentArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗ TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
        StackBelow rb.sp cap ∗ preInit ∗ R) post :=
  StartTid.muslRust_start_tid_reaches hpl hk hctx hcap hinit_libc hinit_pre hinit_post
    hpost_locks hmain hmain_x30 hmain_pre hmain_post

theorem start_c_with_tid_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {sp0 : BitVec 64}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ startCRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = transparentArgvStrBase inputs →
      (TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = transparentArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    AbiCallOk onExit (pl.symAddr "_start_c") ctx
      (startCTidSpec sp0 inputs phdrAddr phent phnum entryAddr
        hk.sInit hk.sFini initLibcSpec mainSpec preInit R) :=
  StartTid.start_c_with_tid_sym_ok hpl hk hctx hinit_libc hinit_pre hinit_post
    hpost_locks hmain hmain_x30 hmain_pre hmain_post

theorem start_tid_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp}
    [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {sp0 : BitVec 64}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    (hpl : MuslRustStartPlacement pl)
    (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = transparentArgvStrBase inputs →
      (TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢
        initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr sp0 inputs → rb_in.x1 = transparentArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    AbiCallOk onExit (pl.symAddr "_start") ctx
      (startTidSpec sp0 inputs phdrAddr phent phnum entryAddr
        hk.sInit hk.sFini initLibcSpec mainSpec preInit R) :=
  StartTid.start_tid_sym_ok hpl hk hctx hinit_libc hinit_pre hinit_post
    hpost_locks hmain hmain_x30 hmain_pre hmain_post

theorem start_with_tid_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx initFrame R R_main R_exit : SepProp}
    [SepPersistent ctx]
    {pl : LinkPlacement} {sp0 : BitVec 64}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phnum : Nat}
    {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {oldTp : BitVec 64}
    {mainSpec : AbiSpec}
    (hpl : MuslRustStartupPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hk : MuslRustStage2Hooks onExit pl
      (ctx ∗
        (LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
          tpidrOwn .discarded (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗
          ptsToU32 (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) - 0xa8#64) .discarded 1#32)))
    (hctx_start : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hctx_init : ctx ⊢ initLibcRustCtx pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes))
    (hinit_post :
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      (⌜tp.toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
        ErrnoOwn ∗
        ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsPost pl sp0 inputs ∗ initFrame) ⊢ hk.P0)
    (hmain : AbiCallOk onExit (pl.symAddr "main")
      (ctx ∗
        (LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
          tpidrOwn .discarded (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗
          ptsToU32 (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) - 0xa8#64) .discarded 1#32))
      mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr sp0 →
      rb_in.x2 = execveEnvpPtr sp0 inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    AbiCallOk onExit (pl.symAddr "_start") ctx
      (startTidSpec sp0 inputs phdrAddr 56 phnum entryAddr hk.sInit hk.sFini
        ((initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
            phdrBytes tdataBytes oldTp).frame initFrame)
        mainSpec
        (ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp ∗ initFrame)
        R) :=
  StartTid.start_with_tid_sym_ok hpl htls hk hctx_start hctx_init hmemset hmemcpy
    hinit_post hmain hmain_x30 hmain_pre hmain_post

end LibsignalBinary.Proofs.Runtime.StartupCli.Top
