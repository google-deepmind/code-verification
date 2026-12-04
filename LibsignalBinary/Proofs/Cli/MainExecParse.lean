/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse7 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse4
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` Valid Command-Line Parsing (`Cli.MainExecParse`)

Proves `main_parse_valid_ok` across `init`, `send`, and `recv` (`ValidCliArgv`):
- When `parseCliAddress uuidTryParse v.addrBytes = none`, `main` frees `args` and returns `w0 = 2#64`
  before `read_stdin` or `read_file("coins")`.
- When `parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev)`, `main` reaches
  `mainAtom + 0x550` with `ParsedCallAt550 m.Block spF rb550 (v.toCallVal peerName peerDev)` in
  [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open Carbon (
  SepProp SepPersistent Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved Reaches
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append regsOwn
  sepExists_intro pure_sepConj_intro_left
  sepConj_mono_left sepConj_elim_left pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliOptAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm cliAllLoadedCtx_to_parse)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS file_cap_le_max_malloc_req
  mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  readSavedFrame reaches_inspect_regs reaches_bupd_focus out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliTryAllocateInFreshSpec_frameX16 cliTryAllocateInFreshSpec_frameX30
  cli_try_allocate_in_fresh_atom_ok ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  cliAddressAllocLen MainCalleeDeps MainSimdPreserved mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  printableAsciiArg_bytesOfString argvFitsInitialStack_count_and_len
  remArgvGrowSteps remArgvGrowSteps_four_of_le_four
  CliArgvCstrsOwn cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes MainCstrBufOwn MainStrVecOwn
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props main_free_strvec_exit2)
open LibsignalBinary.Proofs.Cli.MainExecParse4 (main_collect_args_ok)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  cli_try_allocate_in_zero_ok VecHeapOwn cliAddressOwn_to_words ParsedCallAt550 strVec_head_eq
)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (
  ValidCliArgv pairs_eq_of_len3 cliAddressAllocLen_le
  optAllocPhysCost_le_io_step optAllocSlotsCost_le_io_step
  split_frame_parse join_frame_60_1056 optAddrNone_to_uninit32 main_parse_2arg_ok
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  cliTryAllocateInFreshSpec_frameX16 cliTryAllocateInFreshSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

private theorem words3_to_uninit24_8 (addr w0 w1 w2 w3 : BitVec 64) :
    (ptsTo addr .full (leBytes64 w0) ∗
      ptsTo (addr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (addr + 24#64) .full (leBytes64 w3)) ⊢
      |==> (ptsToUninit addr 24 ∗ ptsToUninit (addr + 24#64) 8) := by
  have u2 := Carbon.ptsToUninit_add (addr := addr) (m := 8) (n := 16) (by decide)
  rw [u2]
  change _ ⊢ |==> ((ptsToUninit addr (leBytes64 w0).length ∗
    ptsToUninit (addr + 8#64) (leBytes64 w1 ++ leBytes64 w2).length) ∗
      ptsToUninit (addr + 24#64) (leBytes64 w3).length)
  sep_frame

private theorem sliceDescsBytes_two (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    sliceDescsBytes [(p1, bs1), (p2, bs2)] =
      (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ++
        (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length)) := by
  simp [sliceDescsBytes, List.append_assoc]

set_option maxHeartbeats 400000 in
theorem main_parse_valid_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr : BitVec 64}
    (v : ValidCliArgv) {pairs : List (BitVec 64 × List (BitVec 8))}
    {physAvail slotsAvail : Nat} {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = BitVec.ofNat 64 (pairs.length + 1)) (hx1 : rb0.x1 = argv0Ptr)
    (hpairs_len : pairs.length = v.rawArgs.length)
    (hpairs_bs : ∀ k (hk : k < pairs.length),
      pairs[k].2 = bytesOfString (v.rawArgs[k]'(hpairs_len ▸ hk)))
    (hascii : ∀ a ∈ v.rawArgs, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack v.rawArgs)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs)
    (hphys : 4 * IO_STEP_PHYS ≤ physAvail)
    (hslots : 4 * IO_STEP_SLOTS ≤ slotsAvail)
    (hnone : parseCliAddress uuidTryParse v.addrBytes = none →
      ∀ (pa' sa' : Nat) (rb' : MachineRegs),
        physAvail - 4 * IO_STEP_PHYS ≤ pa' →
        slotsAvail - 4 * IO_STEP_SLOTS ≤ sa' →
        rb'.x0 = 2#64 → (m.Heap pa' sa' ∗ rest) ⊢ postRes rb')
    (hsome : ∀ (peerName : List (BitVec 8)) (peerDev : BitVec 8),
      parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev) →
      ∀ (cstrBufPtr strBufPtr : BitVec 64) (strCap pa' sa' : Nat) (rb550 : MachineRegs),
        physAvail - 4 * IO_STEP_PHYS ≤ pa' →
        slotsAvail - 4 * IO_STEP_SLOTS ≤ sa' →
        rb550.sp = rb0.sp - 1248#64 → rb550.x29 = rb0.sp - 96#64 →
        rb550.x19 = cstrBufPtr → rb550.x20 = strBufPtr →
        rb550.x23 = BitVec.ofNat 64 strCap → rb550.x24 = BitVec.ofNat 64 pairs.length →
        MainSimdPreserved rb0 rb550 →
        Reaches onExit (pl.atomAddr mainAtom.id + 0x550#64)
          (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 64 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
            readSavedFrame rb0 ∗
            ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550 (v.toCallVal peerName peerDev) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗
            MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb')) :
    Reaches onExit (pl.atomAddr mainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗
        m.Heap physAvail slotsAvail ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx)
      (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hparse_ctx : ctx ⊢ CliParseLoadedCtx pl := cliAllLoadedCtx_to_parse deps.loadedCtx
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hparse_ctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_264 := deps.placement.hrm.no_veneers mainAtom.id 0x264
  have hven_28c := deps.placement.hrm.no_veneers mainAtom.id 0x28c
  have hven_2bc := deps.placement.hrm.no_veneers mainAtom.id 0x2bc
  obtain ⟨_, harg_len_le⟩ := argvFitsInitialStack_count_and_len hfit
  have hn_le4 : pairs.length ≤ 4 := by cases v <;> (simp [ValidCliArgv.rawArgs] at hpairs_len; omega)
  have hn_le : pairs.length ≤ 2048 := by omega
  have hgrow0 : remArgvGrowSteps pairs.length 4 = 0 := remArgvGrowSteps_four_of_le_four hn_le4
  have hutf8 : ∀ k (hk : k < pairs.length),
      LibsignalBinary.Proofs.Runtime.Defs.utf8Validate pairs[k].2 = none := by
    intro k hk
    rw [hpairs_bs k hk]
    exact (printableAsciiArg_bytesOfString (hascii _ (List.getElem_mem _))).2.2.2.2
  have hphys_col : (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_PHYS ≤ physAvail := by
    rw [hgrow0]; omega
  have hslots_col : (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_SLOTS ≤ slotsAvail := by
    rw [hgrow0]; omega
  obtain ⟨_, hspF_al, _, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hsret_bnd32 : ((rb0.sp - 1248#64) + 0x1b8#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x1b8#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have haddr_stk : 1200 + m.mallocStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  refine main_collect_args_ok deps hsp0_al hsp0_bnd hx0 hx1 hn_le hargv_bnd hutf8 hctx_argv
    hphys_col hslots_col
    (fun cstrBufPtr strBufPtr strCap pa1 sa1 rbC hpa1 hsa1 hspC h29C h19C h20C h21C h23C h24C hsimdC => ?_)
  rw [hgrow0] at hpa1 hsa1
  cases v with
  | send addrStr =>
    have h2 : pairs.length = 2 := by simpa [ValidCliArgv.rawArgs] using hpairs_len
    simp only [h2, ↓reduceIte]
    exact main_parse_2arg_ok deps true addrStr hsp0_al hsp0_bnd h2
      (by simpa [ValidCliArgv.rawArgs] using hpairs_bs 0 (by omega))
      (by simpa [ValidCliArgv.rawArgs] using hpairs_bs 1 (by omega))
      (harg_len_le addrStr (by simp [ValidCliArgv.rawArgs]))
      hargv_bnd hctx_argv hphys hslots hpa1 hsa1
      hspC h29C h19C h20C h21C h23C h24C hsimdC hnone
      (fun peerName peerDev had pa' sa' rb550 =>
        hsome peerName peerDev had cstrBufPtr strBufPtr strCap pa' sa' rb550)
  | recv addrStr =>
    have h2 : pairs.length = 2 := by simpa [ValidCliArgv.rawArgs] using hpairs_len
    simp only [h2, ↓reduceIte]
    exact main_parse_2arg_ok deps false addrStr hsp0_al hsp0_bnd h2
      (by simpa [ValidCliArgv.rawArgs] using hpairs_bs 0 (by omega))
      (by simpa [ValidCliArgv.rawArgs] using hpairs_bs 1 (by omega))
      (harg_len_le addrStr (by simp [ValidCliArgv.rawArgs]))
      hargv_bnd hctx_argv hphys hslots hpa1 hsa1
      hspC h29C h19C h20C h21C h23C h24C hsimdC hnone
      (fun peerName peerDev had pa' sa' rb550 =>
        hsome peerName peerDev had cstrBufPtr strBufPtr strCap pa' sa' rb550)
  | init addrStr bundleStr =>
    have h3 : pairs.length = 3 := by simpa [ValidCliArgv.rawArgs] using hpairs_len
    have hne2 : pairs.length ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]
    have h0_bs := hpairs_bs 0 (by omega)
    have h1_bs := hpairs_bs 1 (by omega)
    have h2_bs := hpairs_bs 2 (by omega)
    clear hpairs_bs hutf8
    have hrbC_eq : rbC = { rbC with
        sp := rb0.sp - 1248#64, x29 := rb0.sp - 96#64,
        x19 := cstrBufPtr, x20 := strBufPtr,
        x21 := BitVec.ofNat 64 pairs.length, x23 := BitVec.ofNat 64 strCap,
        x24 := BitVec.ofNat 64 pairs.length } := by
      cases rbC; dsimp only at hspC h29C h19C h20C h21C h23C h24C
      subst hspC h29C h19C h20C h21C h23C h24C; rfl
    rw [show regsOwn rbC = regsOwn _ from congrArg regsOwn hrbC_eq]; clear hrbC_eq
    obtain ⟨⟨p0, bs0⟩, ⟨p1, bs1⟩, ⟨p2, bs2⟩, hp⟩ := pairs_eq_of_len3 h3
    have hbs0 : bs0 = [0x69#8, 0x6e#8, 0x69#8, 0x74#8] := by
      have h : bs0 = bytesOfString "init" := by simpa [hp, ValidCliArgv.rawArgs] using h0_bs
      rw [h]; decide
    have hbs1 : bs1 = bytesOfString addrStr := by simpa [hp, ValidCliArgv.rawArgs] using h1_bs
    have hbs2 : bs2 = bytesOfString bundleStr := by simpa [hp, ValidCliArgv.rawArgs] using h2_bs
    have hbs1_le : bs1.length ≤ 16384 := by
      rw [hbs1]; exact harg_len_le addrStr (by simp [ValidCliArgv.rawArgs])
    have hbs2_le : bs2.length ≤ 16384 := by
      rw [hbs2]; exact harg_len_le bundleStr (by simp [ValidCliArgv.rawArgs])
    have hhead := strVec_head_eq m.Block (strCap := strCap) (strBufPtr := strBufPtr)
      (p0 := p0) (bs0 := bs0) (tl := [(p1, bs1), (p2, bs2)]) (by simp)
    have hslice0 : ctx ⊢
        ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗ ptsTo p0 .discarded bs0 := by
      simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 0) (by omega) hargv_bnd)
    have hslice1 : ctx ⊢
        ⌜p1 ≠ 0#64 ∧ 0#8 ∉ bs1 ∧ p1.toNat + bs1.length < 2 ^ 64⌝ ∗ ptsTo p1 .discarded bs1 := by
      simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 1) (by omega) hargv_bnd)
    have hslice2 : ctx ⊢
        ⌜p2 ≠ 0#64 ∧ 0#8 ∉ bs2 ∧ p2.toNat + bs2.length < 2 ^ 64⌝ ∗ ptsTo p2 .discarded bs2 := by
      simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 2) (by omega) hargv_bnd)
    have u40 := Carbon.ptsToUninit_add (addr := (rb0.sp - 1248#64) + 0x40#64) (m := 8) (n := 8) (by decide)
    have a48 : ((rb0.sp - 1248#64) + 0x40#64) + BitVec.ofNat 64 8 = (rb0.sp - 1248#64) + 0x48#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [a48] at u40
    rw [hp, hhead, split_frame_parse (rb0.sp - 1248#64), u40]
    refine reaches_inspect_regs fun rbInit hrbInit => ?_
    refine Reaches.mono_pre
      (P' := ⌜4 ≤ strCap ∧ [(p0, bs0), (p1, bs1), (p2, bs2)].length ≤ strCap ∧ strCap ≤ 4096 ∧
          strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧ strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
        ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗
        ⌜p1 ≠ 0#64 ∧ 0#8 ∉ bs1 ∧ p1.toNat + bs1.length < 2 ^ 64⌝ ∗
        ⌜p2 ≠ 0#64 ∧ 0#8 ∉ bs2 ∧ p2.toNat + bs2.length < 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 64 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 8 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 32 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680 ∗
          readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr [(p0, bs0), (p1, bs1), (p2, bs2)] ∗
          ptsToU64 strBufPtr .full p0 ∗
          ptsToU64 (strBufPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
          ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [(p1, bs1), (p2, bs2)]) ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, bs0), (p1, bs1), (p2, bs2)].length))
            (16 * (strCap - [(p0, bs0), (p1, bs1), (p2, bs2)].length)) ∗
          m.Block strBufPtr (16 * strCap) ∗ m.Heap pa1 sa1 ∗
          ptsTo p0 .discarded bs0 ∗ ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2 ∗ rest))
      (by
        conv_lhs => rw [pers_dup ctx, pers_dup ctx, pers_dup ctx]; simp only [Carbon.sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ hslice0) ?_
        refine Entails.trans (Carbon.sepConj_mono Entails.rfl (sepConj_mono_left _ hslice1)) ?_
        refine Entails.trans (Carbon.sepConj_mono Entails.rfl
          (Carbon.sepConj_mono Entails.rfl (sepConj_mono_left _ hslice2))) ?_
        sep_perm)
      (Reaches.pure_left fun hpure_vec =>
        Reaches.pure_left fun ⟨_, _, hp0_bnd⟩ =>
          Reaches.pure_left fun ⟨_, _, hp1_bnd⟩ =>
            Reaches.pure_left fun ⟨_, _, hp2_bnd⟩ => ?_)
    rw [hrbInit]
    have hstr_al8 : strBufPtr.toNat % 8 = 0 := by have := hpure_vec.2.2.2.2.1; omega
    have hsl2_split :
        ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [(p1, bs1), (p2, bs2)]) =
        (ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
          ptsTo (strBufPtr + 32#64) .full (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length))) := by
      rw [sliceDescsBytes_two]
      have hlen16 : (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)).length = 16 := rfl
      have h := ptsTo_append (addr := strBufPtr + 16#64) (dq := .full)
        (bs1 := leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length))
        (bs2 := leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length))
        (by change 16 + 16 ≤ 2 ^ 64; decide)
      have ha32 : (strBufPtr + 16#64) + BitVec.ofNat 64 16 = strBufPtr + 32#64 := by
        rw [BitVec.add_assoc]; rfl
      rwa [hlen16, ha32] at h
    rw [hbs0, hsl2_split]; unfold ptsToU64
    sym_steps 1; sym_branch hbr_ne3; sym_steps 2; sym_branch hbr_eq4
    sym_steps 5; sym_branch hbr_init; sym_steps 3
    have had_len_fc : cliAddressAllocLen bs1 ≤ FILE_CAP :=
      Nat.le_trans (cliAddressAllocLen_le bs1) (by dsimp [FILE_CAP]; omega)
    have had_p : optAllocPhysCost (cliAddressAllocLen bs1) ≤ pa1 :=
      Nat.le_trans (optAllocPhysCost_le_io_step had_len_fc) (by omega)
    have had_s : optAllocSlotsCost (cliAddressAllocLen bs1) ≤ sa1 :=
      Nat.le_trans (optAllocSlotsCost_le_io_step _) (by omega)
    have hcode_i :
        (ctx ∗ ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
          ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2) ⊢ CodeAtomLoaded mainAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    have hctx_i :
        (ctx ∗ ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
          ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2) ⊢ ctx :=
      sepConj_elim_left _ _
    sym_call (deps.address_ok ((rb0.sp - 1248#64) + 0x1b8#64) p1 .discarded bs1 pa1 sa1)
    have hsimd_ad := mainSimdPreserved_step hsimdC hcs
    let pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen bs1)
    let sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen bs1)
    have haddr_eq : parseCliAddress uuidTryParse bs1 =
        parseCliAddress uuidTryParse (ValidCliArgv.init addrStr bundleStr).addrBytes := by
      rw [hbs1]; rfl
    rcases had : parseCliAddress uuidTryParse bs1 with _ | ⟨peerName, peerDev⟩
    · have hpa2_le : physAvail - 4 * IO_STEP_PHYS ≤ pa2 := by
        have := optAllocPhysCost_le_io_step had_len_fc; dsimp [pa2]; omega
      have hsa2_le : slotsAvail - 4 * IO_STEP_SLOTS ≤ sa2 := by
        have := optAllocSlotsCost_le_io_step (cliAddressAllocLen bs1); dsimp [sa2]; omega
      dsimp only [CliOptAddressOwn]
      sym_open_inv as ⟨tail24, _, htail24⟩
      unfold ptsToU64
      have h1c0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 8#64 = (rb0.sp - 1248#64) + 0x1c0#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [h1c0]; sym_steps 2; sym_branch hbr_none
      refine reaches_inspect_regs fun rbE hrbE => ?_
      have hb32 := optAddrNone_to_uninit32 ((rb0.sp - 1248#64) + 0x1b8#64) vecNoneNicheWord htail24
      rw [h1c0] at hb32
      let postE : SepProp :=
        ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest
      refine reaches_bupd_focus hb32 (by sep_frame; exact Entails.rfl) (postTarget := postE)
        (Entails.trans (Q := postE ∗
            (ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
              ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2))
          (by
            dsimp only [postE, pa2, sa2]; subst hp
            rw [split_frame_parse (rb0.sp - 1248#64), u40, hhead, eq_true hpure_vec, hbs0, hsl2_split]
            unfold ptsToU64
            simp only [Carbon.pure_true, Carbon.emp_sepConj]; sep_perm)
          (sepConj_elim_left _ _)) ?_
      exact main_free_strvec_exit2 deps hsp0_al hsp0_bnd hn_le
        (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE, h3]; rfl)
        (by rw [hrbE]; exact hsimd_ad)
        (fun pa' rb' hle hx0' =>
          hnone (haddr_eq.symm.trans had) pa' sa2 rb' (Nat.le_trans hpa2_le hle) hsa2_le hx0')
    · dsimp only [CliOptAddressOwn]
      refine Reaches.mono_pre
        (Carbon.sepConj_mono Entails.rfl
          (Carbon.sepConj_mono Entails.rfl
            (Carbon.sepConj_mono Entails.rfl
              (Carbon.sepConj_mono Entails.rfl
                (Carbon.sepConj_mono Entails.rfl
                  (Carbon.sepConj_mono Entails.rfl (sepConj_mono_left _
                    (cliAddressOwn_to_words m.Block ((rb0.sp - 1248#64) + 0x1b8#64) peerName peerDev)))))))) ?_
      sym_open_inv as ⟨nameCap, namePtr, devWord, _, hname_c63, hdev_tr⟩
      have ha1c0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 8#64 = (rb0.sp - 1248#64) + 0x1c0#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha1c8 : ((rb0.sp - 1248#64) + 0x1b8#64) + 16#64 = (rb0.sp - 1248#64) + 0x1c8#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha3 : ((rb0.sp - 1248#64) + 0x1b8#64) + 24#64 = (rb0.sp - 1248#64) + 0x1d0#64 := by
        rw [BitVec.add_assoc]; rfl
      have hp1c0 : ∀ R : SepProp,
          (ptsToU64 (((rb0.sp - 1248#64) + 0x1b8#64) + 8#64) .full namePtr ∗
            (ptsToU64 (((rb0.sp - 1248#64) + 0x1b8#64) + 16#64) .full
              (BitVec.ofNat 64 peerName.length) ∗ R)) =
          (ptsTo ((rb0.sp - 1248#64) + 0x1c0#64) .full
            (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 peerName.length)) ∗ R) := by
        intro R
        have ha2 : ((rb0.sp - 1248#64) + 0x1b8#64) + 16#64 = ((rb0.sp - 1248#64) + 0x1c0#64) + 8#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [← Carbon.sepConj_assoc, ha1c0, ha2, ← ptsToU64_pair_eq]
      rw [hp1c0, ha3]; unfold ptsToU64
      sym_steps 2; sym_branch hbr_cmn
      · exfalso
        have hb := beq_iff_eq.mp hbr_cmn
        have htn : (BitVec.ofNat 64 nameCap + 1#64).toNat = 0 := by rw [hb]; rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; omega
      · sym_steps 6
        have hb24_8 := words3_to_uninit24_8 ((rb0.sp - 1248#64) + 0x1b8#64)
          (BitVec.ofNat 64 nameCap) namePtr (BitVec.ofNat 64 peerName.length) devWord
        rw [ha1c0, ha3] at hb24_8
        refine reaches_inspect_regs fun rbPreTry hrbPreTry => ?_
        refine reaches_bupd_focus hb24_8 (by sep_frame; exact Entails.rfl)
          (postTarget := ctx ∗ regsOwn rbPreTry ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 64 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 24 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x1d0#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680 ∗
            readSavedFrame rb0 ∗
            VecHeapOwn m.Block nameCap namePtr peerName ∗
            MainCstrBufOwn m.Block cstrBufPtr [(p0, [0x69#8, 0x6e#8, 0x69#8, 0x74#8]), (p1, bs1), (p2, bs2)] ∗
            ptsTo strBufPtr .full (leBytes64 p0) ∗
            ptsTo (strBufPtr + 8#64) .full (leBytes64 4#64) ∗
            ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
            ptsTo (strBufPtr + 32#64) .full (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length)) ∗
            ptsToUninit (strBufPtr + 48#64) (16 * (strCap - 3)) ∗
            m.Block strBufPtr (16 * strCap) ∗ m.Heap pa2 sa2 ∗
            ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
            ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2 ∗ rest)
          (by dsimp only [pa2, sa2]; sep_perm) ?_
        rw [hrbPreTry]
        by_cases hbs2_z : bs2.length = 0
        · have hbs2_nil : bs2 = [] := List.eq_nil_of_length_eq_zero hbs2_z
          have hpa2_le : physAvail - 4 * IO_STEP_PHYS ≤ pa2 := by
            have := optAllocPhysCost_le_io_step had_len_fc; dsimp [pa2]; omega
          have hsa2_le : slotsAvail - 4 * IO_STEP_SLOTS ≤ sa2 := by
            have := optAllocSlotsCost_le_io_step (cliAddressAllocLen bs1); dsimp [sa2]; omega
          have hsret24 : ((rb0.sp - 1248#64) + 0x1b8#64).toNat + 24 ≤ 2 ^ 64 := by omega
          have h48_stk : 48 ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
          have hx1_z : BitVec.ofNat 64 bs2.length = 0#64 := by rw [hbs2_z]
          sym_call (cli_try_allocate_in_zero_ok ((rb0.sp - 1248#64) + 0x1b8#64) hparse_ctx)
          have hsimd_tr := mainSimdPreserved_step hsimd_ad hcs
          unfold ptsToU64
          sym_steps 3; sym_branch hbr_tbnz; sym_steps 3; rw [hbs2_z]; sym_branch hbr_cbz; sym_steps 2
          refine reaches_inspect_regs fun rb550 hrb550 => ?_
          have hb24 := out24_to_uninit ((rb0.sp - 1248#64) + 0x1b8#64) 0#64 0#64 1#64
          rw [ha1c0, ha1c8] at hb24; unfold ptsToU64 at hb24
          have hu32 := Carbon.ptsToUninit_add (addr := (rb0.sp - 1248#64) + 0x1b8#64)
            (m := 24) (n := 8) (by decide)
          rw [ha3] at hu32
          have hp550 :
              (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 devWord) ∗
                ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 0#64) ∗
                ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 namePtr) ∗
                VecHeapOwn m.Block nameCap namePtr peerName) ⊢
              ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550
                ((ValidCliArgv.init addrStr bundleStr).toCallVal peerName peerDev) := by
            dsimp only [ValidCliArgv.toCallVal]; rw [← hbs2, hbs2_nil]
            dsimp only [ParsedCallAt550]; unfold ptsToU64
            refine Entails.trans ?_ (sepExists_intro _ nameCap)
            refine Entails.trans ?_ (sepExists_intro _ 0)
            refine Entails.trans ?_ (sepExists_intro _ namePtr)
            refine Entails.trans ?_ (sepExists_intro _ 1#64)
            refine Entails.trans ?_ (sepExists_intro _ devWord)
            have hv0 : emp ⊢ VecHeapOwn m.Block 0 1#64 [] := by
              unfold VecHeapOwn; simp only [↓reduceIte]
              exact pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide⟩ Entails.rfl
            refine pure_sepConj_intro_left
              ⟨hdev_tr, hname_c63, by decide, by simp, fun h => absurd rfl h,
                by rw [hrb550], by rw [hrb550], by rw [hrb550],
                by rw [hrb550]; try rfl, by rw [hrb550]; try rfl⟩ ?_
            refine Entails.trans ?_ (Carbon.sepConj_mono Entails.rfl
              (Carbon.sepConj_mono Entails.rfl
                (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono Entails.rfl hv0))))
            sep_perm
          let post550 : SepProp :=
            ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
              ptsToUninit (rb0.sp - 1248#64) 64 ∗
              ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
              ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
              readSavedFrame rb0 ∗
              ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550
                ((ValidCliArgv.init addrStr bundleStr).toCallVal peerName peerDev) ∗
              MainCstrBufOwn m.Block cstrBufPtr pairs ∗
              MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest
          refine reaches_bupd_focus hb24 (by sep_frame; exact Entails.rfl) (postTarget := post550)
            (Entails.trans (Q := post550 ∗
                (ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
                  ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2))
              (by
                dsimp only [post550, pa2, sa2]; subst hp
                rw [join_frame_60_1056 (rb0.sp - 1248#64), hu32, hhead, eq_true hpure_vec, hbs0, hsl2_split, hbs2_z]
                unfold ptsToU64
                simp only [Carbon.pure_true, Carbon.emp_sepConj]
                refine Entails.trans (Q :=
                    (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 devWord) ∗
                      ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 0#64) ∗
                      ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 namePtr) ∗
                      VecHeapOwn m.Block nameCap namePtr peerName) ∗
                    (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
                      ptsToUninit (rb0.sp - 1248#64) 64 ∗
                      ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
                      (ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗
                        (ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 24 ∗
                          ptsToUninit ((rb0.sp - 1248#64) + 0x1d0#64) 8) ∗
                        ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680) ∗
                      readSavedFrame rb0 ∗
                      MainCstrBufOwn m.Block cstrBufPtr
                        [(p0, [0x69#8, 0x6e#8, 0x69#8, 0x74#8]), (p1, bs1), (p2, bs2)] ∗
                      (ptsTo strBufPtr .full (leBytes64 p0) ∗
                        ptsTo (strBufPtr + 8#64) .full (leBytes64 4#64) ∗
                        (ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
                          ptsTo (strBufPtr + 32#64) .full (leBytes64 p2 ++ leBytes64 0#64)) ∗
                        ptsToUninit (strBufPtr + 48#64) (16 * (strCap - 3)) ∗
                        m.Block strBufPtr (16 * strCap)) ∗
                      m.Heap (pa1 - optAllocPhysCost (cliAddressAllocLen bs1))
                        (sa1 - optAllocSlotsCost (cliAddressAllocLen bs1)) ∗
                      rest ∗
                      ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
                      ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2))
                  (by sep_perm) (Entails.trans (sepConj_mono_left _ hp550) (by sep_perm)))
              (sepConj_elim_left _ _)) ?_
          exact hsome peerName peerDev (haddr_eq.symm.trans had)
            cstrBufPtr strBufPtr strCap pa2 sa2 rb550 hpa2_le hsa2_le
            (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550])
            (by rw [hrb550]) (by rw [hrb550, h3]; rfl) (by rw [hrb550]; exact hsimd_tr)
        · have hbs2_pos : 1 ≤ bs2.length := Nat.pos_of_ne_zero hbs2_z
          have hbs2_fc : bs2.length ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
          have hbs2_max : bs2.length ≤ MAX_MALLOC_REQ :=
            Nat.le_trans hbs2_fc file_cap_le_max_malloc_req
          have htr_stk : 48 + m.mallocStackNeed ≤ mainStackRem m rstk := by
            dsimp [mainStackRem]; omega
          have htr_p : mallocPhysCost (1 * bs2.length) ≤ pa2 := by
            rw [Nat.one_mul]
            have := optAllocPhysCost_le_io_step had_len_fc
            have := mallocPhysCost_le_io_step hbs2_fc
            dsimp [pa2]; omega
          have htr_s : mallocSlotsCost (1 * bs2.length) ≤ sa2 := by
            rw [Nat.one_mul]
            have := optAllocSlotsCost_le_io_step (cliAddressAllocLen bs1)
            have := mallocSlotsCost_le_io_step bs2.length
            dsimp [sa2]; omega
          have hsret24 : ((rb0.sp - 1248#64) + 0x1b8#64).toNat + 24 ≤ 2 ^ 64 := by omega
          sym_call (cli_try_allocate_in_fresh_atom_ok m ((rb0.sp - 1248#64) + 0x1b8#64)
            bs2.length 1 1 pa2 sa2 deps.placement.parse hparse_ctx deps.runtimeCtx deps.mallocCtx)
          have hsimd_tr := mainSimdPreserved_step hsimd_ad hcs
          sym_open_inv as ⟨bundlePtr, hbun_nz, _, _, hbun_bnd⟩
          rw [Nat.one_mul] at hbun_bnd ⊢
          let pa3 := pa2 - mallocPhysCost bs2.length
          let sa3 := sa2 - mallocSlotsCost bs2.length
          have hpa3_le : physAvail - 4 * IO_STEP_PHYS ≤ pa3 := by
            have := optAllocPhysCost_le_io_step had_len_fc
            have := mallocPhysCost_le_io_step hbs2_fc
            dsimp [pa3, pa2]; omega
          have hsa3_le : slotsAvail - 4 * IO_STEP_SLOTS ≤ sa3 := by
            have := optAllocSlotsCost_le_io_step (cliAddressAllocLen bs1)
            have := mallocSlotsCost_le_io_step bs2.length
            dsimp [sa3, sa2]; omega
          unfold ptsToU64
          sym_steps 3; sym_branch hbr_tbnz; sym_steps 3; sym_branch hbr_cbz
          · exfalso
            have hb := beq_iff_eq.mp hbr_cbz
            have htn : (BitVec.ofNat 64 bs2.length).toNat = 0 := by rw [hb]; rfl
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; omega
          · sym_steps 3
            have hbs2_tn : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hmc_len : bs2.length = (BitVec.ofNat 64 bs2.length).toNat := hbs2_tn.symm
            have hmc_dst : bundlePtr.toNat + (BitVec.ofNat 64 bs2.length).toNat ≤ 2 ^ 64 := by
              rw [hbs2_tn]; exact hbun_bnd
            have hmc_src : p2.toNat + (BitVec.ofNat 64 bs2.length).toNat ≤ 2 ^ 64 := by
              rw [hbs2_tn]; omega
            rw [← hbs2_tn]
            sym_call (AbiCallOk.mono_ctx hmc_ctx
              (memcpy_uninit_sym_ok .discarded bs2 deps.placement.parse.sym_memcpy))
            have hsimd_mc := mainSimdPreserved_step hsimd_tr hcs
            sym_open_inv as ⟨_⟩
            rw [hbs2_tn]
            sym_steps 2
            refine reaches_inspect_regs fun rb550 hrb550 => ?_
            have hb24 := out24_to_uninit ((rb0.sp - 1248#64) + 0x1b8#64)
              0#64 (BitVec.ofNat 64 bs2.length) bundlePtr
            rw [ha1c0, ha1c8] at hb24; unfold ptsToU64 at hb24
            have hu32 := Carbon.ptsToUninit_add (addr := (rb0.sp - 1248#64) + 0x1b8#64)
              (m := 24) (n := 8) (by decide)
            rw [ha3] at hu32
            have hp550 :
                (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 devWord) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bs2.length)) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 namePtr) ∗
                  VecHeapOwn m.Block nameCap namePtr peerName ∗
                  ptsTo bundlePtr .full bs2 ∗
                  m.Block bundlePtr bs2.length) ⊢
                ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550
                  ((ValidCliArgv.init addrStr bundleStr).toCallVal peerName peerDev) := by
              dsimp only [ValidCliArgv.toCallVal]; rw [← hbs2]
              dsimp only [ParsedCallAt550]; unfold ptsToU64
              refine Entails.trans ?_ (sepExists_intro _ nameCap)
              refine Entails.trans ?_ (sepExists_intro _ bs2.length)
              refine Entails.trans ?_ (sepExists_intro _ namePtr)
              refine Entails.trans ?_ (sepExists_intro _ bundlePtr)
              refine Entails.trans ?_ (sepExists_intro _ devWord)
              have hv_bun :
                  (ptsTo bundlePtr .full bs2 ∗ m.Block bundlePtr bs2.length) ⊢
                  VecHeapOwn m.Block bs2.length bundlePtr bs2 := by
                unfold VecHeapOwn
                simp only [hbs2_z, ↓reduceIte, Nat.sub_self, Carbon.ptsToUninit_zero]
                exact pure_sepConj_intro_left
                  ⟨Nat.le_refl _, by omega, hbun_nz, hbun_bnd⟩ (by sep_perm)
              refine pure_sepConj_intro_left
                ⟨hdev_tr, hname_c63, by omega, Iff.rfl, fun _ => rfl,
                  by rw [hrb550], by rw [hrb550], by rw [hrb550],
                  by rw [hrb550], by rw [hrb550]⟩ ?_
              refine Entails.trans (Q :=
                  ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 devWord) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bs2.length)) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 namePtr) ∗
                  VecHeapOwn m.Block nameCap namePtr peerName ∗
                  (ptsTo bundlePtr .full bs2 ∗ m.Block bundlePtr bs2.length))
                (by sep_perm) ?_
              exact Carbon.sepConj_mono Entails.rfl
                (Carbon.sepConj_mono Entails.rfl
                  (Carbon.sepConj_mono Entails.rfl
                    (Carbon.sepConj_mono Entails.rfl hv_bun)))
            let post550 : SepProp :=
              ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
                ptsToUninit (rb0.sp - 1248#64) 64 ∗
                ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
                ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
                readSavedFrame rb0 ∗
                ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550
                  ((ValidCliArgv.init addrStr bundleStr).toCallVal peerName peerDev) ∗
                MainCstrBufOwn m.Block cstrBufPtr pairs ∗
                MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa3 sa3 ∗ rest
            refine reaches_bupd_focus hb24 (by sep_frame; exact Entails.rfl) (postTarget := post550)
              (Entails.trans (Q := post550 ∗
                  (ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
                    ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2))
                (by
                  dsimp only [post550, pa3, pa2, sa3, sa2]; subst hp
                  rw [join_frame_60_1056 (rb0.sp - 1248#64), hu32, hhead, eq_true hpure_vec, hbs0, hsl2_split]
                  unfold ptsToU64
                  simp only [Carbon.pure_true, Carbon.emp_sepConj]
                  refine Entails.trans (Q :=
                      (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 devWord) ∗
                        ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bs2.length)) ∗
                        ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 namePtr) ∗
                        VecHeapOwn m.Block nameCap namePtr peerName ∗
                        ptsTo bundlePtr .full bs2 ∗
                        m.Block bundlePtr bs2.length) ∗
                      (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
                        ptsToUninit (rb0.sp - 1248#64) 64 ∗
                        ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
                        (ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗
                          (ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 24 ∗
                            ptsToUninit ((rb0.sp - 1248#64) + 0x1d0#64) 8) ∗
                          ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680) ∗
                        readSavedFrame rb0 ∗
                        MainCstrBufOwn m.Block cstrBufPtr
                          [(p0, [0x69#8, 0x6e#8, 0x69#8, 0x74#8]), (p1, bs1), (p2, bs2)] ∗
                        (ptsTo strBufPtr .full (leBytes64 p0) ∗
                          ptsTo (strBufPtr + 8#64) .full (leBytes64 4#64) ∗
                          (ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
                            ptsTo (strBufPtr + 32#64) .full (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length))) ∗
                          ptsToUninit (strBufPtr + 48#64) (16 * (strCap - 3)) ∗
                          m.Block strBufPtr (16 * strCap)) ∗
                        m.Heap (pa1 - optAllocPhysCost (cliAddressAllocLen bs1) - mallocPhysCost bs2.length)
                          (sa1 - optAllocSlotsCost (cliAddressAllocLen bs1) - mallocSlotsCost bs2.length) ∗
                        rest ∗
                        ptsTo p0 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗
                        ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2))
                    (by sep_perm) (Entails.trans (sepConj_mono_left _ hp550) (by sep_perm)))
                (sepConj_elim_left _ _)) ?_
            exact hsome peerName peerDev (haddr_eq.symm.trans had)
              cstrBufPtr strBufPtr strCap pa3 sa3 rb550 hpa3_le hsa3_le
              (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550])
              (by rw [hrb550]) (by rw [hrb550, h3]; rfl) (by rw [hrb550]; exact hsimd_mc)

end LibsignalBinary.Proofs.Cli.MainExecParse
