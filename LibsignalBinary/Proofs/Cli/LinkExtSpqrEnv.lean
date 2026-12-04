/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.LinkPanicHook
import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj

/-!
# Stripped-Safe Environment, Placement Projections, & Panic Hook Wiring (`Cli.LinkExtSpqrEnv`)

Discharges `CliStartupPlacement`, `PanicHookExtraPlacement`, `CliSpqrPanicPlacement`,
`ProtocolRatchetPanicPlacement`, `EmptyEnviron`, `PanicHookAbortPre`, `CliPanicLocContracts`,
and stripped-safe Musl / Mallocng / `getauxval(AT_HWCAP)` / AES-feature lazy-init contracts from
`LibsignalCliFullPlacement` and `LibsignalCliStaticLoaded` (without instantiating
`MuslRustLeavesPlacement` or `MuslRustLeavesCtx`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv

open Arm64
open Arm64.Process (ProcessOutcome ElfImage)
open Carbon (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  tpidrOwn sigActionsOwn sigMaskOwn sigPendingOwn stdoutStream stderrStream fsEntries
  CodeAtomLoaded RODataAtomLoaded BssDataAtomInit AbiSpec AbiCallOk Reaches MachineRegs
  CalleeSavedPreserved StackBelow regsOwn GName VaGranularity
  sepExists_intro sepExists_elim sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left assert_pure_left
  ptsTo_append ptsTo_va_bound)
open Carbon.ObjLink (LinkPlacement)
open Carbon.Process (execveAuxvPtr execveEnvpPtr)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess cliProcessInputs)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout ErrnoOwn LibcPostInitCtx
  builtin_tlsAtom syscallAtom writeAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom
  memcpyAtom memsetAtom memmoveAtom getauxvalAtom errno_locationAtom
  encodeAuxvPairs lookupAuxvFirst
  memcpyUninitSpec memsetUninitSpec memsetSpec memmoveSpec memmoveInBufSpec
  memcpy_uninit_sym_ok memset_uninit_sym_ok memset_sym_ok memmove_sym_ok memmove_in_buf_sym_ok)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8 copyTlsTp8_mod8)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rdlAllocZeroedSpec callocNonOomSpec
  aarch64_have_lse_atomicsAtom rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom)
open VerifiedLibraries.Mallocng (MallocngIface MallocngCodeRodataCtx MallocngLibcAuxvCtx
  MallocngExtCodeCtx MallocngDepsIfaceAt CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred
  callocAtom malloc_allzeropAtom calloc_pq_sym_ok_at)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded
  LibsignalCliCoreLoaded LibsignalCliExtraLoaded CliAllLoadedCtx
  libsignalCliStaticLoaded_to_core libsignalCliStaticLoaded_to_panicHook
  libsignalCliStaticLoaded_to_cryptoFull libsignalCliStaticLoaded_to_cliAll
  libsignalCliStaticLoaded_to_extra libsignalCliStaticLoaded_to_syscall)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (CliPanicLocContracts PanicHookWritableInit)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (TransparentExecveStackLayout
  transparentAuxvEntries transparentRandomAddr)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (valid_and_sp envp_null_ptsTo)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraPlacement PanicHookExtraCtx)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron)
open LibsignalBinary.Proofs.Cli.LinkPanicHook (PanicHookAbortPre cliPanicLocContracts_of_ctx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement cliInputs0 cliMuslAllocDepsGib2)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx CliAbortEnv CliAbortTidEnv CliAbortPre)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (CliSpqrPanicPlacement CliSpqrPanicRoCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (sckaKeyInfoAtom)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicPlacement ProtocolRatchetPanicRoCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym
  hwcapCalleeSpec featuresAesInitInnerSpec featuresAesInitInnerHwSpec features_aes_init_inner_sym_ok)
open LibsignalBinary.Proofs.Spqr.CpuCheck (hwcapCallSpec)

/-! ## 1. Placement Projections from `LibsignalCliFullPlacement` -/

/-- Projects `CliStartupPlacement` from `LibsignalCliFullPlacement`. -/
theorem cliStartupPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) :
    CliStartupPlacement pl entryAddr where
  full := hfull
  cliAll := hfull.cliAll
  sym_errno := hfull.extra.sym_errno
  sym_getauxval := hfull.extra.sym_getauxval
  ven_getauxval_errno := hfull.extra.ven_getauxval_errno
  sym_memset := hfull.extra.sym_memset

/-- Projects `PanicHookExtraPlacement` from `LibsignalCliFullPlacement`. -/
theorem panicHookExtraPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) :
    PanicHookExtraPlacement pl where
  sym_tls_local_panic_count := hfull.extra.sym_tls_local_panic_count
  sym_tls_current := hfull.extra.sym_tls_current
  sym_syscall := hfull.sym_syscall
  sym_write := hfull.extra.sym_write
  sym_cp := hfull.extra.sym_cp
  sym_cp_c := hfull.extra.sym_cp_c
  ndef_cp_c := hfull.extra.ndef_cp_c
  sym_ret := hfull.runtime.sym_syscall_ret
  sym_memcpy := hfull.runtime.sym_memcpy
  sym_lse := hfull.extra.sym_lse
  sym_cas4_acq := hfull.extra.sym_cas4_acq
  sym_swp4_rel := hfull.extra.sym_swp4_rel
  sym_fmt_pad := hfull.extra.sym_fmt_pad
  sym_fmt_write_str := hfull.extra.sym_fmt_write_str
  sym_str_display := hfull.extra.sym_str_display
  sym_u32_display := hfull.extra.sym_u32_display
  alias_stderr_write_all := hfull.extra.alias_stderr_write_all
  alias_stderr_write_fmt := hfull.extra.alias_stderr_write_fmt
  alias_drop_io_result := hfull.extra.alias_drop_io_result
  alias_do_reserve := hfull.extra.alias_do_reserve
  alias_lanon_381 := hfull.extra.alias_lanon_381
  alias_lanon_203 := hfull.extra.alias_lanon_203
  alias_str_any_type_id := hfull.extra.alias_str_any_type_id
  alias_lanon_567 := hfull.extra.alias_lanon_567
  broken_pipe_align8 := hfull.extra.broken_pipe_align8
  broken_pipe_bound := hfull.extra.broken_pipe_bound
  lanon_221_ne0 := hfull.extra.lanon_221_ne0
  lanon_228_ne0 := hfull.extra.lanon_228_ne0
  lanon_124_ne0 := hfull.extra.lanon_124_ne0
  lanon_125_ne0 := hfull.extra.lanon_125_ne0
  str_off271_ne0 := hfull.extra.str_off271_ne0

/-- Projects `CliSpqrPanicPlacement` from `LibsignalCliFullPlacement`. -/
theorem cliSpqrPanicPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) :
    CliSpqrPanicPlacement pl where
  sym_ck_next_chain_key := hfull.extra.sym_ck_next_chain_key
  no_ven_ck_panic := hfull.extra.no_ven_ck_panic
  no_ven_nki_panic := hfull.extra.no_ven_nki_panic
  no_ven_recv_panic_166 := hfull.extra.no_ven_recv_panic_166
  no_ven_recv_panic_155 := hfull.extra.no_ven_recv_panic_155
  no_ven_recv_panic_164 := hfull.extra.no_ven_recv_panic_164
  no_ven_ek_ct2_panic := hfull.extra.no_ven_ek_ct2_panic
  ro145_nz := hfull.extra.ro145_nz
  ro155_nz := hfull.extra.ro155_nz
  ro160_nz := hfull.extra.ro160_nz
  ro164_nz := hfull.extra.ro164_nz
  ro166_nz := hfull.extra.ro166_nz
  ro_str761_nz := hfull.extra.ro_str761_nz
  ro_str811_nz := hfull.extra.ro_str811_nz

/-- Projects `ProtocolRatchetPanicPlacement` from `LibsignalCliFullPlacement`. -/
theorem protocolRatchetPanicPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) :
    ProtocolRatchetPanicPlacement pl where
  ro287_nz := hfull.extra.ro287_nz
  ro288_nz := hfull.extra.ro288_nz
  ro293_nz := hfull.extra.ro293_nz
  ro294_nz := hfull.extra.ro294_nz
  ro321_nz := hfull.extra.ro321_nz
  ro_str5a1_nz := hfull.extra.ro_str5a1_nz
  ro_str4d_nz := hfull.extra.ro_str4d_nz

/-! ## 2. Persistent Context Projections from `LibsignalCliStaticLoaded` & `CliMainStartupCtx` -/

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B := by
  exact Entails.trans (by sep_frame) (sepConj_mono hA hB)

theorem staticLoaded_to_runtime {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ RuntimeLoadedCtx pl := by
  refine Entails.trans (libsignalCliStaticLoaded_to_core h) ?_
  dsimp only [LibsignalCliCoreLoaded]
  sep_frame

theorem staticLoaded_to_panicHookExtra {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ PanicHookExtraCtx pl := by
  have hextra := libsignalCliStaticLoaded_to_extra h
  have hcore := libsignalCliStaticLoaded_to_core h
  have hrt := staticLoaded_to_runtime h
  have hsys := libsignalCliStaticLoaded_to_syscall h
  have hwrt : ctx ⊢ CodeAtomLoaded writeAtom pl := by
    refine Entails.trans hcore ?_
    dsimp only [LibsignalCliCoreLoaded]; sep_frame
  have hrt_musl : ctx ⊢
      CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl ∗
      CodeAtomLoaded memcpyAtom pl := by
    refine Entails.trans hrt ?_
    dsimp only [RuntimeLoadedCtx]; sep_frame
  have hex_rt : ctx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Runtime.cst16_off90Atom pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl := by
    refine Entails.trans hextra ?_
    dsimp only [LibsignalCliExtraLoaded]; sep_frame
  refine Entails.trans (dup_ctx hex_rt (dup_ctx hsys (dup_ctx hwrt hrt_musl))) ?_
  dsimp only [PanicHookExtraCtx]; sep_perm

theorem staticLoaded_to_cliSpqrPanicRo {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliSpqrPanicRoCtx pl := by
  refine Entails.trans (libsignalCliStaticLoaded_to_extra h) ?_
  dsimp only [LibsignalCliExtraLoaded, CliSpqrPanicRoCtx]; sep_frame

theorem staticLoaded_to_protocolRatchetPanicRo {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ ProtocolRatchetPanicRoCtx pl := by
  refine Entails.trans (libsignalCliStaticLoaded_to_extra h) ?_
  dsimp only [LibsignalCliExtraLoaded, ProtocolRatchetPanicRoCtx]; sep_frame

theorem staticLoaded_to_sckaInfo {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ RODataAtomLoaded sckaKeyInfoAtom pl := by
  refine Entails.trans (libsignalCliStaticLoaded_to_extra h) ?_
  dsimp only [LibsignalCliExtraLoaded, sckaKeyInfoAtom]; sep_frame

theorem staticLoaded_to_memset {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CodeAtomLoaded memsetAtom pl := by
  refine Entails.trans (libsignalCliStaticLoaded_to_cliAll h) ?_
  dsimp only [CliAllLoadedCtx]; sep_frame

theorem staticLoaded_to_memcpy {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl := by
  refine Entails.trans (staticLoaded_to_runtime h) ?_
  dsimp only [RuntimeLoadedCtx]; sep_frame

theorem staticLoaded_to_memmove_memcpy {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl := by
  have hmm : ctx ⊢ CodeAtomLoaded memmoveAtom pl := by
    refine Entails.trans (libsignalCliStaticLoaded_to_core h) ?_
    dsimp only [LibsignalCliCoreLoaded]; sep_frame
  exact dup_ctx hmm (staticLoaded_to_memcpy h)

theorem staticLoaded_to_calloc_allzerop {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    (ctx ⊢ CodeAtomLoaded callocAtom pl) ∧ (ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl) := by
  have hext : ctx ⊢ MallocngExtCodeCtx pl := by
    refine Entails.trans (libsignalCliStaticLoaded_to_cliAll h) ?_
    dsimp only [CliAllLoadedCtx]; sep_frame
  exact ⟨Entails.trans hext (by dsimp only [MallocngExtCodeCtx]; sep_frame),
         Entails.trans hext (by dsimp only [MallocngExtCodeCtx]; sep_frame)⟩

/-! ## 3. `CliMainStartupCtx` Projections, `EmptyEnviron`, & `cliPanicLocContracts_holds` -/

theorem mainCtx_to_staticLoaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {sp0 : BitVec 64} {i : Inputs}
    {phdrAddr tdataVaddr entryAddr tp : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m
      (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗
        SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes := by
  dsimp only [CliMainStartupCtx]; sep_frame

theorem mainCtx_to_excuseCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {sp0 : BitVec 64} {i : Inputs}
    {phdrAddr tdataVaddr entryAddr tp : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m
      (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗
        SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      SampleNttExcuseCtx onExit pl := by
  dsimp only [CliMainStartupCtx]; sep_frame

theorem mainCtx_to_mCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ExtraLoaded : SepProp} {sp0 : BitVec 64} {i : Inputs}
    {phdrAddr entryAddr tp : BitVec 64} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢ m.Ctx := by
  dsimp only [CliMainStartupCtx]; sep_frame

theorem mainCtx_to_maxLogOff {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ExtraLoaded : SepProp} {sp0 : BitVec 64} {i : Inputs}
    {phdrAddr entryAddr tp : BitVec 64} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      MaxLogOffCtx pl := by
  dsimp only [CliMainStartupCtx]; sep_frame

theorem mainCtx_to_lse {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr : BitVec 64} (hfull : LibsignalCliFullPlacement pl entryAddr)
    {m : MallocngIface onExit pl} {ExtraLoaded : SepProp} {sp0 : BitVec 64} {i : Inputs}
    {phdrAddr tp : BitVec 64} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag := by
  rw [hfull.extra.sym_lse]
  dsimp only [CliMainStartupCtx]; sep_frame

private theorem execveEnvpPtr_align8 {sp0 : BitVec 64} (hsp : sp0.toNat % 16 = 0)
    (inputs : Arm64.Process.ProcessInputs) :
    (execveEnvpPtr sp0 inputs).toNat % 8 = 0 := by
  dsimp only [execveEnvpPtr]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Discharges `EmptyEnviron` directly from `CliMainStartupCtx`. -/
private theorem mainCtx_to_emptyEnviron {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr : BitVec 64} (hfull : LibsignalCliFullPlacement pl entryAddr)
    {m : MallocngIface onExit pl} {ExtraLoaded : SepProp} [SepPersistent ExtraLoaded]
    {sp0 : BitVec 64} {i : Inputs} {phdrAddr tp : BitVec 64} {phnum : Nat}
    {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      EmptyEnviron pl .discarded .discarded (execveEnvpPtr sp0 (cliInputs0 i)) := by
  let ctx := CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
  have henvPtr : ctx ⊢ ptsToU64 (pl.symAddr "__environ") .discarded
      (execveEnvpPtr sp0 (cliInputs0 i)) := by
    dsimp only [ctx, CliMainStartupCtx]; sep_frame
  have hstk : ctx ⊢ TransparentExecveStackLayout sp0 (cliInputs0 i) phdrAddr 56 phnum entryAddr := by
    dsimp only [ctx, CliMainStartupCtx]; sep_frame
  have hnull0 : TransparentExecveStackLayout sp0 (cliInputs0 i) phdrAddr 56 phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp0 (cliInputs0 i)) .discarded 0#64 := by
    have h := envp_null_ptsTo (sp := sp0) (inputs := cliInputs0 i)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)
    have henvp_nil : (cliInputs0 i).envp = [] := rfl
    simpa [henvp_nil] using h
  have hnull : ctx ⊢ ptsToU64 (execveEnvpPtr sp0 (cliInputs0 i)) .discarded 0#64 :=
    Entails.trans hstk hnull0
  have hvsp : ctx ⊢ ⌜(cliInputs0 i).Valid ∧ sp0 = _ ∧ sp0.toNat % 16 = 0⌝ :=
    Entails.trans hstk valid_and_sp
  have hbnd : ctx ⊢ ⌜(execveEnvpPtr sp0 (cliInputs0 i)).toNat + 8 ≤ USER_VA_LIMIT⌝ := by
    refine Entails.trans hnull ?_
    simpa [Carbon.ptsToU64, leBytes64] using
      ptsTo_va_bound (addr := execveEnvpPtr sp0 (cliInputs0 i)) (dq := .discarded)
        (bs := leBytes64 0#64) (by decide)
  refine Entails.trans (dup_ctx hvsp (dup_ctx hbnd (dup_ctx henvPtr hnull))) ?_
  apply pure_sepConj_elim_left
  rintro ⟨_, _, hsp16⟩
  apply pure_sepConj_elim_left
  intro hbnd_va
  have hbnd8 : (execveEnvpPtr sp0 (cliInputs0 i)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [USER_VA_LIMIT] at hbnd_va; omega
  have hpure_env : (execveEnvpPtr sp0 (cliInputs0 i)).toNat % 8 = 0 ∧
      (execveEnvpPtr sp0 (cliInputs0 i)).toNat + 8 ≤ 2 ^ 64 ∧
      (pl.symAddr "__environ").toNat % 8 = 0 ∧ (pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64 :=
    ⟨execveEnvpPtr_align8 hsp16 (cliInputs0 i), hbnd8,
      hfull.extra.environ_align, hfull.extra.environ_bound⟩
  dsimp only [EmptyEnviron]
  refine Entails.trans (assert_pure_left (Carbon.pure_intro hpure_env)) ?_
  sep_perm

/-- Entails `PanicHookAbortPre` from `CliAbortPre (CliAbortTidEnv pl Q tp tdataBytes)` using
`MuslRustTlsPhdrLayout.tdata_len` (`tdataBytes.length = 48`) and `hfull.tp_tls_bound`. -/
private theorem cliAbortPre_to_panicHookAbortPre {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (Q : Outcome → Prop) :
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    CliAbortPre (CliAbortTidEnv pl Q tp tdataBytes) ⊢ PanicHookAbortPre onExit pl tp := by
  intro tp onExit
  have htp_mod : tp.toNat % 8 = 0 := copyTlsTp8_mod8 (pl.atomAddr builtin_tlsAtom.id)
  have hp16_bnd : (tp + 0x10#64).toNat + 80 ≤ 2 ^ 64 := hfull.tp_tls_bound
  have hp16_mod : (tp + 0x10#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; change (tp.toNat + 16) % 2 ^ 64 % 8 = 0; omega
  have hp40_eq : tp + 0x40#64 = (tp + 0x10#64) + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  have hp40_nat : (tp + 0x40#64).toNat = (tp + 0x10#64).toNat + 48 := by
    rw [hp40_eq, BitVec.toNat_add]; change ((tp + 0x10#64).toNat + 48) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have htls40_align : (tp + 0x40#64).toNat % 8 = 0 := by omega
  have htls40_bound : (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have htlen : tdataBytes.length = 48 := htls.tdata_len
  have hrep32 : List.replicate 32 (0#8 : BitVec 8) =
      List.replicate 24 0#8 ++ List.replicate 8 0#8 := rfl
  have hsplit_tls : ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ⊢
      ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) := by
    rw [hrep32]
    have hb1 : tdataBytes.length + (List.replicate 24 (0#8 : BitVec 8) ++ List.replicate 8 0#8).length ≤
        2 ^ 64 := by simp [htlen]
    rw [ptsTo_append (addr := tp + 16#64) (dq := .full) (bs1 := tdataBytes) hb1]
    have hadj : (tp + 16#64) + BitVec.ofNat 64 tdataBytes.length = tp + 0x40#64 := by
      rw [htlen]; exact hp40_eq.symm
    rw [hadj]
    have hb2 : (List.replicate 24 (0#8 : BitVec 8)).length + (List.replicate 8 (0#8 : BitVec 8)).length ≤
        2 ^ 64 := by simp
    rw [ptsTo_append (addr := tp + 0x40#64) (dq := .full) (bs1 := List.replicate 24 0#8)
      (bs2 := List.replicate 8 0#8) hb2]
    sep_frame
  dsimp only [CliAbortPre, CliAbortTidEnv, CliAbortEnv, PanicHookAbortPre]
  apply sepExists_elim
  intro curEntries
  rw [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left
  intro hQ
  refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
  refine Entails.trans ?_ (sepExists_intro _ (fun _ => ({} : Arm64.SigAction)))
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
  refine Entails.trans ?_ (sepExists_intro _ curEntries)
  have hpure : (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧
      (({} : Arm64.SigAction)).handler = Arm64.SIG_DFL ∧
      (0#64 &&& Arm64.SIGABRT_BIT) = 0#64 ∧
      (∀ errBytes (fs : Arm64.FsState),
        errBytes ∈ CryptoVerification.SignalSession.cliAbortStderrBanners →
        fs.entries = curEntries →
        onExit { exitCode := 134#64, signal := some 6, stdout := [], stderr := errBytes, fs := fs }) := by
    refine ⟨htls40_align, htls40_bound, rfl, by simp, ?_⟩
    intro errBytes fs hban _
    exact ⟨.aborted, hQ, rfl, rfl, rfl, hban⟩
  refine Entails.trans ?_ (Carbon.pure_sepConj_intro_left hpure Entails.rfl)
  refine Entails.trans (Q := ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full curEntries) ?_ Entails.rfl
  have hkeep : (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 168#64) .discarded 1#32 ∗
      ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      Carbon.RWDataAtomInit VerifiedLibraries.RustStd.rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ BssDataAtomInit VerifiedLibraries.MuslRust.abort_lockAtom pl ∗
      sigActionsOwn (fun _ => {}) ∗ Carbon.sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ Carbon.fdOwn 1#64 .full Carbon.stdioOutFdEntry ∗
      Carbon.fdOwn 2#64 .full Carbon.stdioOutFdEntry ∗ stderrStream []) ∗
      stdoutStream [] ∗ fsEntries .full curEntries ⊢
      ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full curEntries := by
    sep_frame
  refine Entails.trans hkeep ?_
  sep_rw [hsplit_tls]
  sep_perm

/-- **Export 2**: Discharges `CliPanicLocContracts` on `mainCtx` and `CliAbortPre abortTidEnv`. -/
theorem cliPanicLocContracts_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let hpl := cliStartupPlacement_of_full hfull
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hpl sp0 i Q phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m
      (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗
        SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortTidEnv := CliAbortTidEnv pl Q tp tdataBytes
    CliPanicLocContracts onExit pl mainCtx m.Heap (CliAbortPre abortTidEnv) := by
  intro onExit hpl tp m mainCtx abortTidEnv
  have hstat : mainCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_staticLoaded
  exact cliPanicLocContracts_of_ctx m tp (execveEnvpPtr sp0 (cliInputs0 i)) lseFlag
    (CliAbortPre abortTidEnv)
    hfull.extra.lanon_381_ne0 hfull.panicHook hfull.runtime
    (panicHookExtraPlacement_of_full hfull)
    (libsignalCliStaticLoaded_to_panicHook hstat)
    (staticLoaded_to_runtime hstat)
    (staticLoaded_to_panicHookExtra hstat)
    mainCtx_to_mCtx
    (by dsimp only [mainCtx, CliMainStartupCtx]; sep_frame)
    (by dsimp only [mainCtx, CliMainStartupCtx]; sep_frame)
    (mainCtx_to_lse hfull)
    (mainCtx_to_emptyEnviron hfull)
    (cliAbortPre_to_panicHookAbortPre hfull htls Q)

/-! ## 4. Stripped-Safe Musl, Mallocng `calloc` (`10,908`), & `getauxval(AT_HWCAP)` Contracts -/

private theorem lift_abiCallOk_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx0 ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hc : ctx ⊢ ctx0) (hok : AbiCallOk onExit entry ctx0 spec) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hok rb cap hsp hcap)
  exact sepConj_mono hc Entails.rfl

theorem cli_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  lift_abiCallOk_ctx (staticLoaded_to_memcpy hstat)
    (memcpy_uninit_sym_ok dq srcBs hfull.runtime.sym_memcpy)

theorem cli_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
  lift_abiCallOk_ctx (staticLoaded_to_memset hstat)
    (memset_uninit_sym_ok hfull.extra.sym_memset)

theorem cli_memset_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memset") ctx (memsetSpec oldBs) :=
  lift_abiCallOk_ctx (staticLoaded_to_memset hstat)
    (memset_sym_ok oldBs hfull.extra.sym_memset)

theorem cli_memmove_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs srcBs) :=
  lift_abiCallOk_ctx (staticLoaded_to_memmove_memcpy hstat)
    (memmove_sym_ok dq dstBs srcBs hfull.extra.sym_memmove hfull.runtime.sym_memcpy
      hfull.ndef_memcpy hfull.extra.ven_memmove_memcpy)

theorem cli_memmove_in_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  lift_abiCallOk_ctx (staticLoaded_to_memmove_memcpy hstat)
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff hfull.extra.sym_memmove
      hfull.runtime.sym_memcpy hfull.ndef_memcpy hfull.extra.ven_memmove_memcpy)

/-- `calloc` contract on `cliMkMallocngGib2` up to `CALLOC_ALLZEROP_ZERO_MAX` (`10,908` B). -/
theorem cli_calloc_gib2_10908_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (pa sa stackNeed : Nat) (hstack : 4928 ≤ stackNeed) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa stackNeed) := by
  intro onExit m
  have ⟨hcalloc, hallzerop⟩ := staticLoaded_to_calloc_allzerop hstat
  have hbase := calloc_pq_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ)
    hfull.mallocng hfull.cliAll.mallocngExt
    (MallocngDepsIfaceAt.ofMuslAllocDeps
      (cliMuslAllocDepsGib2 onExit hfull.cliAll hfull.extra.sym_errno))
    hm hcalloc hallzerop (cli_memset_uninit_ok hfull hstat) pa sa
    (fun _ _ _ _ _ _ _ h1 hle hpc _ _ _ hP hstep =>
      LibsignalBinary.Proofs.Protocol.PoolAlloc1.gib2IfacePred_slotted h1
        (Nat.lt_of_le_of_lt hle (by decide)) hpc hP hstep)
    (hmeta_guard := fun _ _ _ _ _ _ => trivial)
  exact abiCallOk_frame_conseq (cliShaHwStorageInv pl) hbase hstack
    (fun _ => by
      dsimp only [callocNonOomSpec, VerifiedLibraries.Mallocng.callocNonOomSpec,
        VerifiedLibraries.Mallocng.callocStepSpec,
        m, cliMkMallocngGib2, cliMkMallocngGib2Raw, VerifiedLibraries.Mallocng.mkMallocngIfaceGib2,
        mallocngWithFrame]
      sep_perm)
    (fun _ _ => by
      dsimp only [callocNonOomSpec, VerifiedLibraries.Mallocng.callocNonOomSpec,
        VerifiedLibraries.Mallocng.callocStepSpec,
        m, cliMkMallocngGib2, cliMkMallocngGib2Raw, VerifiedLibraries.Mallocng.mkMallocngIfaceGib2,
        mallocngWithFrame]
      sep_perm)

/-- `___rust_alloc_zeroed` contract on `cliMkMallocngGib2` up to `CALLOC_ALLZEROP_ZERO_MAX`. -/
theorem cli_rust_alloc_zeroed_gib2_10908_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) := by
  intro onExit m
  simpa using hrt.rust_alloc_zeroed_ok m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928
    (staticLoaded_to_runtime hstat)
    (cli_calloc_gib2_10908_ok hfull i Q sp0 γ hstat hm pa sa 4928 (Nat.le_refl _))

end LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
