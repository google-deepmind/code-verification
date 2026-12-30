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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.StartupCli.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase

/-!
# `libsignal-cli` Whole-Process Loader, `CpuProfile`, Transparent Stack-to-`argv`, & `Mallocng` Helpers (`Cli.MainExecStartup1`)

Proves:
1. `cliDefaultCpuProfile`, `CliCpuFeatures`, `cpuProfileOwn` feature entailments (`CliCpuCryptoCtx`,
   `cpuProfileOwn_cli_lseFlagGuard`), `OutcomeMatchesProcess` injectivity, `CliRunsTo` determinism,
   `cliRun` characterization, and `CpuProfile`-universal `cliRunsTo_of_execAt_at` /
   `cliRun_eq_none_of_runsTo_unmatched_at_cpu`,
2. `ElfImage.loadState` CPU-profile transfer (`loadState_cpu_transfer`, `loadState_ok_iff_baseline`,
   `loadState_carve_of_baseline`), zero-`FsValid` `cliProcessInputs` `loadState` non-vacuity
   (`cli_loadState_ok`), and `VaGranularity`-polymorphic initial world unpacking (`cli_world_init_at`)
   over `TransparentExecveStackLayout`,
3. Zero-`ExecveInfoUnfold` `CliArgvCstrsOwn` extraction (`transparent_cliArgvCstrsOwn`) via
   `LibsignalBinary.Proofs.Runtime.StartupCli.Top`,
4. `mkMallocngIfaceGib2_hasBlockVaLimit`, `cliMuslAllocDepsGib2` (`.gib2`), `D1.A` `SampleNttStuckAdequacyDetAt`,
   `CliStartupPlacement`, and `.init_array` / `.fini_array` `.data.rel.ro` projection
   (`staticLoaded_to_muslStartCtx`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecStartup1

open Arm64 ProofLib
open Arm64.Process (ElfImage MtState MtStep MtStepReachesTrace MtSteps MtStepU
  ProcessInputs ProcessInit ProcessOutcome ProcessTerminatedOutcome
  ProcessRunsTo Tid ArgsValid FsValid MAX_ARG_STRLEN STACK_BASE_MIN
  argBytes argLimit bytesOfString buildInitialStack initFsState entryInExecRegion)
open AtomSep (SepProp SepPersistent Dfrac GName VaGranularity Entails MachineRegs ExecAt
  fullStateWorldAt fullStateWorldTreeAt fullStateWorldTreeAt_eq stateBaseWorldTreeAt_eq
  memPool StackBelow ptsTo ptsToU32 ptsToU64 ptsTo_append
  regsOwn tpidrOwn brkOwn physMem fdCredit vaSlotsAt vaSlotsAt_add
  sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn
  stdinStream fdOwn stdioOutFdEntry stdoutStream stderrStream fsTreeOwn
  countFreeDynamicFds countFreeDynamicFds_initFsState countFreeVaSlotsAt pers_dup pure_intro
  pure_sepConj_elim_left sepExists_elim sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right bupd_bind bupd_frame_l
  bupd_frame_r bupd_mono ghostNatMapAuth ghostNatMapFrag ghostNatMap_lookup protNoneRange
  stopAllowed cpuProfileOwn cpuProfileOwn_dup
  cpuLse cpuCrc32 cpuRdm cpuAes cpuPmull cpuSha1 cpuSha256 cpuSha2 cpuSha512 cpuSha3
  cpuLse_of_profile cpuCrc32_of_profile cpuRdm_of_profile cpuAes_of_profile cpuPmull_of_profile
  cpuSha1_of_profile cpuSha256_of_profile cpuSha2_of_profile cpuSha512_of_profile cpuSha3_of_profile
  elf_loadState_adequacy_fsTree_at_cpu
  elf_loadState_adequacy_or_stop_fsTree_at_cpu
  elf_loadState_adequacy_or_stop_mt_fsTree_at_cpu pureMem_not_mt_processRunsTo_of_steps_diverges)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom TargetRef CodeAtomLoaded RODataAtomLoaded
  relocSiteAt dataAtomRealizesSlice dataAtomRealizesBytes)
open AtomSep.Process (initMachineRegs memPool_split_at_bound execveStackBaseNat execveArgvPtr
  loadState_ok_of_valid loadState_state_props loadState_cpu_eq
  loadState_vaSlots_and_sigAltStack_at loadState_sigActions loadState_sigMask_and_sigPending)
open VerifiedLibraries.MuslRust (MuslAllocDepsCtx MuslAllocVmaDepsIfaceAt
  muslAllocVmaDepsIfaceAt muslAllocVmaDepsIfaceAt_ctx errno_locationAtom getauxvalAtom memsetAtom
  crtbegin_initAtom crtbegin_finiAtom do_initAtom do_finiAtom
  muslRustStartCtx startCRustCtx libcStartMainRustCtx libcStartInitRustCtx libcExitFiniRustCtx
  initLibcRustCtx doInitCtx doFiniCtx ErrnoOwn)
open VerifiedLibraries.Mallocng (HasBlockVaLimit MallocngPlacement MallocngLoadedAtoms
  mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred sepList mallocCtxSep metaAreaSep freeMetaNodeSep
  groupSepAt malloc_contextAtom malloc_lockAtom malloc_replacedAtom)
open VerifiedLibraries.RustStd (s_00090Atom cb_aarch64_cpu_features_init_array_s8Atom
  init_have_lse_atomicsAtom lseFlagGuard lseFlagGuard_of_cpuLse)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess OutcomeOrExcusedAbort
  CliReachesSampleNttStuck cliAbortStderrBanners cliProcessInputs processInputs CliRunsTo cliRun fsView
  PrintableAsciiArg ArgvFitsInitialStack LoadablePath)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  sampleNttStuckAtPl_to_elf stopAllowed_entails_sampleNttExcuseCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliStaticLoaded)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  TransparentExecveStackLayout ArgvCstrsOwn cstrAddrsFrom
  transparentInitialSp transparentArgvAddrs transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (
  loadState_transparent_sp loadState_transparent_stack_extract
  transparent_argvAddrs_eq transparent_argvPairs_length transparent_argvCstrsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttExcuseCtx SampleNttStuckAdequacy)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (printableAsciiArg_bytesOfString
  argvFitsInitialStack_count_and_len CliArgvCstrsOwn)

/-! ## 1. CLI `CpuProfile`, `OutcomeMatchesProcess` Injectivity, `CliRunsTo` Uniqueness, & `cliRun` -/

/-- Default valid AArch64 CPU profile consistent with `libsignal-cli`'s pinned `AT_HWCAP`
(`0x2319fb`, `AT_HWCAP2 = 0`). -/
@[expose] def cliDefaultCpuProfile : Arm64.CpuProfile :=
  { lse := true, crc32 := true, rdm := true, aes := true, pmull := true,
    sha1 := true, sha256 := true, sha512 := true, sha3 := true }

theorem cliDefaultCpuProfile_valid : cliDefaultCpuProfile.Valid := by
  decide

theorem cliDefaultCpuProfile_auxvConsistent (i : Inputs) :
    cliDefaultCpuProfile.AuxvConsistent (cliProcessInputs i).init.auxv := by
  change cliDefaultCpuProfile.AuxvConsistent { hwcap := 0x2319fb#64 }
  decide

/-- Architectural feature flags implied by `c.Valid ∧ c.AuxvConsistent (cliProcessInputs i).init.auxv`
for `libsignal-cli`'s pinned auxiliary vector (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`). -/
@[expose] def CliCpuFeatures (c : Arm64.CpuProfile) : Prop :=
  c.lse = true ∧ c.crc32 = true ∧ c.rdm = true ∧ c.aes = true ∧ c.pmullEnabled = true ∧
  c.sha1 = true ∧ c.sha256 = true ∧ c.sha512Enabled = true ∧ c.sha3 = true ∧ c.sve = false

private theorem bit64_getLsbD_eq (b : Bool) (n k : Nat) (hk : k < 64) :
    (Arm64.CpuProfile.bit64 b n).getLsbD k = (b && decide (n = k)) := by
  cases b
  · simp [Arm64.CpuProfile.bit64]
  · simp only [Arm64.CpuProfile.bit64, ↓reduceIte, Bool.true_and, BitVec.getLsbD_shiftLeft, hk,
      decide_true, BitVec.getLsbD_one]
    by_cases hnk : n = k
    · subst hnk; simp
    · by_cases hlt : k < n
      · simp [hlt, hnk]
      · have hne : k - n ≠ 0 := by omega
        simp [hlt, hnk, hne]

theorem cliCpuFeatures_of_auxv {i : Inputs} {c : Arm64.CpuProfile}
    (hvalid : c.Valid) (hauxv : c.AuxvConsistent (cliProcessInputs i).init.auxv) :
    CliCpuFeatures c := by
  have _ := hvalid
  have hhw : (0x2319fb#64 &&& Arm64.CpuProfile.hwcapMask) = c.hwcap := hauxv.1
  have hbit : ∀ (k : Nat), k < 64 →
      (c.hwcap).getLsbD k = (0x2319fb#64 &&& Arm64.CpuProfile.hwcapMask).getLsbD k := by
    intro k _; rw [← hhw]
  have hbit_eval : ∀ (k : Nat) (hk : k < 64),
      (c.hwcap).getLsbD k =
        (decide (0 = k) || decide (1 = k) || (c.aes && decide (3 = k)) ||
         (c.pmullEnabled && decide (4 = k)) || (c.sha1 && decide (5 = k)) ||
         (c.sha256 && decide (6 = k)) || (c.crc32 && decide (7 = k)) ||
         (c.lse && decide (8 = k)) || (c.fp16 && decide (9 = k)) ||
         (c.fp16 && decide (10 = k)) || (c.rdm && decide (12 = k)) ||
         (c.lrcpc && decide (15 = k)) || (c.sha3 && decide (17 = k)) ||
         (c.dotprod && decide (20 = k)) || (c.sha512Enabled && decide (21 = k)) ||
         (c.sve && decide (22 = k)) || (c.dit && decide (24 = k)) ||
         (c.lrcpc2Enabled && decide (26 = k))) := by
    intro k hk
    simp only [Arm64.CpuProfile.hwcap, BitVec.getLsbD_or, bit64_getLsbD_eq _ _ k hk, Bool.true_and]
  have get_k : ∀ (k : Nat) (hk : k < 64) (v : Bool),
      (0x2319fb#64 &&& Arm64.CpuProfile.hwcapMask).getLsbD k = v →
      (c.hwcap).getLsbD k = v := fun k hk _ hv => (hbit k hk).trans hv
  have h_lse : c.lse = true := by
    have h := get_k 8 (by decide) true (by decide); rw [hbit_eval 8 (by decide)] at h; simpa using h
  have h_crc32 : c.crc32 = true := by
    have h := get_k 7 (by decide) true (by decide); rw [hbit_eval 7 (by decide)] at h; simpa using h
  have h_rdm : c.rdm = true := by
    have h := get_k 12 (by decide) true (by decide); rw [hbit_eval 12 (by decide)] at h; simpa using h
  have h_aes : c.aes = true := by
    have h := get_k 3 (by decide) true (by decide); rw [hbit_eval 3 (by decide)] at h; simpa using h
  have h_pmull : c.pmullEnabled = true := by
    have h := get_k 4 (by decide) true (by decide); rw [hbit_eval 4 (by decide)] at h; simpa using h
  have h_sha1 : c.sha1 = true := by
    have h := get_k 5 (by decide) true (by decide); rw [hbit_eval 5 (by decide)] at h; simpa using h
  have h_sha256 : c.sha256 = true := by
    have h := get_k 6 (by decide) true (by decide); rw [hbit_eval 6 (by decide)] at h; simpa using h
  have h_sha512 : c.sha512Enabled = true := by
    have h := get_k 21 (by decide) true (by decide); rw [hbit_eval 21 (by decide)] at h; simpa using h
  have h_sha3 : c.sha3 = true := by
    have h := get_k 17 (by decide) true (by decide); rw [hbit_eval 17 (by decide)] at h; simpa using h
  have h_sve : c.sve = false := by
    have h := get_k 22 (by decide) false (by decide); rw [hbit_eval 22 (by decide)] at h; simpa using h
  exact ⟨h_lse, h_crc32, h_rdm, h_aes, h_pmull, h_sha1, h_sha256, h_sha512, h_sha3, h_sve⟩

theorem cpuProfileOwn_cli_lse {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuLse :=
  cpuLse_of_profile hf.1

theorem cpuProfileOwn_cli_crc32 {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuCrc32 :=
  cpuCrc32_of_profile hf.2.1

theorem cpuProfileOwn_cli_rdm {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuRdm :=
  cpuRdm_of_profile hf.2.2.1

theorem cpuProfileOwn_cli_aes {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuAes :=
  cpuAes_of_profile hf.2.2.2.1

theorem cpuProfileOwn_cli_pmull {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuPmull :=
  cpuPmull_of_profile hf.2.2.2.2.1

theorem cpuProfileOwn_cli_sha1 {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuSha1 :=
  cpuSha1_of_profile hf.2.2.2.2.2.1

theorem cpuProfileOwn_cli_sha256 {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuSha256 :=
  cpuSha256_of_profile hf.2.2.2.2.2.2.1

theorem cpuProfileOwn_cli_sha2 {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuSha2 :=
  cpuSha2_of_profile hf.2.2.2.2.2.2.1

theorem cpuProfileOwn_cli_sha512 {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuSha512 :=
  cpuSha512_of_profile hf.2.2.2.2.2.2.2.1

theorem cpuProfileOwn_cli_sha3 {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ cpuSha3 :=
  cpuSha3_of_profile hf.2.2.2.2.2.2.2.2.1

theorem cpuProfileOwn_cli_lseFlagGuard {c : Arm64.CpuProfile} (hf : CliCpuFeatures c)
    (lseFlag : BitVec 8) :
    cpuProfileOwn c ⊢ lseFlagGuard lseFlag :=
  Entails.trans (cpuProfileOwn_cli_lse hf) (lseFlagGuard_of_cpuLse lseFlag)

/-- Persistent bundle of all `AtomSep` CPU feature tokens guaranteed by `CliCpuFeatures`. -/
@[expose] def CliCpuCryptoCtx : SepProp :=
  cpuLse ∗ cpuCrc32 ∗ cpuRdm ∗ cpuAes ∗ cpuPmull ∗ cpuSha1 ∗ cpuSha256 ∗ cpuSha512 ∗ cpuSha3

instance instSepPersistentCliCpuCryptoCtx : SepPersistent CliCpuCryptoCtx := by
  unfold CliCpuCryptoCtx; infer_instance

theorem cpuProfileOwn_to_cliCpuCryptoCtx {c : Arm64.CpuProfile} (hf : CliCpuFeatures c) :
    cpuProfileOwn c ⊢ CliCpuCryptoCtx := by
  unfold CliCpuCryptoCtx
  have hdup2 : ∀ (P : SepProp), cpuProfileOwn c ⊢ P →
      cpuProfileOwn c ⊢ cpuProfileOwn c ∗ P := fun P hP =>
    Entails.trans (Entails.of_eq (cpuProfileOwn_dup c)) (sepConj_mono (Entails.refl _) hP)
  have h1 := Entails.trans (hdup2 _ (cpuProfileOwn_cli_lse hf))
    (sepConj_mono_left _ (Entails.trans (hdup2 _ (cpuProfileOwn_cli_crc32 hf))
      (sepConj_mono_left _ (Entails.trans (hdup2 _ (cpuProfileOwn_cli_rdm hf))
        (sepConj_mono_left _ (Entails.trans (hdup2 _ (cpuProfileOwn_cli_aes hf))
          (sepConj_mono_left _ (Entails.trans (hdup2 _ (cpuProfileOwn_cli_pmull hf))
            (sepConj_mono_left _ (Entails.trans (hdup2 _ (cpuProfileOwn_cli_sha1 hf))
              (sepConj_mono_left _ (Entails.trans (hdup2 _ (cpuProfileOwn_cli_sha256 hf))
                (sepConj_mono_left _ (Entails.trans (hdup2 _ (cpuProfileOwn_cli_sha512 hf))
                  (sepConj_mono_left _ (cpuProfileOwn_cli_sha3 hf))))))))))))))))
  exact Entails.trans h1 (by sep_perm)

theorem cli_loadState_cpu_features {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 : State}
    (hvalid : cpu.Valid) (hauxv : cpu.AuxvConsistent (cliProcessInputs i).init.auxv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0) :
    s0.cpu = cpu ∧ CliCpuFeatures s0.cpu := by
  have hcpu : s0.cpu = cpu := loadState_cpu_eq hload
  exact ⟨hcpu, hcpu ▸ cliCpuFeatures_of_auxv hvalid hauxv⟩

theorem cli_loadState_cpuProfileOwn_ctx {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 : State}
    (hvalid : cpu.Valid) (hauxv : cpu.AuxvConsistent (cliProcessInputs i).init.auxv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0) :
    cpuProfileOwn s0.cpu ⊢ CliCpuCryptoCtx :=
  cpuProfileOwn_to_cliCpuCryptoCtx (cli_loadState_cpu_features hvalid hauxv hload).2

theorem cli_loadState_cpuProfileOwn_lseFlagGuard {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 : State}
    (hvalid : cpu.Valid) (hauxv : cpu.AuxvConsistent (cliProcessInputs i).init.auxv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0) (lseFlag : BitVec 8) :
    cpuProfileOwn s0.cpu ⊢ lseFlagGuard lseFlag :=
  cpuProfileOwn_cli_lseFlagGuard (cli_loadState_cpu_features hvalid hauxv hload).2 lseFlag

theorem outcomeMatchesProcess_inj {o o' : Outcome} {out : ProcessOutcome}
    (h1 : OutcomeMatchesProcess o out) (h2 : OutcomeMatchesProcess o' out) : o = o' := by
  cases o <;> cases o'
  · rcases h1 with ⟨_, hc1, hs1, _, hf1⟩; rcases h2 with ⟨_, hc2, hs2, _, hf2⟩
    rw [← hc1, ← hc2, ← hs1, ← hs2, ← hf1, ← hf2]
  · simp [OutcomeMatchesProcess] at h1 h2; rw [h1.1] at h2; cases h2.1
  · simp [OutcomeMatchesProcess] at h1 h2; rw [h2.1] at h1; cases h1.1
  · rfl

private theorem processTerminatedOutcome_inj {sf : MtState} {out1 out2 : ProcessOutcome}
    (h1 : ProcessTerminatedOutcome sf out1) (h2 : ProcessTerminatedOutcome sf out2) :
    out1 = out2 := by
  rcases h1 with ⟨c1, hs1, rfl⟩ | ⟨g1, hs1, rfl⟩ <;> rcases h2 with ⟨c2, hs2, rfl⟩ | ⟨g2, hs2, rfl⟩
  · rw [hs1] at hs2; injection hs2 with h; subst h; rfl
  · rw [hs1] at hs2; cases hs2
  · rw [hs1] at hs2; cases hs2
  · rw [hs1] at hs2; injection hs2 with h; subst h; rfl

private theorem mtStep_procStatus_running_local {prog : Program} {ms ms' : MtState} {tid : Tid}
    (h : MtStep prog ms tid ms') : ms.procStatus = .Running := by
  cases h <;> simp [MtState.procStatus, AsmCore.Process.SharedLinuxState.procStatus, *]

private theorem stepReachesTrace_exists_done {prog : Program}
    {done : MtState → List Effect → Prop} {s : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog done s tr) :
    ∃ sf tr', MtSteps prog s sf ∧ done sf tr' := by
  induction h with
  | here hd => exact ⟨_, _, .refl _, hd⟩
  | step _ hprog _ ih =>
    obtain ⟨tid, s', hstep⟩ := hprog
    obtain ⟨sf, tr', hsteps, hd⟩ := ih tid s' hstep
    exact ⟨sf, tr', .step ⟨tid, hstep⟩ hsteps, hd⟩

private theorem stepReachesTrace_steps_done {prog : Program}
    {done : MtState → List Effect → Prop} {s sf : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog done s tr) (hsteps : MtSteps prog s sf)
    (hnot : ∀ u tr', done u tr' → u.procStatus ≠ .Running) (hsf : sf.procStatus ≠ .Running) :
    ∃ tr', done sf tr' := by
  induction hsteps generalizing tr with
  | refl =>
    cases h with
    | here hd => exact ⟨_, hd⟩
    | step hrun _ _ => exact False.elim (hsf hrun)
  | step h1 _ ih =>
    obtain ⟨tid, hs1⟩ := h1
    cases h with
    | here hd => exact False.elim (hnot _ _ hd (mtStep_procStatus_running_local hs1))
    | step _ _ hnext => exact ih (hnext tid _ hs1) hsf

private theorem stepReachesTrace_mono_local {prog : Program}
    {done1 done2 : MtState → List Effect → Prop} {s : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog done1 s tr) (himp : ∀ u tr', done1 u tr' → done2 u tr') :
    MtStepReachesTrace prog done2 s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem not_running_of_terminated_local {sf : MtState} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.procStatus ≠ .Running := by
  rcases h with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;> (change sf.procStatus = _ at hs; rw [hs]; intro h'; nomatch h')

theorem cliRunsTo_unique {elf : ElfImage} {i : Inputs} {o o' : Outcome}
    (h1 : CliRunsTo elf i o) (h2 : CliRunsTo elf i o') : o' = o := by
  rcases h1 cliDefaultCpuProfile cliDefaultCpuProfile_valid (cliDefaultCpuProfile_auxvConsistent i)
    with ⟨s1, hl1, hpr1⟩
  rcases h2 cliDefaultCpuProfile cliDefaultCpuProfile_valid (cliDefaultCpuProfile_auxvConsistent i)
    with ⟨s2, hl2, hpr2⟩
  rw [hl1] at hl2; injection hl2 with hs_eq; subst hs_eq
  obtain ⟨sf, _, hsteps, hd1⟩ := stepReachesTrace_exists_done hpr1
  rcases hd1 with ⟨out1, htout1, hm1, _⟩ | ⟨_, hfalse⟩
  · obtain ⟨_, hd2⟩ := stepReachesTrace_steps_done hpr2 hsteps
      (fun _ _ hd => by
        rcases hd with ⟨_, ht, _, _⟩ | ⟨_, hf⟩
        · exact not_running_of_terminated_local ht
        · exact False.elim hf)
      (not_running_of_terminated_local htout1)
    rcases hd2 with ⟨out2, htout2, hm2, _⟩ | ⟨_, hfalse⟩
    · rw [← processTerminatedOutcome_inj htout1 htout2] at hm2
      exact outcomeMatchesProcess_inj hm2 hm1
    · exact False.elim hfalse
  · exact False.elim hfalse

theorem cliRun_eq_some_of_runsTo {elf : ElfImage} {i : Inputs} {o : Outcome}
    (h : CliRunsTo elf i o) : cliRun elf i = some o := by
  have hex : ∃ o', CliRunsTo elf i o' := ⟨o, h⟩
  simp only [cliRun, hex, ↓reduceDIte]
  exact congrArg some (cliRunsTo_unique h (Classical.choose_spec hex))

/-- Whole-process `CliRunsTo elf i o` discharge via `elf_loadState_adequacy_fsTree_at_cpu`. -/
theorem cliRunsTo_of_execAt_at (vg : VaGranularity) {elf : ElfImage} {i : Inputs} {o : Outcome}
    (hload_all : ∀ cpu : Arm64.CpuProfile, cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      ∃ s0, elf.loadState (cliProcessInputs i) cpu = .ok s0)
    (hexec : ∀ (cpu : Arm64.CpuProfile) (s0 : State),
      cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      elf.loadState (cliProcessInputs i) cpu = .ok s0 →
      (fullStateWorldTreeAt vg s0 ∗ cpuProfileOwn s0.cpu) ⊢
        ExecAt (OutcomeMatchesProcess o) elf.entry) :
    CliRunsTo elf i o := by
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤ USER_VA_LIMIT
    decide
  intro cpu hvalid hauxv
  obtain ⟨s0, hload⟩ := hload_all cpu hvalid hauxv
  exact ⟨s0, hload, elf_loadState_adequacy_fsTree_at_cpu vg htop rfl hload (hexec cpu s0 hvalid hauxv hload)⟩

/-- If execution on some valid auxv-consistent `cpu` terminates in `P`, and no `P`-outcome matches
any `Outcome`, then `cliRun elf i = none`. -/
theorem cliRun_eq_none_of_runsTo_unmatched_at_cpu {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 : State} {P : ProcessOutcome → Prop}
    (hvalid : cpu.Valid) (hauxv : cpu.AuxvConsistent (cliProcessInputs i).init.auxv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0)
    (hruns : ProcessRunsTo Program.pureMem (MtState.ofSingle s0) P (fun _ => False))
    (hunm : ∀ out, P out → ∀ o, ¬ OutcomeMatchesProcess o out) :
    cliRun elf i = none := by
  unfold cliRun
  split_ifs with hex
  · exfalso
    rcases hex with ⟨o, hruns_all⟩
    rcases hruns_all cpu hvalid hauxv with ⟨s0', hload', hpr⟩
    rw [hload] at hload'; injection hload' with hs_eq; subst hs_eq
    obtain ⟨sf, _, hsteps, hd1⟩ := stepReachesTrace_exists_done hruns
    rcases hd1 with ⟨out1, htout1, hP1, _⟩ | ⟨_, hf⟩
    · obtain ⟨_, hd2⟩ := stepReachesTrace_steps_done hpr hsteps
        (fun _ _ hd => by
          rcases hd with ⟨_, ht, _, _⟩ | ⟨_, hf⟩
          · exact not_running_of_terminated_local ht
          · exact False.elim hf)
        (not_running_of_terminated_local htout1)
      rcases hd2 with ⟨out2, htout2, hm2, _⟩ | ⟨_, hf⟩
      · rw [← processTerminatedOutcome_inj htout1 htout2] at hm2
        exact hunm out1 hP1 o hm2
      · exact False.elim hf
    · exact False.elim hf
  · rfl

theorem outcomeMatchesProcess_exited_of_u8 {code : Nat} {outBytes : List (BitVec 8)}
    {fs : FsState} (hcode : code < 256) :
    OutcomeMatchesProcess (.exited code outBytes (fsView fs))
      { exitCode := ((BitVec.ofNat 64 code).truncate 32).signExtend 64 &&& 255#64,
        signal := none, stdout := outBytes, stderr := [], fs := fs } := by
  have htr : ((BitVec.ofNat 64 code).truncate 32).toNat = code := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hmsb : ((BitVec.ofNat 64 code).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, htr]; omega
  have hse : (((BitVec.ofNat 64 code).truncate 32).signExtend 64).toNat = code := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb,
      BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), htr]
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  rw [BitVec.toNat_and, hse, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hcode, Nat.mod_eq_of_lt hcode]

theorem outcomeMatchesProcess_aborted {errBytes : List (BitVec 8)} {fs : FsState}
    (herr : errBytes ∈ cliAbortStderrBanners) :
    OutcomeMatchesProcess .aborted
      { exitCode := 134#64, signal := some 6, stdout := [], stderr := errBytes, fs := fs } :=
  ⟨rfl, rfl, rfl, herr⟩

/-! ## 2. Zero-`FsValid` `cliProcessInputs` Loader & Transparent World Unpacking -/

@[expose] def cliInputs0 (i : Inputs) : ProcessInputs :=
  { cliProcessInputs i with dirs := [], files := [] }

private theorem foldl_arg_len_eq_sum (argv : List String) :
    (argv.map bytesOfString).foldl (fun n s => n + (s.length + 1)) 14 + 8 * (argv.length + 1) =
    22 + (argv.map fun a => a.length + 1 + 8).sum := by
  have hgo : ∀ (xs : List String) (acc : Nat),
      (xs.map bytesOfString).foldl (fun n s => n + (s.length + 1)) acc =
        acc + (xs.map fun a => a.length + 1).sum := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      have hlen : (bytesOfString x).length = x.length := by simp [bytesOfString, String.length_toList]
      rw [hlen, ih]; omega
  have hsplit : ∀ (xs : List String),
      (xs.map fun a => a.length + 1).sum + 8 * xs.length = (xs.map fun a => a.length + 1 + 8).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  rw [hgo]; have h := hsplit argv; omega

private theorem cliProcessInit_valid :
    ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).Valid :=
  ⟨⟨by decide, rfl, ⟨rfl, rfl⟩, by decide, ⟨List.Pairwise.nil, (fun _ h => nomatch h)⟩,
      (fun _ h => nomatch h), by decide, (fun _ h => nomatch h), by decide⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide⟩,
    ⟨rfl, rfl, rfl⟩, rfl⟩

theorem cliInputs0_valid {i : Inputs}
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack i.argv) : (cliInputs0 i).Valid := by
  obtain ⟨_, harg_len⟩ := argvFitsInitialStack_count_and_len hfit
  have hprog_nn : (0#8 : BitVec 8) ∉ bytesOfString "libsignal-cli" := by decide
  have hprog_len : (bytesOfString "libsignal-cli").length = 13 := by decide
  have hexec_nn : (0#8 : BitVec 8) ∉ ([] : List (BitVec 8)) := by decide
  have hexec_len : ([] : List (BitVec 8)).length < PATH_MAX := by decide
  have hargs : ArgsValid (cliInputs0 i) := by
    refine ⟨by simp [cliInputs0, cliProcessInputs, processInputs],
      ⟨?_, by simp [cliInputs0, cliProcessInputs, processInputs], hexec_nn⟩, ?_, hexec_len, ?_⟩
    · intro s hs
      simp only [cliInputs0, cliProcessInputs, processInputs, List.map_cons, List.mem_cons] at hs
      rcases hs with rfl | hmem
      · exact hprog_nn
      · rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
        exact (printableAsciiArg_bytesOfString (hascii a ha)).2.2.1
    · intro s hs
      simp only [cliInputs0, cliProcessInputs, processInputs, List.append_nil, List.map_cons, List.mem_cons] at hs
      have hmax : MAX_ARG_STRLEN = 131072 := rfl
      rcases hs with rfl | hmem
      · rw [hprog_len, hmax]; omega
      · rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩; have hl := harg_len a ha; omega
    · unfold argBytes; dsimp only [cliInputs0, cliProcessInputs, processInputs]
      simp only [List.length_nil, List.map_cons, List.foldl_cons, List.foldl_nil, List.length_cons,
        List.length_map, Nat.zero_add, Nat.add_zero, hprog_len]
      have hsum := foldl_arg_len_eq_sum i.argv; unfold ArgvFitsInitialStack at hfit
      have hlim : argLimit 8388608 = 2097152 := by decide
      rw [show 13 + 1 = 14 from rfl, hlim]; omega
  have hfs : FsValid (cliInputs0 i) :=
    ⟨⟨by simp [cliInputs0], by simp [cliInputs0]⟩,
      by simp [cliInputs0], by simp [cliInputs0], by simp [cliInputs0], by simp [cliInputs0]⟩
  exact ⟨hargs, cliProcessInit_valid, hfs⟩

private theorem dirs_any_bad_false {dirs : List String} (hd : ∀ d ∈ dirs, LoadablePath d) :
    (dirs.any fun d => hasLeadingSlash d || hasDotDot d) = false := by
  rw [List.any_eq_false]; intro d hmem; obtain ⟨h1, h2⟩ := hd d hmem; simp [h1, h2]

private theorem files_any_bad_false {files : List (String × List (BitVec 8))}
    (hf : ∀ f ∈ files, LoadableFile f) :
    (files.any fun (p, bs) => hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
  rw [List.any_eq_false]; rintro ⟨p, bs⟩ hmem
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf (p, bs) hmem; simp [h1, h2, h3]

private theorem except_ite_err_ok {ε α : Type} {P : Prop} [Decidable P]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if P then Except.error msg else k) = Except.ok v) : ¬ P ∧ k = Except.ok v := by
  split at h
  · cases h
  · rename_i hnp; exact ⟨hnp, h⟩

/-- `ElfImage.loadState` builds the exact same memory, registers, stack, and OS state across all
CPU profiles, differing only in `.cpu` and `.sve`. -/
theorem loadState_cpu_transfer {img : ElfImage} {inputs : ProcessInputs}
    {cpu1 cpu2 : Arm64.CpuProfile} {s1 : State}
    (hload : img.loadState inputs cpu1 = .ok s1) :
    ∃ s2, img.loadState inputs cpu2 = .ok s2 ∧
      s2 = { s1 with cpu := cpu2, sve := SveState.ofVlLen cpu2.sveVl.toVlLen } ∧
      s2.mem = s1.mem ∧ s2.sp = s1.sp ∧ s2.pc = s1.pc ∧ s2.os = s1.os ∧ s2.cpu = cpu2 := by
  unfold ElfImage.loadState at hload ⊢
  dsimp only at hload ⊢
  obtain ⟨hn1, hload⟩ := except_ite_err_ok hload
  obtain ⟨hn2, hload⟩ := except_ite_err_ok hload
  obtain ⟨hn3, hload⟩ := except_ite_err_ok hload
  simp only [hn1, hn2, hn3]
  cases hb : buildInitialStack img inputs with
  | error _ => rw [hb] at hload; cases hload
  | ok pair =>
    rcases pair with ⟨sp, reg⟩
    rw [hb] at hload
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hload ⊢
    obtain ⟨hn4, hload⟩ := except_ite_err_ok hload
    obtain ⟨hn5, hload⟩ := except_ite_err_ok hload
    simp only [hn4, hn5]
    injection hload with hs1; subst hs1
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem loadState_eq_with_cpu {img : ElfImage} {inputs : ProcessInputs}
    {cpu1 cpu2 : Arm64.CpuProfile} {s1 s2 : State}
    (h1 : img.loadState inputs cpu1 = .ok s1) (h2 : img.loadState inputs cpu2 = .ok s2) :
    s2 = { s1 with cpu := cpu2, sve := SveState.ofVlLen cpu2.sveVl.toVlLen } := by
  obtain ⟨s2', h2', heq, _⟩ := loadState_cpu_transfer (cpu2 := cpu2) h1
  rw [h2] at h2'; injection h2' with hs; subst hs; exact heq

theorem loadState_mem_eq_of_cpu {img : ElfImage} {inputs : ProcessInputs}
    {cpu1 cpu2 : Arm64.CpuProfile} {s1 s2 : State}
    (h1 : img.loadState inputs cpu1 = .ok s1) (h2 : img.loadState inputs cpu2 = .ok s2) :
    s2.mem = s1.mem := by
  rw [loadState_eq_with_cpu h1 h2]

theorem loadState_sp_eq_of_cpu {img : ElfImage} {inputs : ProcessInputs}
    {cpu1 cpu2 : Arm64.CpuProfile} {s1 s2 : State}
    (h1 : img.loadState inputs cpu1 = .ok s1) (h2 : img.loadState inputs cpu2 = .ok s2) :
    s2.sp = s1.sp := by
  rw [loadState_eq_with_cpu h1 h2]

theorem loadState_ok_iff_baseline {img : ElfImage} {inputs : ProcessInputs}
    {cpu : Arm64.CpuProfile} {s0 : State} :
    img.loadState inputs cpu = .ok s0 ↔
      ∃ sBase, img.loadState inputs .baseline = .ok sBase ∧
        s0 = { sBase with cpu := cpu, sve := SveState.ofVlLen cpu.sveVl.toVlLen } := by
  constructor
  · intro hload
    obtain ⟨sBase, hbase, _, _⟩ := loadState_cpu_transfer (cpu2 := .baseline) hload
    exact ⟨sBase, hbase, loadState_eq_with_cpu hbase hload⟩
  · rintro ⟨sBase, hbase, rfl⟩
    obtain ⟨s2, hload2, heq, _⟩ := loadState_cpu_transfer (cpu2 := cpu) hbase
    rwa [← heq]

theorem loadState_ok_of_baseline {img : ElfImage} {inputs : ProcessInputs} {sBase : State}
    (hload : img.loadState inputs .baseline = .ok sBase) (cpu : Arm64.CpuProfile) :
    ∃ s0, img.loadState inputs cpu = .ok s0 := by
  obtain ⟨s0, hload0, _⟩ := loadState_cpu_transfer (cpu2 := cpu) hload
  exact ⟨s0, hload0⟩

/-- Transfers a `.baseline`-stated initial-memory carving hypothesis `hcarve` to any `cpu : CpuProfile`. -/
theorem loadState_carve_of_baseline {img : ElfImage} {inputs : ProcessInputs}
    {cpu : Arm64.CpuProfile} {s0 : State} {P : SepProp}
    (hcarve : ∀ sBase : State, img.loadState inputs .baseline = .ok sBase →
      memPool sBase.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ P)
    (hload : img.loadState inputs cpu = .ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ P := by
  obtain ⟨sBase, hbase, hs0⟩ := loadState_ok_iff_baseline.mp hload
  rw [hs0]; exact hcarve sBase hbase

private theorem loadState_cli_relate {elf : ElfImage} {i : Inputs} {cpu : Arm64.CpuProfile}
    {s0 s0_0 : State}
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0)
    (hload0 : elf.loadState (cliInputs0 i) cpu = .ok s0_0) :
    s0 = { s0_0 with os := { s0_0.os with fs := initFsState (cliProcessInputs i) } } ∧
    s0_0.fs = initFsState (cliInputs0 i) := by
  have hbld_eq : buildInitialStack elf (cliProcessInputs i) = buildInitialStack elf (cliInputs0 i) := rfl
  unfold ElfImage.loadState at hload hload0; dsimp only at hload hload0
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload0⟩ := except_ite_err_ok hload0
  obtain ⟨_, hload0⟩ := except_ite_err_ok hload0
  obtain ⟨_, hload0⟩ := except_ite_err_ok hload0
  rw [hbld_eq] at hload
  cases hb : buildInitialStack elf (cliInputs0 i) with
  | error _ => rw [hb] at hload; cases hload
  | ok pair =>
    rcases pair with ⟨sp, reg⟩; rw [hb] at hload hload0
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hload hload0
    simp only [show (cliProcessInputs i).init.rlimits = {} from rfl,
      show (cliInputs0 i).init.rlimits = {} from rfl,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hload hload0
    injection hload with hs; injection hload0 with hs0; subst hs hs0
    exact ⟨rfl, rfl⟩

theorem cli_loadState_ok {elf : ElfImage} {i : Inputs}
    (hwf : elf.WellFormed = true) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (cpu : Arm64.CpuProfile := .baseline) :
    ∃ s0, elf.loadState (cliProcessInputs i) cpu = .ok s0 := by
  obtain ⟨s0_0, hload0⟩ := loadState_ok_of_valid hwf hbrk (cliInputs0_valid hascii hfit) cpu
  have hd_false : ((cliProcessInputs i).dirs.any fun d => hasLeadingSlash d || hasDotDot d) = false :=
    dirs_any_bad_false hdirs
  have hf_false : ((cliProcessInputs i).files.any fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false :=
    files_any_bad_false hfiles
  have hbld_eq : buildInitialStack elf (cliProcessInputs i) = buildInitialStack elf (cliInputs0 i) := rfl
  unfold ElfImage.loadState at hload0 ⊢
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd_false, hf_false, hbld_eq] at hload0 ⊢
  cases hb : buildInitialStack elf (cliInputs0 i) with
  | error _ => rw [hb] at hload0; cases hload0
  | ok pair =>
    rcases pair with ⟨sp, reg⟩
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
      show (cliProcessInputs i).init.rlimits = {} from rfl,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩

private theorem cliInputs0_stack_cap_ge_6287360 {i : Inputs} (hv0 : (cliInputs0 i).Valid) :
    6287360 ≤ (transparentInitialSp (cliInputs0 i)).toNat - execveStackBaseNat (cliInputs0 i) := by
  have hb := AtomSep.Process.execve_nat_bounds hv0
  have htot : argBytes (cliInputs0 i) ≤ argLimit 8388608 := hv0.1.total
  have hlim : argLimit 8388608 = 2097152 := by decide
  have htab_pad : AtomSep.Process.execveTablePadLen (cliInputs0 i) < 16 :=
    ElfInitCore.execveTablePadLenFor_lt16 Arm64.Process.arm64ElfCfg (cliInputs0 i)
  have hpad_b : ElfInitCore.execveInfoPadBelowFor Arm64.Process.arm64ElfCfg (cliInputs0 i) = 0 := rfl
  have hpad_a : ElfInitCore.execveInfoPadAboveFor Arm64.Process.arm64ElfCfg (cliInputs0 i) < 16 := by
    change ((cliInputs0 i).init.stackTop.toNat - AtomSep.Process.execveStrBlockLen (cliInputs0 i)) -
      (((cliInputs0 i).init.stackTop.toNat - AtomSep.Process.execveStrBlockLen (cliInputs0 i) - 0) / 16) * 16 < 16
    omega
  have hfold_eq : ∀ (xs : List (List (BitVec 8))) (acc : Nat),
      xs.foldl (fun n s => n + s.length + 1) acc = xs.foldl (fun n s => n + (s.length + 1)) acc := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro acc; simp only [List.foldl_cons, Nat.add_assoc]
  have hinfo_le : AtomSep.Process.execveInfoLen (cliInputs0 i) ≤
      48 + (cliInputs0 i).argv.foldl (fun n s => n + (s.length + 1)) 0 := by
    have hdef : AtomSep.Process.execveInfoLen (cliInputs0 i) =
        16 + ElfInitCore.execveInfoPadBelowFor Arm64.Process.arm64ElfCfg (cliInputs0 i) +
        Arm64.Process.arm64ElfCfg.platformBytes.length +
        ElfInitCore.execveInfoPadAboveFor Arm64.Process.arm64ElfCfg (cliInputs0 i) +
        AtomSep.Process.execveStrBlockLen (cliInputs0 i) := rfl
    have hstr : AtomSep.Process.execveStrBlockLen (cliInputs0 i) =
        (cliInputs0 i).argv.foldl (fun n s => n + (s.length + 1)) 0 + 9 := by
      dsimp only [AtomSep.Process.execveStrBlockLen, ElfInitCore.execveStrBlockLen,
        cliInputs0, cliProcessInputs, processInputs]
      rw [hfold_eq]; simp
    have hplat : Arm64.Process.arm64ElfCfg.platformBytes.length = 8 := rfl
    omega
  have htab_le : AtomSep.Process.execveTableBytesLen (cliInputs0 i) ≤
      343 + 8 * (cliInputs0 i).argv.length := by
    have hdef : AtomSep.Process.execveTableBytesLen (cliInputs0 i) =
        8 * AtomSep.Process.execveTableWordCount (cliInputs0 i) +
        AtomSep.Process.execveTablePadLen (cliInputs0 i) := rfl
    have hwc : AtomSep.Process.execveTableWordCount (cliInputs0 i) =
        41 + (cliInputs0 i).argv.length := by
      dsimp only [AtomSep.Process.execveTableWordCount, cliInputs0, cliProcessInputs, processInputs]
      simp; omega
    omega
  have harg_eq : argBytes (cliInputs0 i) =
      1 + (cliInputs0 i).argv.foldl (fun n s => n + (s.length + 1)) 0 + 8 * (cliInputs0 i).argv.length := by
    dsimp only [argBytes, cliInputs0, cliProcessInputs, processInputs]; simp
  have hsz : (cliInputs0 i).init.stackSize = 8388608 := rfl
  have hsp_nat : (transparentInitialSp (cliInputs0 i)).toNat =
      AtomSep.Process.execveInitialSpNat (cliInputs0 i) := hb.2.2.2.2.2.2.1
  omega

theorem cli_loadState_sp_and_cap {elf : ElfImage} {i : Inputs} {cpu : Arm64.CpuProfile} {s0 : State}
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0) :
    elf.WellFormed = true ∧ s0.sp = transparentInitialSp (cliInputs0 i) ∧
    s0.sp.toNat % 16 = 0 ∧ 6287360 ≤ s0.sp.toNat - execveStackBaseNat (cliInputs0 i) := by
  have hwf : elf.WellFormed = true := by
    unfold ElfImage.loadState at hload; dsimp only at hload
    obtain ⟨hnwf, _⟩ := except_ite_err_ok hload
    simpa using hnwf
  have hv0 := cliInputs0_valid hascii hfit
  obtain ⟨s0_0, hload0⟩ := loadState_ok_of_valid hwf hbrk hv0 cpu
  obtain ⟨hs0_eq, _⟩ := loadState_cli_relate hload hload0
  have hsp0 := loadState_transparent_sp hv0 hbrk hload0
  dsimp only at hsp0
  have hp0 := loadState_state_props hv0 hbrk hload0
  have hcap := cliInputs0_stack_cap_ge_6287360 hv0
  rw [hs0_eq]; exact ⟨hwf, hsp0.2.1, hp0.2.2.2.2.1, by rw [hsp0.2.1]; exact hcap⟩

theorem cli_world_init_at (vg : VaGranularity) {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 : State}
    {LoadedCtx WritableInit : SepProp} {entry phdrVaddr : BitVec 64} {phnum : Nat}
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit))
    (hentry : elf.entry = entry) (hphdr : elf.phdrVaddr = phdrVaddr)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0) :
    fullStateWorldTreeAt vg s0 ⊢
      |==> (LoadedCtx ∗ WritableInit ∗ regsOwn (initMachineRegs s0.sp) ∗
            TransparentExecveStackLayout s0.sp (cliInputs0 i) phdrVaddr 56 phnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat (cliInputs0 i)) ∗
            tpidrOwn .full 0#64 ∗ brkOwn elf.brkStart elf.brkStart ∗
            physMem (2 ^ 30) ∗ fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt vg vg.initSupply ∗ sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
            stdinStream i.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗ stdoutStream [] ∗ stderrStream [] ∗
            fsTreeOwn .full (initFsState (cliProcessInputs i)).tree) := by
  have hwf := (cli_loadState_sp_and_cap hbrk hascii hfit hload).1
  have hv0 := cliInputs0_valid hascii hfit
  obtain ⟨s0_0, hload0⟩ := loadState_ok_of_valid hwf hbrk hv0 cpu
  obtain ⟨hs0_eq, _⟩ := loadState_cli_relate hload hload0
  rcases loadState_state_props hv0 hbrk hload0 with
    ⟨_, _, _, _, _, _, _, hmregs0, _, htp0, hbrks0, hbrke0, hpm0, _, htr0⟩
  obtain ⟨hvas0, hsas0⟩ := loadState_vaSlots_and_sigAltStack_at vg hv0 hbrk hload0
  have hsa0 := loadState_sigActions hload0
  obtain ⟨hsm0, hspnd0⟩ := loadState_sigMask_and_sigPending hload0
  have hstk0 := loadState_transparent_stack_extract hv0 hbrk hload0
  have hmem_eq : s0.mem = s0_0.mem := by rw [hs0_eq]
  have hsp_eq : s0.sp = s0_0.sp := by rw [hs0_eq]
  rw [← hmem_eq, ← hsp_eq, hphdr, hphent, hphnum, hentry] at hstk0
  rw [← hmem_eq] at hvas0
  have hmregs : MachineRegs.ofState s0 = initMachineRegs s0.sp := by
    rw [hs0_eq]; exact hmregs0
  have hfdc : countFreeDynamicFds s0.fs = FsState.maxOpenFds - 3 := by
    rw [hs0_eq]; exact countFreeDynamicFds_initFsState (cliProcessInputs i)
  have hva_split : vaSlotsAt vg (countFreeVaSlotsAt vg s0.mem) =
      (vaSlotsAt vg vg.initSupply ∗ vaSlotsAt vg (countFreeVaSlotsAt vg s0.mem - vg.initSupply)) := by
    conv => lhs; rw [show countFreeVaSlotsAt vg s0.mem =
      vg.initSupply + (countFreeVaSlotsAt vg s0.mem - vg.initSupply) by omega]
    exact vaSlotsAt_add vg vg.initSupply (countFreeVaSlotsAt vg s0.mem - vg.initSupply)
  have hstdin : s0.fs.stdin = i.stdin := by rw [hs0_eq]; rfl
  have htp : s0.tpidrEl0 = 0#64 := by rw [hs0_eq]; exact htp0
  have hbrks : s0.brkStart = elf.brkStart := by rw [hs0_eq]; exact hbrks0
  have hbrke : s0.brk = elf.brkStart := by rw [hs0_eq]; exact hbrke0
  have hpm : s0.physMemAvail = 2 ^ 30 := by rw [hs0_eq]; exact hpm0
  have hsa : s0.sigActions = (fun _ => {}) := by rw [hs0_eq]; exact hsa0
  have hsas : s0.sigAltStack = {} := by rw [hs0_eq]; exact hsas0
  have hsm : s0.sigMask = 0#64 := by rw [hs0_eq]; exact hsm0
  have hspnd : s0.sigPending = 0#64 := by rw [hs0_eq]; exact hspnd0
  have htr : s0.trace = [] := by rw [hs0_eq]; exact htr0
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.trace = [] := by rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.trace = [] := by rw [htr]; rfl
  have htree : s0.fs.tree = (initFsState (cliProcessInputs i)).tree := by rw [hs0_eq]; rfl
  rw [fullStateWorldTreeAt_eq, stateBaseWorldTreeAt_eq, hstdin, hmregs, htp, hbrks, hbrke, hpm, hfdc,
      hva_split, hsa, hsas, hsm, hspnd, hout, herr, htree, memPool_split_at_bound s0.mem STACK_BASE_MIN]
  let Wkeep : SepProp :=
    regsOwn (initMachineRegs s0.sp) ∗ tpidrOwn .full 0#64 ∗ brkOwn elf.brkStart elf.brkStart ∗
    physMem (2 ^ 30) ∗ fdCredit (FsState.maxOpenFds - 3) ∗ vaSlotsAt vg vg.initSupply ∗
    sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
    stdinStream i.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
    stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full (initFsState (cliProcessInputs i)).tree
  have hdrop :
      (stdinStream i.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
        regsOwn (initMachineRegs s0.sp) ∗ tpidrOwn .full 0#64 ∗ brkOwn elf.brkStart elf.brkStart ∗
        physMem (2 ^ 30) ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        (vaSlotsAt vg vg.initSupply ∗ vaSlotsAt vg (countFreeVaSlotsAt vg s0.mem - vg.initSupply)) ∗
        sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
        stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full (initFsState (cliProcessInputs i)).tree ∗
        (memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
          memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) ⊢
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
        memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ∗ Wkeep := by
    dsimp only [Wkeep]; sep_cancel
  refine Entails.trans hdrop (Entails.trans (sepConj_mono hcarve (sepConj_mono_left Wkeep hstk0)) ?_)
  refine Entails.trans (bupd_frame_r _ _) (bupd_bind ?_)
  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_r _ Wkeep)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  dsimp only [Wkeep]; sep_perm

/-! ## 3. Transparent `argv` & `CliArgvCstrsOwn` Extraction (`0` `ExecveInfoUnfold`) -/

theorem brk_bounds_of_wellFormed {elf : ElfImage} {entryAddr : BitVec 64}
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hmin : MMAP_MIN_ADDR ≤ entryAddr.toNat) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN) :
    MMAP_MIN_ADDR ≤ elf.brkStart.toNat ∧ elf.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT := by
  unfold ElfImage.WellFormed ElfImage.WellFormedFor AsmCore.Process.entryInExecRegionFor at hwf
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨r, hr_mem, hr_props⟩⟩⟩, _⟩, hall⟩
  have hr_brk := hall r hr_mem; rw [hentry] at hr_props
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hva : USER_VA_LIMIT = 2 ^ 48 := rfl
  exact ⟨by omega, by omega⟩

theorem transparentArgvPairs_cliInputs0_length (i : Inputs) :
    (transparentArgvPairs (cliInputs0 i)).length = i.argv.length := by
  rw [transparent_argvPairs_length]
  simp [cliInputs0, cliProcessInputs, processInputs]

theorem transparentArgvPairs_cliInputs0_snd (i : Inputs) (k : Nat)
    (hk : k < (transparentArgvPairs (cliInputs0 i)).length) :
    (transparentArgvPairs (cliInputs0 i))[k].2 =
      bytesOfString (i.argv[k]'((transparentArgvPairs_cliInputs0_length i) ▸ hk)) := by
  have hk_i : k < i.argv.length := (transparentArgvPairs_cliInputs0_length i) ▸ hk
  have h1 : 1 + k < ((transparentArgvAddrs (cliInputs0 i)).zip (cliInputs0 i).argv).length := by
    simp [cliInputs0, cliProcessInputs, processInputs]; omega
  have hd : (transparentArgvPairs (cliInputs0 i))[k] =
      ((transparentArgvAddrs (cliInputs0 i)).zip (cliInputs0 i).argv)[1 + k]'h1 := by
    unfold transparentArgvPairs; exact List.getElem_drop
  rw [hd, List.getElem_zip]
  simp [Nat.add_comm 1 k, cliInputs0, cliProcessInputs, processInputs]

theorem argvCstrsOwn_eq_cliArgvCstrsOwn (argvPtr : BitVec 64) :
    ∀ (pairs : List (BitVec 64 × List (BitVec 8))),
      ArgvCstrsOwn argvPtr pairs = CliArgvCstrsOwn argvPtr pairs
  | [] => rfl
  | (_, _) :: rest => by
    unfold ArgvCstrsOwn CliArgvCstrsOwn
    rw [argvCstrsOwn_eq_cliArgvCstrsOwn (argvPtr + 8#64) rest]

theorem transparent_cliArgvCstrsOwn {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    TransparentExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ⊢
      CliArgvCstrsOwn (execveArgvPtr sp + 8#64) (transparentArgvPairs inputs) := by
  rw [← argvCstrsOwn_eq_cliArgvCstrsOwn]
  exact transparent_argvCstrsOwn hv

/-! ## 4. `mkMallocngIfaceGib2_hasBlockVaLimit`, `CliStartupPlacement`, & `.init_array` Projection -/

theorem mkMallocngIfaceGib2_hasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) :
    HasBlockVaLimit (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ) := by
  intro ptr req physAvail slotsAvail hptr_nz
  change (MallocngBlock γ ptr req ∗ MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail) ⊢
    ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝
  unfold MallocngBlock MallocngHeapPAt
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun allocId => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun info => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun st => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun physExtra => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun slotsExtra => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun retiredIds => ?_
  have hpure_pull :
      ((⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          info.ptr = ptr ∧ info.reqSize = req⌝ ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)) ∗
      (⌜VerifiedLibraries.Mallocng.Pure.MallocngStateInv st ∧
          4096 * st.metaAreas.length +
            (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
            physAvail + physExtra ≤ VerifiedLibraries.Mallocng.maxHeapPhysInit .gib2 ∧
          Gib2IfacePred st physAvail physExtra slotsAvail slotsExtra⌝ ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList (groupSepAt .gib2) st.groups ∗ physMem (physAvail + physExtra) ∗
        vaSlotsAt .gib2 (slotsAvail + slotsExtra))) ⊢
      (⌜ptr.toNat + req ≤ 2 ^ 64 ∧ info.ptr = ptr ∧ info.reqSize = req ∧
          VerifiedLibraries.Mallocng.Pure.MallocngStateInv st⌝ ∗
        (ghostNatMapAuth γ st.allocTable ∗
          ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info))) := by
    sep_cancel
    exact ⟨‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.1, ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.1,
      ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.2, ‹VerifiedLibraries.Mallocng.Pure.MallocngStateInv st ∧ _›.1⟩
  refine Entails.trans hpure_pull (pure_sepConj_elim_left ?_)
  rintro ⟨hptr_64, hinfo_ptr, hinfo_req, hinv⟩
  refine Entails.trans ghostNatMap_lookup
    (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun htbl => ?_))
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero (fun h => hptr_nz (BitVec.eq_of_toNat_eq h))
  have hreq_lt : info.reqSize < 2 ^ 64 := by rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ :=
    VerifiedLibraries.Mallocng.Pure.lookupUserAlloc hinv hreq_lt htbl
  rw [hinfo_req] at hsl_raw; rw [hinfo_ptr] at hptr_raw
  have hsf := VerifiedLibraries.Mallocng.Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl_raw
  have hidx_le_last : idx + 1 ≤ (st.groups[gPos]'hgPos).lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * (st.groups[gPos]'hgPos).stride ≤
      ((st.groups[gPos]'hgPos).lastIdx + 1) * (st.groups[gPos]'hgPos).stride :=
    Nat.mul_le_mul_right (st.groups[gPos]'hgPos).stride hidx_le_last
  have hmul_split : (idx + 1) * (st.groups[gPos]'hgPos).stride =
      idx * (st.groups[gPos]'hgPos).stride + (st.groups[gPos]'hgPos).stride :=
    Nat.succ_mul idx (st.groups[gPos]'hgPos).stride
  have hfit := hsf.fit_stride; have hva_end := hsf.va_end_le
  have hpure_va : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hslot_nat : ((st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
      (st.groups[gPos]'hgPos).groupAddr.toNat + (16 + idx * (st.groups[gPos]'hgPos).stride + 16 * off) := by
    unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact pure_intro (by rw [hptr_raw, hslot_nat]; omega)

@[expose] def cliMuslAllocDepsGib2 (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : CliAllPlacement pl) (he : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id) :
    MuslAllocVmaDepsIfaceAt .gib2 onExit pl :=
  let d := muslAllocVmaDepsIfaceAt .gib2 onExit pl he hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.hrm.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno
  let w {entry : BitVec 64} {spec : AtomSep.AbiSpec} (h : AtomSep.AbiCallOk onExit entry d.Ctx spec) :
      AtomSep.AbiCallOk onExit entry (MuslAllocDepsCtx pl ∗ CliCpuCryptoCtx) spec :=
    AtomSep.AbiCallOk.mono_ctx
      (Entails.trans (AtomSep.sepConj_elim_left _ _)
        (Entails.of_eq (muslAllocVmaDepsIfaceAt_ctx .gib2 onExit pl).symm)) h
  { Ctx := MuslAllocDepsCtx pl ∗ CliCpuCryptoCtx
    isPers := by unfold MuslAllocDepsCtx; infer_instance
    errno_location_ok := fun tp => w (d.errno_location_ok tp)
    lock_ok := fun dq => w (d.lock_ok dq)
    unlock_ok := fun dq => w (d.unlock_ok dq)
    memcpy_uninit_ok := fun dq src => w (d.memcpy_uninit_ok dq src)
    memcpy_ok := fun dq dst src => w (d.memcpy_ok dq dst src)
    mmap_anon_rw_ok := w d.mmap_anon_rw_ok
    mmap_anon_rw_zero_ok := w d.mmap_anon_rw_zero_ok
    mmap_anon_protNone_ok := w d.mmap_anon_protNone_ok
    mmap_anon_protNone_flex_ok := fun h ex => w (d.mmap_anon_protNone_flex_ok h ex)
    mmap_fixed_protNone_ok := fun P ref => w (d.mmap_fixed_protNone_ok P ref)
    mprotect_uninit_to_protNone_ok := fun dq => w (d.mprotect_uninit_to_protNone_ok dq)
    mprotect_protNone_to_uninit_ok := fun dq => w (d.mprotect_protNone_to_uninit_ok dq)
    munmap_ok := fun P ref => w (d.munmap_ok P ref)
    mremap_maymove_ok := fun bs => w (d.mremap_maymove_ok bs)
    mmap_anon_rw_vma_ok := w d.mmap_anon_rw_vma_ok
    mmap_anon_rw_zero_vma_ok := w d.mmap_anon_rw_zero_vma_ok
    munmap_vma_ok := fun P ref => w (d.munmap_vma_ok P ref)
    mremap_maymove_vma_ok := fun bs => w (d.mremap_maymove_vma_ok bs)
    mmap_anon_rw_zero_vma_large_ok := fun k => w (d.mmap_anon_rw_zero_vma_large_ok k)
    munmap_vma_exact_ok := fun P ref => w (d.munmap_vma_exact_ok P ref)
    mremap_maymove_vma_large_ok := fun bs k => w (d.mremap_maymove_vma_large_ok bs k) }

@[simp] theorem cliMuslAllocDepsGib2_ctx (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : CliAllPlacement pl) (he : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id) :
    (cliMuslAllocDepsGib2 onExit hpl he).Ctx = (MuslAllocDepsCtx pl ∗ CliCpuCryptoCtx) :=
  rfl

@[expose] def cliMainSym : String := "main"

@[expose] def SampleNttStuckAdequacyAt (vg : VaGranularity)
    (elf : ElfImage) (pl : LinkPlacement) : Prop :=
  ∀ (i : Inputs) (s0 : State) (P : Outcome → Prop),
    elf.loadState (cliProcessInputs i) = .ok s0 →
    CryptoSampleNttSymtab elf pl →
    ((fullStateWorldAt vg s0 ∗
      SampleNttExcuseCtx (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl) ⊢
      ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry) →
    OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P

@[simp] theorem sampleNttStuckAdequacyAt_gib2 (elf : ElfImage) (pl : LinkPlacement) :
    SampleNttStuckAdequacyAt .gib2 elf pl = SampleNttStuckAdequacy elf pl := rfl

/-- Deterministic-predicate variant of `SampleNttStuckAdequacyAt` sound under relational syscalls
and universal `CpuProfile` quantification (`D1.A`): when `P` identifies at most one `Outcome`,
demonic `ProcessRunsTo` for `∃ o, P o ∧ OutcomeMatchesProcess o` across every valid auxv-consistent
CPU profile lifts to `CliRunsTo elf i o₀` for the unique `o₀` satisfying `P`, or otherwise reaches
a diverging `SampleNTT` entry point under some valid auxv-consistent CPU profile. -/
@[expose] def SampleNttStuckAdequacyDetAt (vg : VaGranularity)
    (elf : ElfImage) (pl : LinkPlacement) : Prop :=
  ∀ (i : Inputs) (P : Outcome → Prop),
    (∀ o1 o2, P o1 → P o2 → o1 = o2) →
    (∀ cpu : Arm64.CpuProfile, cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      ∃ s0, elf.loadState (cliProcessInputs i) cpu = .ok s0) →
    CryptoSampleNttSymtab elf pl →
    (∀ (cpu : Arm64.CpuProfile) (s0 : State),
      cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      elf.loadState (cliProcessInputs i) cpu = .ok s0 →
      (fullStateWorldTreeAt vg s0 ∗ cpuProfileOwn s0.cpu ∗
        SampleNttExcuseCtx (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl) ⊢
        ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry) →
    OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P

abbrev SampleNttStuckAdequacyDet (elf : ElfImage) (pl : LinkPlacement) : Prop :=
  SampleNttStuckAdequacyDetAt .gib2 elf pl

/-- Whole-process `SampleNttStuckAdequacyDetAt vg` discharge via
`elf_loadState_adequacy_or_stop_fsTree_at_cpu` and `elf_loadState_adequacy_or_stop_mt_fsTree_at_cpu`. -/
theorem sampleNttStuckAdequacyDetAt_holds (vg : VaGranularity)
    (elf : ElfImage) (pl : LinkPlacement) : SampleNttStuckAdequacyDetAt vg elf pl := by
  intro i P hdet hload_all hsym hexec
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤ USER_VA_LIMIT
    decide
  let onExit : ProcessOutcome → Prop := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
  have hexec_stop : ∀ {cpu : Arm64.CpuProfile} {s0 : State},
      cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      elf.loadState (cliProcessInputs i) cpu = .ok s0 →
      (fullStateWorldTreeAt vg s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowed (LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase.SampleNttDivergesAtPl pl)) ⊢
        ExecAt onExit elf.entry := fun {cpu s0} hvalid hauxv hload =>
    Entails.trans
      (sepConj_mono_right (fullStateWorldTreeAt vg s0)
        (sepConj_mono_right (cpuProfileOwn s0.cpu)
          (stopAllowed_entails_sampleNttExcuseCtx onExit pl)))
      (hexec cpu s0 hvalid hauxv hload)
  by_cases hnot :
      ∃ cpu : Arm64.CpuProfile, cpu.Valid ∧ cpu.AuxvConsistent (cliProcessInputs i).init.auxv ∧
        ∃ s0, elf.loadState (cliProcessInputs i) cpu = .ok s0 ∧
          ¬ ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => False)
  · rcases hnot with ⟨cpu, hvalid, hauxv, s0, hload, hno_run⟩
    have hexec' := hexec_stop hvalid hauxv hload
    rcases elf_loadState_adequacy_or_stop_fsTree_at_cpu vg htop rfl hload hexec' with
      hruns | ⟨u, hsteps, hrun_u, hdiv⟩
    · exact False.elim (hno_run hruns)
    · rcases elf_loadState_adequacy_or_stop_mt_fsTree_at_cpu vg htop rfl hload hexec' with
        hruns_mt | ⟨u', mu', mon', hmt_steps, his', _, hdiv'⟩
      · exact False.elim (hno_run hruns_mt)
      · have hnone : cliRun elf i = none := by
          unfold cliRun
          split_ifs with hex
          · exfalso
            rcases hex with ⟨o, hruns_all⟩
            rcases hruns_all cpu hvalid hauxv with ⟨s0', hload', hpr⟩
            rw [hload] at hload'; injection hload' with hs_eq; subst hs_eq
            exact pureMem_not_mt_processRunsTo_of_steps_diverges hmt_steps (hdiv'.2.2 mu' mon' his') hpr
          · rfl
        exact Or.inr ⟨hnone, cpu, hvalid, hauxv, s0, u, hload, hsteps, hrun_u,
          sampleNttStuckAtPl_to_elf hsym hdiv.2.1⟩
  · have hall_runs : ∀ (cpu : Arm64.CpuProfile) (s0 : State),
        cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
        elf.loadState (cliProcessInputs i) cpu = .ok s0 →
        ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => False) := by
      intro cpu s0 hvalid hauxv hload
      exact Classical.byContradiction fun hn => hnot ⟨cpu, hvalid, hauxv, s0, hload, hn⟩
    obtain ⟨sDef, hloadDef⟩ :=
      hload_all cliDefaultCpuProfile cliDefaultCpuProfile_valid (cliDefaultCpuProfile_auxvConsistent i)
    have hrunsDef :=
      hall_runs cliDefaultCpuProfile sDef cliDefaultCpuProfile_valid
        (cliDefaultCpuProfile_auxvConsistent i) hloadDef
    obtain ⟨_, _, _, hd0⟩ := stepReachesTrace_exists_done hrunsDef
    rcases hd0 with ⟨_, _, ⟨o0, hPo0, _⟩, _⟩ | ⟨_, hfalse⟩
    · have hruns_o : CliRunsTo elf i o0 := by
        intro cpu hvalid hauxv
        obtain ⟨s0, hload⟩ := hload_all cpu hvalid hauxv
        have hruns := hall_runs cpu s0 hvalid hauxv hload
        refine ⟨s0, hload, stepReachesTrace_mono_local hruns fun _ _ hd => ?_⟩
        rcases hd with ⟨out', htout', ⟨o', hPo', hm'⟩, htr'⟩ | ⟨_, hf⟩
        · rw [hdet o' o0 hPo' hPo0] at hm'
          exact Or.inl ⟨out', htout', hm', htr'⟩
        · exact False.elim hf
      exact Or.inl ⟨o0, cliRun_eq_some_of_runsTo hruns_o, hPo0⟩
    · exact False.elim hfalse

/-- `.gib2` whole-process `SampleNttStuckAdequacyDet elf pl` discharge. -/
theorem sampleNttStuckAdequacyDet_holds (elf : ElfImage) (pl : LinkPlacement) :
    SampleNttStuckAdequacyDet elf pl :=
  sampleNttStuckAdequacyDetAt_holds .gib2 elf pl

structure CliStartupPlacement (pl : LinkPlacement) (entryAddr : BitVec 64) : Prop where
  full : LibsignalCliFullPlacement pl entryAddr := by exact {}
  cliAll : CliAllPlacement pl := by exact {}
  sym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_getauxval : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id := by decide
  ven_getauxval_errno : pl.veneerAt getauxvalAtom.id 0x48 = none := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide

@[expose] def fsViewOfEntries (entries : FsPath → Option FsEntry) (p : String) :
    Option (List (BitVec 8)) :=
  if Arm64.normalizePath p ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath then none
  else if Arm64.normalizePath p = [] then none
  else
    match entries (Arm64.normalizePath p) with
    | some (.file bs) => some bs
    | _ => none

theorem fsView_eq_fsViewOfEntries (fs : FsState) :
    fsView fs = fsViewOfEntries fs.entries := by
  funext p
  unfold fsView fsViewOfEntries FsState.files FsState.getEntry FsTree.getEntry FsState.entries FsTree.entries
  simp only [List.isEmpty_iff]
  split_ifs <;> rfl

theorem fsView_eq_of_entries_eq {fs1 fs2 : FsState} (heq : fs1.entries = fs2.entries) :
    fsView fs1 = fsView fs2 := by
  rw [fsView_eq_fsViewOfEntries, fsView_eq_fsViewOfEntries, heq]

theorem fsView_eq_of_tree_eq {fs1 fs2 : FsState} (heq : fs1.tree = fs2.tree) :
    fsView fs1 = fsView fs2 :=
  fsView_eq_of_entries_eq (congrArg FsTree.entries heq)

private theorem roDataAtomLoaded_abs64_single {atom : ObjDataAtom} {pl : LinkPlacement}
    (tgt : TargetRef) (hsz : atom.size = 8 := by decide)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .abs64, target := tgt, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsToU64 (pl.atomAddr atom.id) .discarded (pl.resolveTarget tgt 0) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  unfold dataAtomRealizesSlice at hreal; simp only [Bool.and_eq_true, beq_iff_eq] at hreal
  rcases hreal with ⟨⟨⟨hslen, _⟩, _⟩, hloop⟩; rw [hsz] at hslen hloop
  unfold dataAtomRealizesBytes at hloop
  have htake : slice.take 8 = slice := List.take_of_length_le (by omega)
  simp only [hsz, show ¬(0 ≥ 8) by omega, ↓reduceIte, hrel, htake, Bool.and_eq_true, beq_iff_eq] at hloop
  rw [hloop.1.2]; exact Entails.rfl

theorem init_fini_arrays_of_rodata {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : LibsignalCliFullPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
    let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"
    let fnFini0 := pl.atomAddr do_finiAtom.id
    (RODataAtomLoaded s_00090Atom pl ∗ RODataAtomLoaded crtbegin_initAtom pl ∗
      RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ∗
      RODataAtomLoaded crtbegin_finiAtom pl) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
  intro fn0 fn1 fn2 fnFini0
  have h0 : RODataAtomLoaded s_00090Atom pl ⊢ ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 := by
    rw [← hpl.init_arr0]; simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom init_have_lse_atomicsAtom.id 0) (atom := s_00090Atom) (pl := pl))
  have h1 : RODataAtomLoaded crtbegin_initAtom pl ⊢ ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 := by
    rw [← hpl.init_arr1]; simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom do_initAtom.id 0) (atom := crtbegin_initAtom) (pl := pl))
  have h2 : RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2 := by
    rw [← hpl.init_arr2]; simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.sym "__init_cpu_features" false) (atom := cb_aarch64_cpu_features_init_array_s8Atom) (pl := pl))
  have hf : RODataAtomLoaded crtbegin_finiAtom pl ⊢ ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
    rw [← hpl.fini_arr0]; simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom do_finiAtom.id 0) (atom := crtbegin_finiAtom) (pl := pl))
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 hf))) ?_
  have hb1 : (leBytes64 fn0 ++ leBytes64 fn1).length + (leBytes64 fn2).length ≤ 2 ^ 64 := by change 16 + 8 ≤ 2 ^ 64; decide
  have hb0 : (leBytes64 fn0).length + (leBytes64 fn1).length ≤ 2 ^ 64 := by change 8 + 8 ≤ 2 ^ 64; decide
  have hl01 : BitVec.ofNat 64 (leBytes64 fn0 ++ leBytes64 fn1).length = 16#64 := rfl
  have hl0 : BitVec.ofNat 64 (leBytes64 fn0).length = 8#64 := rfl
  have hmerge : (ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 ∗
      ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 ∗
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) := by
    unfold ptsToU64; rw [ptsTo_append hb1, ptsTo_append hb0, hl01, hl0]; sep_cancel
  exact Entails.trans (by sep_cancel) (sepConj_mono_left _ hmerge)

theorem staticLoaded_to_muslStartCtx {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} (hpl : LibsignalCliFullPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id; let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"; let fnFini0 := pl.atomAddr do_finiAtom.id
    LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ⊢
      muslRustStartCtx pl fn0 fn1 fn2 fnFini0 ∗ initLibcRustCtx pl ∗ doInitCtx pl ∗ doFiniCtx pl ∗
      CodeAtomLoaded getauxvalAtom pl ∗ MallocngLoadedAtoms pl ∗ RuntimeLoadedCtx pl := by
  intro fn0 fn1 fn2 fnFini0
  let L := LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes
  have hdup : L ⊢ L ∗ L := by rw [← pers_dup L]; exact Entails.rfl
  have harr : L ⊢ ptsTo (pl.symAddr "__init_array_start") .discarded (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 :=
    Entails.trans (by dsimp only [L]; unfold LibsignalCliStaticLoaded LibsignalCliCoreLoaded; sep_cancel) (init_fini_arrays_of_rodata hpl)
  refine Entails.trans hdup (Entails.trans (sepConj_mono_right L harr) ?_); dsimp only [L]
  unfold LibsignalCliStaticLoaded LibsignalCliCoreLoaded muslRustStartCtx startCRustCtx libcStartMainRustCtx libcStartInitRustCtx libcExitFiniRustCtx
  sep_cancel

end LibsignalBinary.Proofs.Cli.MainExecStartup1
