/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
public import BugInjection.Proofs.Spec.CliExec.InitPlacedSound
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialCkptCore
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundMem
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundVm
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundCore
public import BugInjection.Proofs.Spec.CliExec.Stage1PartialBridge

/-!
# End-to-End `cliRun` Soundness for Partial & Relocatable-`mmap` Evaluation (`PartialEvalSound`)

Thin specification bridge connecting the 100% spec-free `PartialEvalSoundCore` / `PartialCkptCore`
evaluators, `InitPlacedSound`, `PlacedExecSound`, and `Stage1PartialBridge.PartialExecInv` directly
to `CryptoVerification.SignalSession.cliRun`.

Supports BOTH pure partial chunk chains (`ElfPartialChunkReachable`) and hook-interleaved proofs
(`PartialExecInv` threading partial chunks and verified Stage-1 Hoare hooks in `Call<k>.lean`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSound

open Arm64 Arm64.Mem Arm64.Process
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess cliAbortStderrBanners cliProcessInputs cliRun filesOf fsView
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  sub_lt_iff_range withForcedBinTree_eq withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced PrebuiltElfPlaced checkFastAborted checkFastExited checkFastExited0
  initFastStateFromBasePlacedProcess isExitedWith isSignaledWith sigAbrt
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  fastAbortStderrBanners_eq fastFsMatchesFilesOf_sound
)
open Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced (
  PrebuildSpecPlaced prebuildElfPlaced_sound
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced initFastStateFromBasePlacedProcess_congr
  prebuiltOfFullPlaced
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced (ElfFullValidPlaced)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced cliRun_eq_some
)
open Symbolic.BugInjection.Proofs.CliExec.InitPlacedSound (
  initFastStateFromBasePlacedProcess_sound
)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (PartialFastState)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState (
  PartialSigStateInv PartialUserVaMappedMem initPartialState
  initPartialStateFromBasePlacedProcess
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore (
  FastReachablePartial checkPartialAborted checkPartialExited checkPartialExited0
  fastRunChunkPartial fastRunChunkPartial_eq fastRunExactPartial fastRunExactPartial_reachable
)
open Symbolic.BugInjection.Proofs.CliExec.PartialCkptCore (
  ElfPartialChunkReachable MkPartialCkpt checkElfFinalChunkPartialAborted
  checkElfFinalChunkPartialExited checkElfFinalChunkPartialExited0
  checkElfFinalExactPartialAborted checkElfFinalExactPartialExited
  checkElfFinalExactPartialExited0 initPartialStateFromBasePlacedProcess_congr
  runElfChunkPartialLHS runElfChunkPartialRHS runElfExactPartialLHS
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem (GuardedStaticMapped)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundVm (initPartialState_agrees_of_fast)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundCore (
  PartialProgSound fastReachablePartial_sound keepsFrozen_refl stepReachesTrace_of_stepReaches
  stepReaches_bind stepReaches_mono
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge (
  PartialExecInv StorageGuardInv partialExecInv_storage_of_guardedPreserved
)

theorem partialProgSound_eq_fastProgSoundPlaced :
    PartialProgSound = FastProgSoundPlaced := rfl

/-! ## 1. Initialization Soundness (`initPartialStateFromBasePlacedProcess_sound`) -/

private theorem loadCellAt_some_region {regions : List Snapshot.Region} {a : BitVec 64}
    {op : Option (Perm × LinuxVmMeta)} {b : BitVec 8}
    (h : Snapshot.loadCellAt regions a = some (op, b)) :
    ∃ r ∈ regions, (a - r.start).toNat < r.bytes.length ∧
      ∃ vm : LinuxVmMeta, op = some (r.perm, vm) ∧ vm.lazyFree = false := by
  induction regions with
  | nil => simp [Snapshot.loadCellAt] at h
  | cons r rs ih =>
    simp only [Snapshot.loadCellAt, List.findSome?_cons] at h
    by_cases hlt : (a - r.start).toNat < r.bytes.length
    · simp only [hlt, ↓reduceDIte] at h
      injection h with h
      exact ⟨r, List.mem_cons_self .., hlt, _, (congrArg Prod.fst h).symm, rfl⟩
    · simp only [hlt, ↓reduceDIte] at h
      obtain ⟨q, hq, hlt', vm, hop, hlf⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hlt', vm, hop, hlf⟩

private theorem loadCellAt_none_or_lazyFree_false {regions : List Snapshot.Region} (a : BitVec 64) :
    (⟨Snapshot.loadCellAt regions⟩ : Memory).isLazyFree a = false := by
  unfold Mem.isLazyFree
  dsimp only
  cases hc : Snapshot.loadCellAt regions a with
  | none => rfl
  | some cell =>
    rcases cell with ⟨op, b⟩
    obtain ⟨_, _, _, vm, rfl, hlf⟩ := loadCellAt_some_region hc
    exact hlf

private theorem mapZero_isLazyFree_false {m : Memory} (base : BitVec 64) (sz : Nat)
    (h : ∀ a : BitVec 64, m.isLazyFree a = false) (a : BitVec 64) :
    (m.mapZero base sz).isLazyFree a = false := by
  unfold Mem.isLazyFree Mem.mapZero
  dsimp only
  by_cases hc : (decide ((a - base).toNat < sz) && !(m.perm a).mapped) = true
  · simp only [hc, ↓reduceIte]; rfl
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
    exact h a

private theorem initPartialState_bounds {fs0 : FastState} {ps0 : PartialFastState}
    (h : initPartialState fs0 = some ps0) :
    fs0.brkStart.toNat ≤ fs0.mem.stackBase ∧
    fs0.mem.stackBase ≤ fs0.mem.stackTop ∧
    fs0.mem.stackTop ≤ USER_VA_LIMIT ∧
    ps0.guardedStatic = [] := by
  unfold initPartialState at h
  split at h
  · rename_i hc
    injection h with h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
  · nomatch h

/-- Soundness of `initPartialStateFromBasePlacedProcess`: produces initial concrete `Arm64.State`
`s0` loaded by `elf.loadState pinputs`, together with `PartialFastState.Agrees`, `GuardedStaticMapped`,
`PartialProgSound`, and `ps0.guardedStatic = []`. -/
theorem initPartialStateFromBasePlacedProcess_sound
    {elf : ElfImage} {pb : PrebuiltElfPlaced} {pinputs : ProcessInputs} {ps0 : PartialFastState}
    (hspec : PrebuildSpecPlaced elf pb)
    (hinit : initPartialStateFromBasePlacedProcess elf pb pinputs = some ps0) :
    ∃ s0 : State,
      elf.loadState pinputs = .ok s0 ∧
      ps0.Agrees (fun _ => 0#64) s0 ∧
      GuardedStaticMapped ps0 ∧
      PartialProgSound pb.prog s0.mem ∧
      ps0.guardedStatic = [] := by
  unfold initPartialStateFromBasePlacedProcess at hinit
  cases hinit_fs : initFastStateFromBasePlacedProcess elf pb pinputs with
  | none => rw [hinit_fs] at hinit; nomatch hinit
  | some fs0 =>
    rw [hinit_fs] at hinit
    obtain ⟨s0, hload, hag_fs, hfp⟩ :=
      initFastStateFromBasePlacedProcess_sound hspec hinit_fs
    obtain ⟨hbrk_sb_p, hsb_top_p, htop_lim, hgs_nil⟩ := initPartialState_bounds hinit
    -- Extract stack layout & exact `s0` fields from `initFastStateFromBasePlacedProcess` + `elf.loadState`.
    have hinit_fs' := hinit_fs
    unfold initFastStateFromBasePlacedProcess at hinit_fs'
    cases hdirs : pinputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hinit_fs'
      cases hfiles : pinputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hinit_fs'
        cases hstk : buildInitialStack elf pinputs with
        | error _ => rw [hstk] at hinit_fs'; nomatch hinit_fs'
        | ok pair =>
          rcases pair with ⟨sp, stackRegion⟩
          rw [hstk] at hinit_fs'; dsimp only at hinit_fs'
          rw [withForcedNat_eq] at hinit_fs'
          split at hinit_fs'
          · rename_i hsz_top
            split at hinit_fs'
            · rename_i hstack_bnds
              simp only [withForcedBinTree_eq] at hinit_fs'
              injection hinit_fs' with hfs0_eq
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hstack_bnds
              rcases hstack_bnds with ⟨⟨⟨hbrk_sb, hsb_stk⟩, hstk_top⟩, _⟩
              have hfs0_brk : fs0.brkStart = elf.brkStart := by rw [← hfs0_eq]
              have hfs0_sb : fs0.mem.stackBase = pinputs.init.stackTop.toNat - pinputs.init.stackSize := by
                rw [← hfs0_eq]
              have hfs0_top : fs0.mem.stackTop = pinputs.init.stackTop.toNat := by
                rw [← hfs0_eq]
              have hload_ex : elf.loadState pinputs = .ok {
                  regs := RegFile.empty, vregs := VRegFile.empty, sp := sp, pc := elf.entry,
                  pstate := PState.zero,
                  mem := (⟨Snapshot.loadCellAt (elf.segments ++ [stackRegion])⟩ : Memory).mapZero
                           (BitVec.ofNat 64 (pinputs.init.stackTop.toNat - pinputs.init.stackSize))
                           pinputs.init.stackSize,
                  tpidrEl0 := 0#64,
                  exclFails := pinputs.init.exclFails, status := .Running,
                  os := {
                    brkStart := elf.brkStart, brk := elf.brkStart,
                    physMemAvail := pinputs.init.physMemAvail, fs := initFsState pinputs,
                    trace := [], sigMask := 0#64, sigPending := 0#64 } } := by
                simp only [ElfImage.loadState, hspec.wellFormed, hdirs, hfiles, hstk,
                  Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rfl
              have hs0_eq : s0 = {
                  regs := RegFile.empty, vregs := VRegFile.empty, sp := sp, pc := elf.entry,
                  pstate := PState.zero,
                  mem := (⟨Snapshot.loadCellAt (elf.segments ++ [stackRegion])⟩ : Memory).mapZero
                           (BitVec.ofNat 64 (pinputs.init.stackTop.toNat - pinputs.init.stackSize))
                           pinputs.init.stackSize,
                  tpidrEl0 := 0#64,
                  exclFails := pinputs.init.exclFails, status := .Running,
                  os := {
                    brkStart := elf.brkStart, brk := elf.brkStart,
                    physMemAvail := pinputs.init.physMemAvail, fs := initFsState pinputs,
                    trace := [], sigMask := 0#64, sigPending := 0#64 } } :=
                Except.ok.inj (hload.symm.trans hload_ex)
              have htop_lim' : pinputs.init.stackTop.toNat ≤ USER_VA_LIMIT := by
                rw [← hfs0_top]; exact htop_lim
              have hlim_lt : USER_VA_LIMIT < 2 ^ 64 := by decide
              have htop_lt : pinputs.init.stackTop.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt htop_lim' hlim_lt
              have hsb_toNat : (BitVec.ofNat 64 (pinputs.init.stackTop.toNat - pinputs.init.stackSize)).toNat =
                  pinputs.init.stackTop.toNat - pinputs.init.stackSize := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hmapped_loc : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true →
                  a.toNat < elf.brkStart.toNat ∨
                  (pinputs.init.stackTop.toNat - pinputs.init.stackSize ≤ a.toNat ∧
                    a.toNat < pinputs.init.stackTop.toNat) := by
                intro a hmp
                rw [hs0_eq] at hmp
                unfold Mem.perm Mem.mapZero at hmp
                dsimp only at hmp
                by_cases hcond :
                    (decide ((a - BitVec.ofNat 64 (pinputs.init.stackTop.toNat - pinputs.init.stackSize)).toNat <
                      pinputs.init.stackSize) &&
                     !(({ cells := Snapshot.loadCellAt (elf.segments ++ [stackRegion]) } : Memory).perm a).mapped) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have hwrap : (BitVec.ofNat 64 (pinputs.init.stackTop.toNat - pinputs.init.stackSize)).toNat +
                      pinputs.init.stackSize ≤ 2 ^ 64 := by rw [hsb_toNat]; omega
                  have hr := (sub_lt_iff_range hwrap).mp hcond.1
                  rw [hsb_toNat] at hr
                  exact Or.inr ⟨hr.1, by omega⟩
                · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hmp
                  cases hc : Snapshot.loadCellAt (elf.segments ++ [stackRegion]) a with
                  | none => rw [hc] at hmp; nomatch hmp
                  | some cell =>
                    rcases cell with ⟨op, b⟩
                    obtain ⟨r, hr_mem, hlt, _, _, _⟩ := loadCellAt_some_region hc
                    rcases List.mem_append.mp hr_mem with hr_seg | hr_stk
                    · have hle := hspec.seg_le_brk r hr_seg
                      have hwrap : r.start.toNat + r.bytes.length ≤ 2 ^ 64 := by omega
                      have hr := (sub_lt_iff_range hwrap).mp hlt
                      exact Or.inl (by omega)
                    · rw [List.mem_singleton] at hr_stk; subst hr_stk
                      have hwrap : r.start.toNat + r.bytes.length ≤ 2 ^ 64 := by omega
                      have hr := (sub_lt_iff_range hwrap).mp hlt
                      exact Or.inr ⟨by omega, by omega⟩
              have hva : PartialUserVaMappedMem s0.mem := by
                intro a hmp
                rcases hmapped_loc a hmp with hlo | ⟨_, hhi⟩ <;> omega
              have hsig : PartialSigStateInv s0 := by
                rw [hs0_eq]
                exact ⟨by change (0#64 &&& ~~~0#64) = 0#64; decide,
                       by change (0#64 &&& ~~~SIGABRT_MASK) = 0#64; decide⟩
              have hnlf : ∀ a : BitVec 64, s0.mem.isLazyFree a = false := by
                intro a; rw [hs0_eq]
                exact mapZero_isLazyFree_false _ _ (loadCellAt_none_or_lazyFree_false) a
              have hgap : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT → (s0.mem.perm a).mapped = true →
                  a.toNat < fs0.brkStart.toNat ∨ fs0.mem.stackBase ≤ a.toNat := by
                intro a _ hmp
                rw [hfs0_brk, hfs0_sb]
                rcases hmapped_loc a hmp with hlo | ⟨hlo, _⟩
                · exact Or.inl hlo
                · exact Or.inr hlo
              obtain ⟨hag_p, hgm_p⟩ := initPartialState_agrees_of_fast hag_fs hva hsig hnlf hgap hinit
              exact ⟨s0, hload, hag_p, hgm_p, hfp, hgs_nil⟩
            · nomatch hinit_fs'
          · nomatch hinit_fs'
      · simp only [hfiles, ↓reduceIte] at hinit_fs'; nomatch hinit_fs'
    · simp only [hdirs, ↓reduceIte] at hinit_fs'; nomatch hinit_fs'

/-- Initialize `Stage1PartialBridge.PartialExecInv` from `ElfFullValidPlaced elf fs` and
`initPartialStateFromBasePlacedProcess` on `headerElfOfFullPlaced fs`. -/
theorem partialExecInv_init_of_elfFullValidPlaced
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    (hv : ElfFullValidPlaced elf fs)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs = some ps0) :
    ∃ s0 : State,
      elf.loadState pinputs = .ok s0 ∧
      PartialExecInv s0 storageAddr? ps0 s0 ∧
      PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem := by
  have hinit_e :
      initPartialStateFromBasePlacedProcess elf (prebuiltOfFullPlaced fs) pinputs = some ps0 := by
    rw [initPartialStateFromBasePlacedProcess_congr (e1 := elf) (e2 := headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs
      hv.entry_eq hv.phdrVaddr_eq hv.phent_eq hv.phnum_eq hv.brkStart_eq, hinit]
  obtain ⟨s0, hload, hag, hgm, hfp, hgs_nil⟩ :=
    initPartialStateFromBasePlacedProcess_sound (prebuildElfPlaced_sound hv.prebuild_eq) hinit_e
  have hst : StorageGuardInv storageAddr? ps0 s0 := by
    cases storageAddr? with
    | none => trivial
    | some sa => intro hmem; rw [hgs_nil] at hmem; cases hmem
  exact ⟨s0, hload, ⟨⟨fun _ => 0#64, hag⟩, hgm, keepsFrozen_refl _, hst⟩, hfp⟩

/-! ## 2. Advancing `PartialExecInv` Across Partial Chunks & Interleaved Hooks -/

/-- Advance `PartialExecInv` across any `FastReachablePartial` multi-chunk trace. -/
theorem partialExecInv_step_reachable
    {fp : FastProgPlaced} {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : PartialFastState}
    (hfp : PartialProgSound fp s0.mem)
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hreach : FastReachablePartial fp ps1 ps2) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 := by
  obtain ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ := hinv
  refine stepReaches_mono ?_ (fastReachablePartial_sound hreach hfp hag hgm hkf)
  intro sf ⟨hρf, hgmf, hkff, hgp, hgs_eq⟩
  exact ⟨hρf, hgmf, hkff,
    partialExecInv_storage_of_guardedPreserved ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ hgs_eq hgp⟩

/-- Compose an accumulated `StepReaches` invariant with a `2 ^ k`-step `runElfChunkPartialLHS`
equality (`rfl_kernel`). -/
theorem partialExecInv_step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {k : Nat} {src dst : MkPartialCkpt}
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hchunk : runElfChunkPartialLHS fs pinputs k src = runElfChunkPartialRHS fs pinputs dst) :
    StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (dst (prebuiltOfFullPlaced fs) ps0)) s0 := by
  unfold runElfChunkPartialLHS runElfChunkPartialRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  exact stepReaches_bind hprev (fun s1 hinv =>
    partialExecInv_step_reachable hfp hinv (.pow2 k (fastRunChunkPartial_eq hchunk)))

/-- Compose an accumulated `StepReaches` invariant with an arbitrary `n`-step
`runElfExactPartialLHS` equality (`rfl_kernel`). -/
theorem partialExecInv_step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {n : Nat} {src dst : MkPartialCkpt}
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hchunk : runElfExactPartialLHS fs pinputs n src = runElfChunkPartialRHS fs pinputs dst) :
    StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (dst (prebuiltOfFullPlaced fs) ps0)) s0 := by
  unfold runElfExactPartialLHS runElfChunkPartialRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  exact stepReaches_bind hprev (fun s1 hinv =>
    partialExecInv_step_reachable hfp hinv (fastRunExactPartial_reachable hchunk))

/-! ## 3. Outcome Checkers & End-to-End `cliRun` Adequacy -/

theorem checkPartialExited_sound
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {sf : State} {code : BitVec 64}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hag : ps.Agrees ρ sf)
    (hchk : checkPartialExited ps code expectedStdout expectedFiles = true) :
    sf.status = .Exited code ∧
      OutcomeMatchesProcess
        (.exited (code.toNat % 256) expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState code sf) := by
  unfold checkPartialExited checkFastExited at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hexit, hstdout⟩, hstderr⟩, hfiles⟩
  have hst : sf.status = .Exited code := by
    rw [← hag.status]
    cases h : ps.fs.status <;> simp [isExitedWith, h] at hexit
    exact congrArg Arm64.ExecStatus.Exited hexit
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = expectedStdout := by
    rw [← hag.trace]
    exact eq_of_beq hstdout
  have herr_eq : ProcessOutcome.traceStreamBytes .stderr sf.trace = [] := by
    rw [← hag.trace]
    exact eq_of_beq hstderr
  have hfs_eq : fsView sf.fs = filesOf expectedFiles :=
    fastFsMatchesFilesOf_sound hag.fs hfiles
  exact ⟨hst, rfl, rfl, hout_eq, herr_eq, hfs_eq⟩

theorem checkPartialExited0_sound
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {sf : State}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hag : ps.Agrees ρ sf)
    (hchk : checkPartialExited0 ps expectedStdout expectedFiles = true) :
    sf.status = .Exited 0#64 ∧
      OutcomeMatchesProcess
        (.exited 0 expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState 0#64 sf) :=
  checkPartialExited_sound hag hchk

theorem checkPartialAborted_sound
    {ρ : Nat → BitVec 64} {ps : PartialFastState} {sf : State}
    (hag : ps.Agrees ρ sf)
    (hchk : checkPartialAborted ps = true) :
    sf.status = .Signaled sigAbrt ∧
      OutcomeMatchesProcess .aborted (ProcessOutcome.ofSignal sigAbrt sf) := by
  unfold checkPartialAborted checkFastAborted at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hsig, hstdout⟩, hstderr⟩
  have hst : sf.status = .Signaled sigAbrt := by
    rw [← hag.status]
    cases h : ps.fs.status <;> simp [isSignaledWith, h] at hsig
    exact congrArg Arm64.ExecStatus.Signaled hsig
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = [] := by
    rw [← hag.trace]
    exact eq_of_beq hstdout
  have herr_mem : ProcessOutcome.traceStreamBytes .stderr sf.trace ∈ cliAbortStderrBanners := by
    rw [← hag.trace, ← fastAbortStderrBanners_eq]
    exact List.contains_iff_mem.mp hstderr
  exact ⟨hst, rfl, rfl, hout_eq, herr_mem⟩

private theorem cliRun_of_stepReaches_exited
    {elf : ElfImage} {inp : Inputs} {s0 : State} {psf : PartialFastState}
    {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hreach : StepReaches Program.pureMem (fun sf => ∃ ρ, psf.Agrees ρ sf) s0)
    (hchk : checkPartialExited psf code outStdout outFiles = true) :
    cliRun elf inp = some (.exited (code.toNat % 256) outStdout (filesOf outFiles)) := by
  refine cliRun_eq_some ⟨s0, hload, ?_⟩
  refine stepReachesTrace_of_stepReaches (stepReaches_mono ?_ hreach) []
  intro sf ⟨ρ, hag⟩
  obtain ⟨hst, hout⟩ := checkPartialExited_sound hag hchk
  exact Or.inl ⟨ProcessOutcome.ofState code sf, Or.inl ⟨code, hst, rfl⟩, hout, trivial⟩

private theorem cliRun_of_stepReaches_aborted
    {elf : ElfImage} {inp : Inputs} {s0 : State} {psf : PartialFastState}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hreach : StepReaches Program.pureMem (fun sf => ∃ ρ, psf.Agrees ρ sf) s0)
    (hchk : checkPartialAborted psf = true) :
    cliRun elf inp = some .aborted := by
  refine cliRun_eq_some ⟨s0, hload, ?_⟩
  refine stepReachesTrace_of_stepReaches (stepReaches_mono ?_ hreach) []
  intro sf ⟨ρ, hag⟩
  obtain ⟨hst, hout⟩ := checkPartialAborted_sound hag hchk
  exact Or.inl ⟨ProcessOutcome.ofSignal sigAbrt sf, Or.inr ⟨sigAbrt, hst, rfl⟩, hout, trivial⟩

/-- Close `cliRun elf inp` directly from an interleaved `PartialExecInv` reachability proof
and a `checkPartialExited` check on the final partial checkpoint `psf`. -/
theorem cliRun_of_partialExecInv_exited
    {elf : ElfImage} {inp : Inputs} {s0 : State} {storageAddr? : Option (BitVec 64)}
    {psf : PartialFastState} {code : BitVec 64}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hreach : StepReaches Program.pureMem (PartialExecInv s0 storageAddr? psf) s0)
    (hchk : checkPartialExited psf code outStdout outFiles = true) :
    cliRun elf inp = some (.exited (code.toNat % 256) outStdout (filesOf outFiles)) :=
  cliRun_of_stepReaches_exited hload (stepReaches_mono (fun _ h => h.1) hreach) hchk

/-- Close `cliRun elf inp` (exit code 0) directly from `PartialExecInv` + `checkPartialExited0`. -/
theorem cliRun_of_partialExecInv_exited0
    {elf : ElfImage} {inp : Inputs} {s0 : State} {storageAddr? : Option (BitVec 64)}
    {psf : PartialFastState}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hreach : StepReaches Program.pureMem (PartialExecInv s0 storageAddr? psf) s0)
    (hchk : checkPartialExited0 psf outStdout outFiles = true) :
    cliRun elf inp = some (.exited 0 outStdout (filesOf outFiles)) :=
  cliRun_of_partialExecInv_exited hload hreach hchk

/-- Close `cliRun elf inp = some .aborted` directly from `PartialExecInv` + `checkPartialAborted`. -/
theorem cliRun_of_partialExecInv_aborted
    {elf : ElfImage} {inp : Inputs} {s0 : State} {storageAddr? : Option (BitVec 64)}
    {psf : PartialFastState}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hreach : StepReaches Program.pureMem (PartialExecInv s0 storageAddr? psf) s0)
    (hchk : checkPartialAborted psf = true) :
    cliRun elf inp = some .aborted :=
  cliRun_of_stepReaches_aborted hload (stepReaches_mono (fun _ h => h.1) hreach) hchk

/-! ## 4. Turnkey Final-Chunk `cliRun` Wrappers (Hook-Interleaved & Pure-Chunk) -/

/-- Close `cliRun elf realInp` from an interleaved `PartialExecInv` trace ending at `src`,
plus a final `2 ^ k`-step `checkElfFinalChunkPartialExited` check. -/
theorem cliRun_of_partialExecInv_finalChunk_exited
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {k : Nat} {src : MkPartialCkpt} {code : BitVec 64}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs realInp) = .ok s0)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hok : checkElfFinalChunkPartialExited fs fastInp k src code fastStdout outFiles = true) :
    cliRun elf realInp = some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  unfold checkElfFinalChunkPartialExited at hok; dsimp only at hok
  rw [hinit] at hok; dsimp only at hok
  cases hrun : fastRunChunkPartial (prebuiltOfFullPlaced fs).prog k
      (src (prebuiltOfFullPlaced fs) ps0) with
  | none => rw [hrun] at hok; nomatch hok
  | some psf =>
    rw [hrun] at hok
    have hfin := stepReaches_bind hprev (fun s1 hinv =>
      partialExecInv_step_reachable hfp hinv (.pow2 k (fastRunChunkPartial_eq hrun)))
    exact cliRun_of_partialExecInv_exited hload hfin hok

theorem cliRun_of_partialExecInv_finalChunk_exited0
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {k : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs realInp) = .ok s0)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hok : checkElfFinalChunkPartialExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRun elf realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRun_of_partialExecInv_finalChunk_exited hload hinp hstd hfp hinit hprev hok

theorem cliRun_of_partialExecInv_finalChunk_aborted
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {k : Nat} {src : MkPartialCkpt}
    (hload : elf.loadState (cliProcessInputs realInp) = .ok s0)
    (hinp : cliProcessInputs realInp = fastInp)
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hok : checkElfFinalChunkPartialAborted fs fastInp k src = true) :
    cliRun elf realInp = some .aborted := by
  subst hinp
  unfold checkElfFinalChunkPartialAborted at hok; dsimp only at hok
  rw [hinit] at hok; dsimp only at hok
  cases hrun : fastRunChunkPartial (prebuiltOfFullPlaced fs).prog k
      (src (prebuiltOfFullPlaced fs) ps0) with
  | none => rw [hrun] at hok; nomatch hok
  | some psf =>
    rw [hrun] at hok
    have hfin := stepReaches_bind hprev (fun s1 hinv =>
      partialExecInv_step_reachable hfp hinv (.pow2 k (fastRunChunkPartial_eq hrun)))
    exact cliRun_of_partialExecInv_aborted hload hfin hok

theorem cliRun_of_partialExecInv_finalExact_exited
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {n : Nat} {src : MkPartialCkpt} {code : BitVec 64}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs realInp) = .ok s0)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hok : checkElfFinalExactPartialExited fs fastInp n src code fastStdout outFiles = true) :
    cliRun elf realInp = some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  unfold checkElfFinalExactPartialExited at hok; dsimp only at hok
  rw [hinit] at hok; dsimp only at hok
  cases hrun : fastRunExactPartial (prebuiltOfFullPlaced fs).prog n
      (src (prebuiltOfFullPlaced fs) ps0) with
  | none => rw [hrun] at hok; nomatch hok
  | some psf =>
    rw [hrun] at hok
    have hfin := stepReaches_bind hprev (fun s1 hinv =>
      partialExecInv_step_reachable hfp hinv (fastRunExactPartial_reachable hrun))
    exact cliRun_of_partialExecInv_exited hload hfin hok

theorem cliRun_of_partialExecInv_finalExact_exited0
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {n : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs realInp) = .ok s0)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hok : checkElfFinalExactPartialExited0 fs fastInp n src fastStdout outFiles = true) :
    cliRun elf realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRun_of_partialExecInv_finalExact_exited hload hinp hstd hfp hinit hprev hok

theorem cliRun_of_partialExecInv_finalExact_aborted
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {s0 : State} {storageAddr? : Option (BitVec 64)} {ps0 : PartialFastState}
    {n : Nat} {src : MkPartialCkpt}
    (hload : elf.loadState (cliProcessInputs realInp) = .ok s0)
    (hinp : cliProcessInputs realInp = fastInp)
    (hfp : PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem)
    (hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp = some ps0)
    (hprev : StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (src (prebuiltOfFullPlaced fs) ps0)) s0)
    (hok : checkElfFinalExactPartialAborted fs fastInp n src = true) :
    cliRun elf realInp = some .aborted := by
  subst hinp
  unfold checkElfFinalExactPartialAborted at hok; dsimp only at hok
  rw [hinit] at hok; dsimp only at hok
  cases hrun : fastRunExactPartial (prebuiltOfFullPlaced fs).prog n
      (src (prebuiltOfFullPlaced fs) ps0) with
  | none => rw [hrun] at hok; nomatch hok
  | some psf =>
    rw [hrun] at hok
    have hfin := stepReaches_bind hprev (fun s1 hinv =>
      partialExecInv_step_reachable hfp hinv (fastRunExactPartial_reachable hrun))
    exact cliRun_of_partialExecInv_aborted hload hfin hok

/-- Pure partial-chunk (no-hooks) turnkey `cliRun` adequacy for `.exited code`. -/
theorem cliRun_of_elfFinalChunkPartialExited
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkPartialCkpt} {code : BitVec 64}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidPlaced elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialChunkReachable fs fastInp src)
    (hok : checkElfFinalChunkPartialExited fs fastInp k src code fastStdout outFiles = true) :
    cliRun elf realInp = some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  have hok' := hok
  unfold checkElfFinalChunkPartialExited at hok'; dsimp only at hok'
  cases hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) (cliProcessInputs realInp) with
  | none => rw [hinit] at hok'; nomatch hok'
  | some ps0 =>
    obtain ⟨s0, hload, hinv0, hfp⟩ :=
      partialExecInv_init_of_elfFullValidPlaced (storageAddr? := none) hv hinit
    have hprev := partialExecInv_step_reachable hfp hinv0 (hreach ps0 hinit)
    exact cliRun_of_partialExecInv_finalChunk_exited hload rfl rfl hfp hinit hprev hok

/-- Pure partial-chunk (no-hooks) turnkey `cliRun` adequacy for `.exited 0`. -/
theorem cliRun_of_elfFinalChunkPartialExited0
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidPlaced elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialChunkReachable fs fastInp src)
    (hok : checkElfFinalChunkPartialExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRun elf realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRun_of_elfFinalChunkPartialExited hv hinp hstd hreach hok

/-- Pure partial-chunk (no-hooks) turnkey `cliRun` adequacy for `.aborted`. -/
theorem cliRun_of_elfFinalChunkPartialAborted
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidPlaced elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialChunkReachable fs fastInp src)
    (hok : checkElfFinalChunkPartialAborted fs fastInp k src = true) :
    cliRun elf realInp = some .aborted := by
  subst hinp
  have hok' := hok
  unfold checkElfFinalChunkPartialAborted at hok'; dsimp only at hok'
  cases hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) (cliProcessInputs realInp) with
  | none => rw [hinit] at hok'; nomatch hok'
  | some ps0 =>
    obtain ⟨s0, hload, hinv0, hfp⟩ :=
      partialExecInv_init_of_elfFullValidPlaced (storageAddr? := none) hv hinit
    have hprev := partialExecInv_step_reachable hfp hinv0 (hreach ps0 hinit)
    exact cliRun_of_partialExecInv_finalChunk_aborted hload rfl hfp hinit hprev hok

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSound

end
