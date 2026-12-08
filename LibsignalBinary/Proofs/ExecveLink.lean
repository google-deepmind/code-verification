/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.LinkSpec
import LibsignalBinary.Proofs.Link

/-!
# Layout-Generic Whole-Binary `execve(2)` Adequacy Bridge (`LibsignalBinary.Proofs.ExecveLink`)

Proves `world_init_with_sigs_of_carve_static_gib2`, `.init_array` / `.fini_array` `.data.rel.ro`
projection (`init_fini_arrays_of_rodata`), and the layout-generic whole-binary adequacy theorems
`libsignalCli_extendedBinaryCorrect_of_carve` (`→ CliExtendedBinaryCorrect elfBytes`) and
`libsignalCli_pqxdhBinaryCorrect_of_carve` (`→ CliPqxdhBinaryCorrect elfBytes`) (`0-sorry`) for any
static AArch64 `ET_EXEC` ELF64 image carved against `LibsignalCliStaticLoaded` and
`LibsignalCliStaticWritable` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.ExecveLink

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN initFsState)
open AtomSep (
  SepProp Entails VaGranularity fullStateWorldAt memPool bupd_bind bupd_frame_r bupd_mono
  sepConj_mono sepConj_mono_left sepExists_elim pure_sepConj_elim_left ptsTo ptsToU64 ptsTo_append
  regsOwn tpidrOwn brkOwn physMem fdCredit vaSlotsAt sigActionsOwn sigAltStackOwn
  sigMaskOwn sigPendingOwn
  stdinStream fdOwn stdioOutFdEntry stdoutStream stderrStream fsEntries StackBelow
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom TargetRef RODataAtomLoaded relocSiteAt dataAtomRealizesSlice
  dataAtomRealizesBytes
)
open AtomSep.Process (
  ExecveStackLayout execveStackBaseNat initMachineRegs loadState_world_init_with_sigs_at
)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout crtbegin_initAtom crtbegin_finiAtom do_initAtom do_finiAtom
)
open VerifiedLibraries.RustStd (
  s_00090Atom cb_aarch64_cpu_features_init_array_s8Atom init_have_lse_atomicsAtom
)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect)
open LibsignalBinary.Proofs.Crypto.Spec (fastCheckSampleNttSymtab)
open LibsignalBinary.Proofs.Cli.Spec (CliExtendedBinaryCorrect)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliFullPlacement LibsignalCliStaticLoaded LibsignalCliStaticWritable
)
open LibsignalBinary.Proofs.Link (libsignalCli_linkedContract_holds)

/-- `execve(2)` initial world unpacking at `.gib2` granularity (`130,800` 2-MiB VA slots for
1 GiB `Mallocng` `mmap`/`brk` arenas + `sigActionsOwn` + `sigAltStackOwn`). -/
theorem world_init_with_sigs_of_carve_static_gib2 {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt .gib2 s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt .gib2 130800 ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  have hinit := loadState_world_init_with_sigs_at .gib2 hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit
  have hsup : VaGranularity.gib2.initSupply = 130800 := rfl
  rw [hsup] at hinit
  refine Entails.trans hinit (bupd_bind ?_)
  have hg : ∀ (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A11m A11p A12 A13 A14 M A15 A16 : SepProp),
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A11m ∗ A11p ∗ A12 ∗ A13 ∗ A14 ∗ M ∗ A15 ∗ A16) =
        (M ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A11m ∗ A11p ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ A16)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ac_rfl
  rw [hg]
  refine Entails.trans (sepConj_mono_left _ (hcarve hparse hload))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have hr : ∀ (L W A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A11m A11p A12 A13 A14 A15 A16 : SepProp),
      ((L ∗ W) ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A11m ∗ A11p ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ A16)) =
        (L ∗ A4 ∗ A16 ∗ A15 ∗ W ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A11m ∗ A11p ∗ A1 ∗ A2 ∗ A3 ∗ A12 ∗ A13 ∗ A14) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ac_rfl
  rw [hr]
  exact Entails.rfl

/-- Unpack an 8-byte `.data.rel.ro` pointer atom carrying a single `.abs64` relocation at offset 0. -/
theorem roDataAtomLoaded_abs64_single {atom : ObjDataAtom} {pl : LinkPlacement}
    (tgt : TargetRef)
    (hsz : atom.size = 8 := by decide)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .abs64, target := tgt, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id) .discarded (pl.resolveTarget tgt 0) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, beq_iff_eq] at hreal
  rcases hreal with ⟨⟨⟨hslen, _⟩, _⟩, hloop⟩
  rw [hsz] at hslen hloop
  unfold dataAtomRealizesBytes at hloop
  have htake : slice.take 8 = slice := List.take_of_length_le (by omega)
  simp only [hsz, show ¬(0 ≥ 8) by omega, ↓reduceIte, hrel, htake, Bool.and_eq_true, beq_iff_eq] at hloop
  rw [hloop.1.2]
  exact Entails.rfl

/-- Combine the three `.init_array` pointer atoms and single `.fini_array` pointer atom of
`libsignal-cli.elf` into contiguous `.discarded` read-only pointer tables. -/
theorem init_fini_arrays_of_rodata {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : LibsignalCliFullPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
    let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"
    let fnFini0 := pl.atomAddr do_finiAtom.id
    (RODataAtomLoaded s_00090Atom pl ∗
      RODataAtomLoaded crtbegin_initAtom pl ∗
      RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ∗
      RODataAtomLoaded crtbegin_finiAtom pl) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
  intro fn0 fn1 fn2 fnFini0
  have h0 : RODataAtomLoaded s_00090Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 := by
    rw [← hpl.init_arr0]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom init_have_lse_atomicsAtom.id 0)
        (atom := s_00090Atom) (pl := pl))
  have h1 : RODataAtomLoaded crtbegin_initAtom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 := by
    rw [← hpl.init_arr1]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom do_initAtom.id 0)
        (atom := crtbegin_initAtom) (pl := pl))
  have h2 : RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2 := by
    rw [← hpl.init_arr2]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.sym "__init_cpu_features" false)
        (atom := cb_aarch64_cpu_features_init_array_s8Atom) (pl := pl))
  have hf : RODataAtomLoaded crtbegin_finiAtom pl ⊢
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
    rw [← hpl.fini_arr0]
    simpa [LinkPlacement.targetBase] using
      (roDataAtomLoaded_abs64_single (.atom do_finiAtom.id 0)
        (atom := crtbegin_finiAtom) (pl := pl))
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 hf))) ?_
  have hb1 : (leBytes64 fn0 ++ leBytes64 fn1).length + (leBytes64 fn2).length ≤ 2 ^ 64 := by
    change 16 + 8 ≤ 2 ^ 64; decide
  have hb0 : (leBytes64 fn0).length + (leBytes64 fn1).length ≤ 2 ^ 64 := by
    change 8 + 8 ≤ 2 ^ 64; decide
  have hl01 : BitVec.ofNat 64 (leBytes64 fn0 ++ leBytes64 fn1).length = 16#64 := rfl
  have hl0 : BitVec.ofNat 64 (leBytes64 fn0).length = 8#64 := rfl
  have hmerge :
      (ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 ∗
        ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 ∗
        ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) := by
    unfold ptsToU64
    rw [ptsTo_append hb1, ptsTo_append hb0, hl01, hl0]
    sep_cancel
  refine Entails.trans ?_ (sepConj_mono_left _ hmerge)
  sep_cancel

/-- Layout-generic whole-process extended functional correctness and progress for any carved
`ET_EXEC` `elfBytes` satisfying `LibsignalCliFullPlacement` (`0-sorry`). -/
theorem libsignalCli_extendedBinaryCorrect_of_carve
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    (phdrAddr entryAddr tdataVaddr : BitVec 64)
    (phnum tlsIdx fileSize tailOff : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp)
    (hpl : LibsignalCliFullPlacement pl entryAddr)
    (hparse_ex :
      ∃ img : ElfImage,
        ElfImage.parse elfBytes = .ok img ∧
        img.WellFormed = true ∧
        img.entry = entryAddr ∧
        img.phdrVaddr = phdrAddr ∧
        img.phent = 56 ∧
        img.phnum = phnum ∧
        img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hloaded : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsymtab : fastCheckSampleNttSymtab elfBytes fileSize tailOff pl = true) :
    CliExtendedBinaryCorrect elfBytes := by
  rcases hparse_ex with ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩
  have hlink := libsignalCli_linkedContract_holds hpl
  refine ⟨elf, hparse, ?_⟩
  exact hlink.cli.elf_extended_correct
    hpl hwf hentry hphdr hphent hphnum hbrk
    (fun hl => hcarve hparse hl)
    htls hloaded hwritable
    (hlink.crypto.symtab_sound hsymtab hparse)

/-- Layout-generic whole-process PQXDH + SPQR binary correctness (`CliPqxdhBinaryCorrect elfBytes`)
derived directly from `libsignalCli_extendedBinaryCorrect_of_carve` (`0-sorry`). -/
theorem libsignalCli_pqxdhBinaryCorrect_of_carve
    (elfBytes : List (BitVec 8))
    (pl : LinkPlacement)
    (phdrAddr entryAddr tdataVaddr : BitVec 64)
    (phnum tlsIdx fileSize tailOff : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp)
    (hpl : LibsignalCliFullPlacement pl entryAddr)
    (hparse_ex :
      ∃ img : ElfImage,
        ElfImage.parse elfBytes = .ok img ∧
        img.WellFormed = true ∧
        img.entry = entryAddr ∧
        img.phdrVaddr = phdrAddr ∧
        img.phent = 56 ∧
        img.phnum = phnum ∧
        img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hloaded : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsymtab : fastCheckSampleNttSymtab elfBytes fileSize tailOff pl = true) :
    CliPqxdhBinaryCorrect elfBytes := by
  rcases libsignalCli_extendedBinaryCorrect_of_carve
      elfBytes pl phdrAddr entryAddr tdataVaddr phnum tlsIdx fileSize tailOff
      phdrBytes tdataBytes LoadedCtx WritableInit hpl hparse_ex hcarve htls hloaded hwritable
      hsymtab with ⟨elf, hparse, hext⟩
  exact ⟨elf, hparse, hext.pqxdh_correct⟩

end LibsignalBinary.Proofs.ExecveLink
