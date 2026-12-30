/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Runtime.Spec
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64ErasedSteps
import GeneratedLean.VDec.CliV5PhLdadd4RelDecomp
import GeneratedLean.VDec.CliV5PhSwp1RelaxDecomp
import GeneratedLean.VDec.CliV5PhCas1RelaxDecomp

/-!
# Shared Placement & Out-of-Line Atomics (`Cli.LinkPanicHookBase`)

Foundation module for the `std::panicking::panic_with_hook` machine-code `SIGABRT` proof in
[LibsignalBinary](../../../README.md):
1. `PanicHookExtraPlacement` & `PanicHookExtraCtx` for carved `Runtime` / `MuslRust` atoms,
2. `.rodata` / `.data.rel.ro` `.abs64` slot extraction (`roDataAtomLoaded_abs64_target_slot`) and
   `reaches_mat_uninit`,
3. Out-of-line `compiler_builtins` atomics in `PanicHookAtoms` (`__aarch64_ldadd4_rel`,
   `__aarch64_swp1_relax`, `__aarch64_cas1_relax`) via ProofLib V4/V5 (`Arm64CcLowerSoundTermNoTpidr`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow bupd_intro emp emp_sepConj exclFuel
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono
  sepImp_intro sepOr_elim
)
open AtomSep.ObjLink (
  CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded
  RelocSite TargetRef dataAtomRealizesBytes dataAtomRealizesSlice
  dataAtomRealizesSlice_bounds ptsTo_discarded_subslice relocSiteAt
)
open VerifiedLibraries.MuslRust (
  memcpyAtom syscallAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom writeAtom
)
open VerifiedLibraries.RustStd (
  OutlineAtomicPreserved aarch64_cas4_acqAtom aarch64_have_lse_atomicsAtom
  aarch64_swp4_relAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom
)
open LibsignalBinary.Proofs.Runtime.Defs (OutlineLdaddPreserved)
open LibsignalBinary.Generated.PanicHook (
  aarch64_cas1_relaxAtom aarch64_ldadd4_relAtom aarch64_swp1_relaxAtom
)
open ProofLib.V4 (AllocaId CallConv Val V4Fn wpBlockTerm wpFnTerm)
open ProofLib.Arm64.V4 (
  Arm64AtomHints Arm64CcLowerSoundTermNoTpidr Arm64EnvCtx Arm64Loc CallConvPreserved
  allocaRes arm64AtomBridge_ccLowerSoundTermNoTpidr arm64CallConvTableOf arm64V4Arch
  arm64V4Arch_exclFuel calleeSavedPreserved_of_aapcs64Preserved checkArm64Atom
  mkArm64CallConv readCallConvArgs readCallConvRets
)
open ProofLib.Arm64.V4.ErasedSteps (
  evalPureOps wpBlockTerm_step_erased wpOps_cons_assert_erased wpOps_cons_casAtm_erased
  wpOps_cons_loadAtm_erased wpOps_cons_load_erased wpOps_cons_rmwAtm_erased
  wpOps_cons_storeExcl_full_erased wpOps_nil_erased wpOps_skipPure_direct
  wpTerm_br_erased wpTerm_condBr_erased wpTerm_ret_erased
)
open GeneratedLean.VDec.CliV5PhLdadd4RelDecomp (cliPhLdadd4Rel_hints cliPhLdadd4Rel_l1)
open GeneratedLean.VDec.CliV5PhSwp1RelaxDecomp (cliPhSwp1Relax_hints cliPhSwp1Relax_l1)
open GeneratedLean.VDec.CliV5PhCas1RelaxDecomp (cliPhCas1Relax_hints cliPhCas1Relax_l1)

/-! ## 1. Additional Placement Equalities & Carved Static Context -/

/-- TLS symbol names relaxed to Local Exec (`tprel`) in `libsignal-cli.elf`. -/
abbrev tlsLocalPanicCountSym : String :=
  "_RNvNCNKNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17LOCAL_PANIC_COUNT0s_023___RUST_STD_INTERNAL_VAL"

abbrev tlsCurrentThreadSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std6thread7current7CURRENT"

abbrev isZeroSlowPathSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_path"

/-- Placement equalities for carved `Runtime` / `MuslRust` / `RustStd` atoms and `PT_TLS` offsets
used by `std::panicking::panic_with_hook` (all fields discharged by `decide` on `libsignalCliBinPl`). -/
structure PanicHookExtraPlacement (pl : LinkPlacement) : Prop where
  sym_tls_local_panic_count : pl.symAddr tlsLocalPanicCountSym = 0x40#64 := by decide
  sym_tls_current : pl.symAddr tlsCurrentThreadSym = 0x50#64 := by decide
  sym_syscall : pl.symAddr "syscall" = pl.atomAddr syscallAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_lse : pl.symAddr "__aarch64_have_lse_atomics" =
    pl.atomAddr aarch64_have_lse_atomicsAtom.id := by decide
  sym_cas4_acq : pl.symAddr "__aarch64_cas4_acq" =
    pl.atomAddr aarch64_cas4_acqAtom.id := by decide
  sym_swp4_rel : pl.symAddr "__aarch64_swp4_rel" =
    pl.atomAddr aarch64_swp4_relAtom.id := by decide
  sym_fmt_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
    pl.atomAddr LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id := by decide
  sym_fmt_write_str : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str" =
    pl.atomAddr LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id := by decide
  sym_str_display : pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt" =
    pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id := by decide
  sym_u32_display : pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" =
    pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id := by decide
  alias_stderr_write_all :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id =
    pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id := by decide
  alias_stderr_write_fmt :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id =
    pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id := by decide
  alias_drop_io_result :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id =
    pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id := by decide
  alias_do_reserve :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id =
    pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id := by decide
  alias_lanon_381 :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id =
    pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id := by decide
  alias_lanon_203 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
    pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id := by decide
  alias_str_any_type_id :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id =
    pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id := by decide
  alias_lanon_567 :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id =
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id := by decide
  broken_pipe_align8 :
    (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id).toNat % 8 = 0 := by decide
  broken_pipe_bound :
    (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id).toNat + 124 ≤ 2 ^ 64 := by decide
  lanon_221_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id ≠ 0#64 := by decide
  lanon_228_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id ≠ 0#64 := by decide
  lanon_124_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom.id ≠ 0#64 := by decide
  lanon_125_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom.id ≠ 0#64 := by decide
  str_off271_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.str1_1_off271Atom.id ≠ 0#64 := by decide

/-- Persistent carved `Runtime` and `MuslRust` atoms referenced by `panic_with_hook` / `panic_fmt`. -/
@[expose] def PanicHookExtraCtx (pl : LinkPlacement) : SepProp :=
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
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  CodeAtomLoaded syscallAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded memcpyAtom pl

instance instSepPersistentPanicHookExtraCtx (pl : LinkPlacement) :
    SepPersistent (PanicHookExtraCtx pl) := by
  unfold PanicHookExtraCtx; infer_instance

/-! ## 2. General `.data.rel.ro` Slot Extraction & Uninitialized Materialization -/

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len →
      Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem dataAtomRealizesBytes_abs64_slot {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {rTarget : RelocSite}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true)
    (hrel_at : relocSiteAt atom.relocs off = some rTarget)
    (hkind : rTarget.kind = .abs64) :
    ∀ (fuel cur : Nat),
      atom.size ≤ cur + fuel → cur ≤ off → off < atom.size →
      dataAtomRealizesBytes atom pl (pl.atomAddr atom.id) fuel cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      (slice.drop off).take 8 = leBytes64 (pl.resolveTarget rTarget.target rTarget.addend)
  | 0, _, hfuel, hle, hlt, _ => by omega
  | fuel + 1, cur, hfuel, hle, hlt, hloop => by
    unfold dataAtomRealizesBytes at hloop
    have hnge : ¬(cur ≥ atom.size) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    by_cases heq : cur = off
    · subst heq
      rw [hrel_at] at hloop; dsimp only at hloop
      rw [hkind] at hloop; dsimp only at hloop
      simp only [Bool.and_eq_true, beq_iff_eq] at hloop
      exact hloop.1.2
    · cases hrel : relocSiteAt atom.relocs cur with
      | none =>
        rw [hrel] at hloop; dsimp only at hloop
        rw [← List.drop_add_one_eq_tail_drop, ← List.drop_add_one_eq_tail_drop,
          Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_slot hall hdisj hrel_at hkind fuel (cur + 1)
          (by omega) (by omega) hlt hloop.2
      | some r =>
        rw [hrel] at hloop; dsimp only at hloop
        have hmem : r ∈ atom.relocs ∧ r.offset = cur := by
          unfold relocSiteAt at hrel
          exact ⟨List.mem_of_find?_eq_some hrel,
            beq_iff_eq.mp (List.find?_some (p := fun (x : RelocSite) => x.offset == cur) hrel)⟩
        have hk : r.kind = .abs64 := beq_iff_eq.mp (List.all_eq_true.mp hall r hmem.1)
        have hd : off ≤ r.offset ∨ r.offset + 8 ≤ off :=
          of_decide_eq_true (List.all_eq_true.mp hdisj r hmem.1)
        rw [hk] at hloop; dsimp only at hloop
        rw [List.drop_drop, List.drop_drop, Bool.and_eq_true, Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_slot hall hdisj hrel_at hkind fuel (cur + 8)
          (by omega) (by omega) hlt hloop.2

/-- Extract a `.data.rel.ro` `.abs64` slot `ptsToU64 (base + off) .discarded (pl.targetBase tgt)`
for any `TargetRef` (`.atom` or `.sym`). -/
theorem roDataAtomLoaded_abs64_target_slot {atom : ObjDataAtom} {pl : LinkPlacement}
    {off : Nat} {tgt : TargetRef}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true := by decide)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := tgt, addend := 0 } := by decide)
    (hoff8 : off + 8 ≤ atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (pl.targetBase tgt) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have htake := dataAtomRealizesBytes_abs64_slot hall hdisj hrel rfl
    atom.size 0 (by omega) (by omega) (by omega)
    (by simpa only [List.drop_zero] using hreal.2.2.2)
  rw [LinkPlacement.resolveTarget_zero] at htake
  rw [← htake]
  exact ptsTo_discarded_subslice (by omega) (by omega)

/-! ## 3. Out-of-Line Atomics in `PanicHookAtoms` (`ldadd4_rel`, `swp1_relax`, `cas1_relax`) -/

private def ldaddExtraSaved : List Arm64Loc :=
  [.x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 7, .x 8, .x 9, .x 10, .x 11, .x 12, .x 13, .x 14, .x 18]

private def atomicExtraSaved : List Arm64Loc :=
  [.x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 7, .x 8, .x 9, .x 10, .x 11, .x 12, .x 13, .x 14, .x 15, .x 18]

private def extendHints (extra : List Arm64Loc) (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with blocks := h.blocks.map fun b =>
      { b with saved := extra.map (fun l => (l, .inReg)) ++ b.saved } }

private def ldaddCc : CallConv Arm64Loc :=
  mkArm64CallConv [.x0, .x1] [.x0] (ldaddExtraSaved ++ Arm64Loc.aapcs64Preserved)

private def swpCc : CallConv Arm64Loc :=
  mkArm64CallConv [.x0, .x1] [.x0] (atomicExtraSaved ++ Arm64Loc.aapcs64Preserved)

private def casCc : CallConv Arm64Loc :=
  mkArm64CallConv [.x0, .x1, .x2] [.x0] (atomicExtraSaved ++ Arm64Loc.aapcs64Preserved)

private theorem gpr_eq_of_ccPres {cc : CallConv Arm64Loc} {rb rb' : MachineRegs} (i : Fin 31)
    (h : CallConvPreserved cc rb rb') (hm : Arm64Loc.x i ∈ cc.preservedLocs) :
    rb'.readGpr (BitVec.ofNat 5 i.val) = rb.readGpr (BitVec.ofNat 5 i.val) := by
  have := h (.x i) hm
  simpa [Arm64Loc.readMachineRegs] using this

private theorem ccPres_ldadd {rb rb' : MachineRegs} (h : CallConvPreserved ldaddCc rb rb') :
    CalleeSavedPreserved rb rb' ∧ OutlineLdaddPreserved rb rb' := by
  refine ⟨calleeSavedPreserved_of_aapcs64Preserved (fun l hl => List.mem_append_right _ hl) h, ?_⟩
  have hm : ∀ l ∈ ldaddExtraSaved, l ∈ ldaddCc.preservedLocs := fun l hl => List.mem_append_left _ hl
  exact ⟨gpr_eq_of_ccPres 1 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 2 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 3 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 4 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 5 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 6 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 7 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 8 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 9 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 10 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 11 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 12 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 13 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 14 h (hm _ (by simp [ldaddExtraSaved])),
    gpr_eq_of_ccPres 18 h (hm _ (by simp [ldaddExtraSaved]))⟩

private theorem ccPres_atomic {args : List Arm64Loc} {rb rb' : MachineRegs}
    (h : CallConvPreserved (mkArm64CallConv args [.x0] (atomicExtraSaved ++ Arm64Loc.aapcs64Preserved)) rb rb') :
    CalleeSavedPreserved rb rb' ∧ OutlineAtomicPreserved rb rb' := by
  refine ⟨calleeSavedPreserved_of_aapcs64Preserved (fun l hl => List.mem_append_right _ hl) h, ?_⟩
  have hm : ∀ l ∈ atomicExtraSaved, l ∈ (mkArm64CallConv args [.x0] (atomicExtraSaved ++ Arm64Loc.aapcs64Preserved)).preservedLocs :=
    fun l hl => List.mem_append_left _ hl
  exact ⟨gpr_eq_of_ccPres 1 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 2 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 3 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 4 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 5 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 6 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 7 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 8 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 9 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 10 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 11 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 12 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 13 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 14 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 15 h (hm _ (by simp [atomicExtraSaved])),
    gpr_eq_of_ccPres 18 h (hm _ (by simp [atomicExtraSaved]))⟩

private theorem bv_page_add_off (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a :=
  AtomSep.Pure.pageOf_add_lo12Of a

private theorem bv_and3_eq_zero_of_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a &&& 3#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem abiCallOk_of_ccLower_exclFuel
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {fn : V4Fn}
    {abiSpec : AbiSpec} {Pres : MachineRegs → MachineRegs → Prop}
    {post : MachineRegs → List Val → SepProp}
    (hAlloc : fn.allocas = [])
    (hLower : Arm64CcLowerSoundTermNoTpidr onExit entry ctx envCtx cc 0 fn)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreserved rb rb' ∧ Pres rb rb')
    (hPost : ∀ rb rb', Pres rb rb' → post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hWp : ∀ (fuel : Nat) (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      (exclFuel fuel ∗ abiSpec.pre rb) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> post rb rets)
          (fun rets => |==> post rb rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp _hcap
  refine Reaches.intro_exclFuel fun fuel => ?_
  obtain ⟨ab, hReach⟩ := hLower rb cap (post rb) (post rb) hsp (Nat.zero_le _)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (exclFuel fuel ∗ abiSpec.pre rb))
      (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [hAlloc]
    have hall : allocaRes [] ab = emp := rfl
    rw [hall]
    have hpostEq : (fun rets => |==> (emp ∗ post rb rets)) = (fun rets => |==> post rb rets) := by
      funext rets; rw [emp_sepConj]
    rw [hpostEq]
    exact Entails.trans (by sep_perm : ((exclFuel fuel ∗ abiSpec.pre rb) ∗ emp) ⊢ (exclFuel fuel ∗ abiSpec.pre rb))
      (hWp fuel rb ab)
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCcPres => ?_
    have ⟨hCs, hP⟩ := hPres rb rb' hCcPres
    refine pure_sepConj_intro_left hCs ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hP) (hPost rb rb' hP)))

/-- Contract for `__aarch64_ldadd4_rel(val : w0, ptr : x1)`: atomically adds `w0` to 32-bit `[x1]`
and returns the zero-extended previous 32-bit value in `x0`. -/
@[expose] def aarch64Ldadd4Spec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 rb.x1 .full (old0 + rb.x0.truncate 32)

#derive_abi_frames aarch64Ldadd4Spec

private theorem ldadd4_chk :
    checkArm64Atom aarch64_ldadd4_relAtom
      (arm64CallConvTableOf [(0, ldaddCc)])
      (extendHints ldaddExtraSaved cliPhLdadd4Rel_hints)
      cliPhLdadd4Rel_l1 = true := by decide +kernel

private theorem lse_ne_zero_32 {b : BitVec 8} (h : b ≠ 0#8) :
    (b.zeroExtend 64).truncate 32 ≠ 0#32 := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat heq; simp at this ⊢; have := b.isLt; omega

private theorem lse_eq_zero_32 {b : BitVec 8} (h : b = 0#8) :
    (b.zeroExtend 64).truncate 32 = 0#32 := by
  subst h; decide

private theorem zext32_trunc32_add_eq (old0 : BitVec 32) (x0 : BitVec 64) :
    old0 + ((x0.truncate 32).zeroExtend 64).truncate 32 = old0 + x0.truncate 32 := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem zext32_trunc8_eq (x0 : BitVec 64) :
    ((x0.truncate 32).zeroExtend 64).truncate 8 = x0.truncate 8 := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem trunc32_and_ff_eq (x0 : BitVec 64) :
    ((x0.truncate 32 &&& 255#32).zeroExtend 64) = (x0.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq; simp
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem zext64_trunc32_eq (a : BitVec 32) :
    (a.zeroExtend 64).truncate 32 = a := by
  apply BitVec.eq_of_toNat_eq; simp

local syntax "step_pures" : tactic
local macro_rules
  | `(tactic| step_pures) =>
    `(tactic| (
      refine wpOps_skipPure_direct rfl ?_
      simp only [evalPureOps, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList,
        ProofLib.V4.envGet, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred,
        ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64, ProofLib.V4.Val.asBool,
        ProofLib.V4.Val.decodeLE, ProofLib.V4.Val.encodeLE,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ↓reduceDIte, ↓reduceIte, bv64_ofInt_zero, BitVec.add_zero,
        BitVec.zero_or, bv_page_add_off, zext64_trunc32_eq, AtomSep.word32OfBytesLE_leBytes32]))

theorem aarch64_ldadd4_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32)
    (hsym : pl.symAddr "__aarch64_ldadd4_rel" = pl.atomAddr aarch64_ldadd4_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel")
      (CodeAtomLoaded aarch64_ldadd4_relAtom pl)
      (aarch64Ldadd4Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  let envCtx := Arm64EnvCtx.empty (fun _ => lseAddr) (arm64CallConvTableOf [(0, ldaddCc)])
  have hLower := arm64AtomBridge_ccLowerSoundTermNoTpidr onExit aarch64_ldadd4_relAtom pl
    (CodeAtomLoaded aarch64_ldadd4_relAtom pl) (arm64CallConvTableOf [(0, ldaddCc)]) ldaddCc
    (extendHints ldaddExtraSaved cliPhLdadd4Rel_hints) cliPhLdadd4Rel_l1 envCtx
    rfl (by decide +kernel) Entails.rfl ldadd4_chk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun desc hd => by
      simp only [extendHints, cliPhLdadd4Rel_hints, List.mem_singleton] at hd; subst hd
      simp [envCtx, Arm64EnvCtx.empty, lseAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase])
  refine abiCallOk_of_ccLower_exclFuel (fn := cliPhLdadd4Rel_l1)
    (post := fun rb rets =>
      ⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x1 .full (old0 + rb.x0.truncate 32))
    rfl hLower (fun _ _ => ccPres_ldadd)
    (fun rb rb' hOa => by
      dsimp only [aarch64Ldadd4Spec, readCallConvRets, ldaddCc, mkArm64CallConv,
        Arm64Loc.readMachineRegs, List.map]
      refine pure_sepConj_elim_left fun hEq => ?_
      have hx0 : rb'.x0 = old0.zeroExtend 64 := by
        have := congrArg List.head? hEq
        simpa [MachineRegs.readGpr] using this
      exact pure_sepConj_intro_left ⟨hx0, hOa⟩ Entails.rfl) ?_
  intro fuel rb ab
  dsimp only [aarch64Ldadd4Spec, readCallConvArgs, ldaddCc, mkArm64CallConv,
    Arm64Loc.readMachineRegs, List.map]
  change (exclFuel fuel ∗ ⌜rb.x1.toNat % 4 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x1 .full old0) ⊢
    wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cliPhLdadd4Rel_l1 ab _ _ _ [.int .w64 rb.x0, .int .w64 rb.x1]
  refine Entails.trans (Q := ⌜rb.x1.toNat % 4 = 0⌝ ∗
    (exclFuel fuel ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x1 .full old0))
    (by sep_perm) (pure_sepConj_elim_left fun halign => ?_)
  dsimp only [wpFnTerm]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  step_pures
  refine Entails.trans (by sep_perm : (exclFuel fuel ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x1 .full old0) ⊢
    ptsTo lseAddr dqLse [lseFlag] ∗ (exclFuel fuel ∗ ptsToU32 rb.x1 .full old0)) ?_
  refine wpOps_cons_load_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.as64, envCtx, Arm64EnvCtx.empty]) rfl ?_
  step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
  by_cases hlse : lseFlag = 0#8
  · simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, lse_eq_zero_32 hlse, beq_self_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    step_pures; apply wpOps_nil_erased; apply wpTerm_br_erased
    simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map_cons, List.map_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hloop : ∀ k : Nat,
        ((exclFuel k ∗ ptsToU32 rb.x1 .full old0) ∗ ptsTo lseAddr dqLse [lseFlag]) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cliPhLdadd4Rel_l1 ab
            (fun rets => |==> (⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
              ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x1 .full (old0 + rb.x0.truncate 32)))
            (fun rets => |==> (⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
              ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x1 .full (old0 + rb.x0.truncate 32)))
            (fun out _ => onExit out) 3 [.int .w64 rb.x1, .int .w64 ((rb.x0.truncate 32).zeroExtend 64)] := by
      intro k; induction k with
      | zero =>
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        step_pures
        refine wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
          (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, bv_and3_eq_zero_of_mod4 halign]) ?_
        refine Entails.trans (by dsimp only [ptsToU32]; sep_perm : _ ⊢ ptsTo rb.x1 .full (leBytes32 old0) ∗ (exclFuel 0 ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
        refine wpOps_cons_loadAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
        step_pures
        refine wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
          (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, bv_and3_eq_zero_of_mod4 halign]) ?_
        step_pures
        refine Entails.trans (by rw [arm64V4Arch_exclFuel]; sep_perm : _ ⊢ arm64V4Arch.exclFuel 0 ∗ ptsTo rb.x1 .full (leBytes32 old0) ∗ ptsTo lseAddr dqLse [lseFlag]) ?_
        refine wpOps_cons_storeExcl_full_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_ (fun hpos => by omega)
        step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
        simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.map_cons, List.map_nil]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        apply wpOps_nil_erased; apply wpTerm_ret_erased
        refine Entails.trans ?_ (bupd_intro _)
        refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
        exact Entails.rfl
      | succ k ih =>
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        step_pures
        refine wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
          (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, bv_and3_eq_zero_of_mod4 halign]) ?_
        refine Entails.trans (by dsimp only [ptsToU32]; sep_perm : _ ⊢ ptsTo rb.x1 .full (leBytes32 old0) ∗ (exclFuel (k + 1) ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
        refine wpOps_cons_loadAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
        step_pures
        refine wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
          (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, bv_and3_eq_zero_of_mod4 halign]) ?_
        step_pures
        refine Entails.trans (by rw [arm64V4Arch_exclFuel]; sep_perm : _ ⊢ arm64V4Arch.exclFuel (k + 1) ∗ ptsTo rb.x1 .full (leBytes32 old0) ∗ ptsTo lseAddr dqLse [lseFlag]) ?_
        refine wpOps_cons_storeExcl_full_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_ (fun _ => ?_)
        · step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          apply wpOps_nil_erased; apply wpTerm_ret_erased
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
          exact Entails.rfl
        · step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil, Nat.add_sub_cancel, arm64V4Arch_exclFuel]
          exact Entails.trans (by dsimp only [ptsToU32]; sep_perm) ih
    exact hloop fuel
  · simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, beq_false_of_ne (lse_ne_zero_32 hlse), Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    step_pures
    refine wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
      (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, bv_and3_eq_zero_of_mod4 halign]) ?_
    step_pures
    refine Entails.trans (by dsimp only [ptsToU32]; sep_perm : _ ⊢ ptsTo rb.x1 .full (leBytes32 old0) ∗ (exclFuel fuel ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
    refine wpOps_cons_rmwAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    step_pures; apply wpOps_nil_erased; apply wpTerm_ret_erased
    refine Entails.trans ?_ (bupd_intro _)
    refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
    simp only [ProofLib.V4.evalRmwVal, 
      
      ]
    dsimp only [ptsToU8, ptsToU32]; sep_cancel

/-- Contract for `__aarch64_swp1_relax(val : w0, ptr : x1)`: atomically swaps byte `[x1]` with
`w0.truncate 8` and returns `old0.zeroExtend 64` in `x0`. -/
@[expose] def aarch64Swp1Spec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag old0 : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU8 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU8 rb.x1 .full (rb.x0.truncate 8)

#derive_abi_frames aarch64Swp1Spec

private theorem swp1_chk :
    checkArm64Atom aarch64_swp1_relaxAtom
      (arm64CallConvTableOf [(0, swpCc)])
      (extendHints atomicExtraSaved cliPhSwp1Relax_hints)
      cliPhSwp1Relax_l1 = true := by decide +kernel

theorem aarch64_swp1_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8)
    (hsym : pl.symAddr "__aarch64_swp1_relax" = pl.atomAddr aarch64_swp1_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_swp1_relax")
      (CodeAtomLoaded aarch64_swp1_relaxAtom pl)
      (aarch64Swp1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  let envCtx := Arm64EnvCtx.empty (fun _ => lseAddr) (arm64CallConvTableOf [(0, swpCc)])
  have hLower := arm64AtomBridge_ccLowerSoundTermNoTpidr onExit aarch64_swp1_relaxAtom pl
    (CodeAtomLoaded aarch64_swp1_relaxAtom pl) (arm64CallConvTableOf [(0, swpCc)]) swpCc
    (extendHints atomicExtraSaved cliPhSwp1Relax_hints) cliPhSwp1Relax_l1 envCtx
    rfl (by decide +kernel) Entails.rfl swp1_chk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun desc hd => by
      simp only [extendHints, cliPhSwp1Relax_hints, List.mem_singleton] at hd; subst hd
      simp [envCtx, Arm64EnvCtx.empty, lseAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase])
  refine abiCallOk_of_ccLower_exclFuel (fn := cliPhSwp1Relax_l1)
    (post := fun rb rets =>
      ⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 rb.x1 .full (rb.x0.truncate 8))
    rfl hLower (fun _ _ => ccPres_atomic)
    (fun rb rb' hOa => by
      dsimp only [aarch64Swp1Spec, readCallConvRets, swpCc, mkArm64CallConv,
        Arm64Loc.readMachineRegs, List.map]
      refine pure_sepConj_elim_left fun hEq => ?_
      have hx0 : rb'.x0 = old0.zeroExtend 64 := by
        have := congrArg List.head? hEq
        simpa [MachineRegs.readGpr] using this
      exact pure_sepConj_intro_left ⟨hx0, hOa⟩ Entails.rfl) ?_
  intro fuel rb ab
  dsimp only [aarch64Swp1Spec, readCallConvArgs, swpCc, mkArm64CallConv,
    Arm64Loc.readMachineRegs, List.map, wpFnTerm]
  change (exclFuel fuel ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 rb.x1 .full old0) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cliPhSwp1Relax_l1 ab _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  step_pures
  refine Entails.trans (by sep_perm : (exclFuel fuel ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 rb.x1 .full old0) ⊢
    ptsTo lseAddr dqLse [lseFlag] ∗ (exclFuel fuel ∗ ptsToU8 rb.x1 .full old0)) ?_
  refine wpOps_cons_load_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.as64, envCtx, Arm64EnvCtx.empty]) rfl ?_
  step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
  by_cases hlse : lseFlag = 0#8
  · simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, lse_eq_zero_32 hlse, beq_self_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    step_pures; apply wpOps_nil_erased; apply wpTerm_br_erased
    simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map_cons, List.map_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hloop : ∀ k : Nat,
        ((exclFuel k ∗ ptsToU8 rb.x1 .full old0) ∗ ptsTo lseAddr dqLse [lseFlag]) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cliPhSwp1Relax_l1 ab
            (fun rets => |==> (⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
              ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 rb.x1 .full (rb.x0.truncate 8)))
            (fun rets => |==> (⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
              ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 rb.x1 .full (rb.x0.truncate 8)))
            (fun out _ => onExit out) 3 [.int .w64 rb.x1, .int .w64 ((rb.x0.truncate 32).zeroExtend 64)] := by
      intro k; induction k with
      | zero =>
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        refine Entails.trans (by dsimp only [ptsToU8]; sep_perm : _ ⊢ ptsTo rb.x1 .full [old0] ∗ (exclFuel 0 ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
        refine wpOps_cons_loadAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
        step_pures
        refine Entails.trans (by rw [arm64V4Arch_exclFuel]; sep_perm : _ ⊢ arm64V4Arch.exclFuel 0 ∗ ptsTo rb.x1 .full [old0] ∗ ptsTo lseAddr dqLse [lseFlag]) ?_
        refine wpOps_cons_storeExcl_full_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_ (fun hpos => by omega)
        step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
        simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.map_cons, List.map_nil]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        apply wpOps_nil_erased; apply wpTerm_ret_erased
        refine Entails.trans ?_ (bupd_intro _)
        refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
        simp only [
          zext32_trunc8_eq]
        exact Entails.rfl
      | succ k ih =>
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        refine Entails.trans (by dsimp only [ptsToU8]; sep_perm : _ ⊢ ptsTo rb.x1 .full [old0] ∗ (exclFuel (k + 1) ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
        refine wpOps_cons_loadAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
        step_pures
        refine Entails.trans (by rw [arm64V4Arch_exclFuel]; sep_perm : _ ⊢ arm64V4Arch.exclFuel (k + 1) ∗ ptsTo rb.x1 .full [old0] ∗ ptsTo lseAddr dqLse [lseFlag]) ?_
        refine wpOps_cons_storeExcl_full_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_ (fun _ => ?_)
        · step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          apply wpOps_nil_erased; apply wpTerm_ret_erased
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
          simp only [
            zext32_trunc8_eq]
          exact Entails.rfl
        · step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil, Nat.add_sub_cancel, arm64V4Arch_exclFuel]
          exact Entails.trans (by dsimp only [ptsToU8]; sep_perm) ih
    exact hloop fuel
  · simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, beq_false_of_ne (lse_ne_zero_32 hlse), Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    step_pures
    refine Entails.trans (by dsimp only [ptsToU8]; sep_perm : _ ⊢ ptsTo rb.x1 .full [old0] ∗ (exclFuel fuel ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
    refine wpOps_cons_rmwAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    step_pures; apply wpOps_nil_erased; apply wpTerm_ret_erased
    refine Entails.trans ?_ (bupd_intro _)
    refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
    simp only [ProofLib.V4.evalRmwVal, 
      
      ]
    dsimp only [ptsToU8]; sep_cancel

/-- Contract for `__aarch64_cas1_relax(expected : w0, desired : w1, ptr : x2)`: atomically compares
byte `[x2]` against `w0.truncate 8`, storing `w1.truncate 8` if equal, returning `old0.zeroExtend 64`. -/
@[expose] def aarch64Cas1Spec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag old0 : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU8 rb.x2 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU8 rb.x2 .full (if old0 == rb.x0.truncate 8 then rb.x1.truncate 8 else old0)

#derive_abi_frames aarch64Cas1Spec

private theorem cas1_chk :
    checkArm64Atom aarch64_cas1_relaxAtom
      (arm64CallConvTableOf [(0, casCc)])
      (extendHints atomicExtraSaved cliPhCas1Relax_hints)
      cliPhCas1Relax_l1 = true := by decide +kernel

theorem aarch64_cas1_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8)
    (hsym : pl.symAddr "__aarch64_cas1_relax" = pl.atomAddr aarch64_cas1_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas1_relax")
      (CodeAtomLoaded aarch64_cas1_relaxAtom pl)
      (aarch64Cas1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  let envCtx := Arm64EnvCtx.empty (fun _ => lseAddr) (arm64CallConvTableOf [(0, casCc)])
  have hLower := arm64AtomBridge_ccLowerSoundTermNoTpidr onExit aarch64_cas1_relaxAtom pl
    (CodeAtomLoaded aarch64_cas1_relaxAtom pl) (arm64CallConvTableOf [(0, casCc)]) casCc
    (extendHints atomicExtraSaved cliPhCas1Relax_hints) cliPhCas1Relax_l1 envCtx
    rfl (by decide +kernel) Entails.rfl cas1_chk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun desc hd => by
      simp only [extendHints, cliPhCas1Relax_hints, List.mem_singleton] at hd; subst hd
      simp [envCtx, Arm64EnvCtx.empty, lseAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase])
  refine abiCallOk_of_ccLower_exclFuel (fn := cliPhCas1Relax_l1)
    (post := fun rb rets =>
      ⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU8 rb.x2 .full (if old0 == rb.x0.truncate 8 then rb.x1.truncate 8 else old0))
    rfl hLower (fun _ _ => ccPres_atomic)
    (fun rb rb' hOa => by
      dsimp only [aarch64Cas1Spec, readCallConvRets, casCc, mkArm64CallConv,
        Arm64Loc.readMachineRegs, List.map]
      refine pure_sepConj_elim_left fun hEq => ?_
      have hx0 : rb'.x0 = old0.zeroExtend 64 := by
        have := congrArg List.head? hEq
        simpa [MachineRegs.readGpr] using this
      exact pure_sepConj_intro_left ⟨hx0, hOa⟩ Entails.rfl) ?_
  intro fuel rb ab
  dsimp only [aarch64Cas1Spec, readCallConvArgs, casCc, mkArm64CallConv,
    Arm64Loc.readMachineRegs, List.map, wpFnTerm]
  change (exclFuel fuel ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 rb.x2 .full old0) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cliPhCas1Relax_l1 ab _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  step_pures
  refine Entails.trans (by sep_perm : (exclFuel fuel ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 rb.x2 .full old0) ⊢
    ptsTo lseAddr dqLse [lseFlag] ∗ (exclFuel fuel ∗ ptsToU8 rb.x2 .full old0)) ?_
  refine wpOps_cons_load_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.as64, envCtx, Arm64EnvCtx.empty]) rfl ?_
  step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
  by_cases hlse : lseFlag = 0#8
  · simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, lse_eq_zero_32 hlse, beq_self_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    step_pures; apply wpOps_nil_erased; apply wpTerm_br_erased
    simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map_cons, List.map_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, trunc32_and_ff_eq]
    have hloop : ∀ k : Nat,
        ((exclFuel k ∗ ptsToU8 rb.x2 .full old0) ∗ ptsTo lseAddr dqLse [lseFlag]) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cliPhCas1Relax_l1 ab
            (fun rets => |==> (⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
              ptsToU8 lseAddr dqLse lseFlag ∗
              ptsToU8 rb.x2 .full (if old0 == rb.x0.truncate 8 then rb.x1.truncate 8 else old0)))
            (fun rets => |==> (⌜rets = [.int .w64 (old0.zeroExtend 64)]⌝ ∗
              ptsToU8 lseAddr dqLse lseFlag ∗
              ptsToU8 rb.x2 .full (if old0 == rb.x0.truncate 8 then rb.x1.truncate 8 else old0)))
            (fun out _ => onExit out) 3
            [.int .w64 rb.x1, .int .w64 rb.x2, .int .w64 ((rb.x0.truncate 8).zeroExtend 64)] := by
      intro k; induction k with
      | zero =>
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        refine Entails.trans (by dsimp only [ptsToU8]; sep_perm : _ ⊢ ptsTo rb.x2 .full [old0] ∗ (exclFuel 0 ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
        refine wpOps_cons_loadAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
        step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
        by_cases heq : old0 = rb.x0.truncate 8
        · have hsub : (old0.zeroExtend 64).truncate 32 - ((rb.x0.truncate 8).zeroExtend 64).truncate 32 = 0#32 := by
            rw [heq]; exact BitVec.sub_self _
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil, ProofLib.V4.W.bits, hsub, beq_self_eq_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          step_pures
          refine Entails.trans (by rw [arm64V4Arch_exclFuel]; sep_perm : _ ⊢ arm64V4Arch.exclFuel 0 ∗ ptsTo rb.x2 .full [old0] ∗ ptsTo lseAddr dqLse [lseFlag]) ?_
          refine wpOps_cons_storeExcl_full_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_ (fun hpos => by omega)
          step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          apply wpOps_nil_erased; apply wpTerm_ret_erased
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
          simp only [heq, beq_self_eq_true, ↓reduceIte]
          exact Entails.rfl
        · have hsub : (old0.zeroExtend 64).truncate 32 - ((rb.x0.truncate 8).zeroExtend 64).truncate 32 ≠ 0#32 := by
            intro h; apply heq; apply BitVec.eq_of_toNat_eq
            have heq32 : (old0.zeroExtend 64).truncate 32 = ((rb.x0.truncate 8).zeroExtend 64).truncate 32 := by bv_omega
            have := congrArg BitVec.toNat heq32; simp at this ⊢; have := old0.isLt; omega
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil, ProofLib.V4.W.bits, beq_false_of_ne hsub, Bool.not_false, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          apply wpOps_nil_erased; apply wpTerm_ret_erased
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
          rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [ptsToU8]; sep_cancel
      | succ k ih =>
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        refine Entails.trans (by dsimp only [ptsToU8]; sep_perm : _ ⊢ ptsTo rb.x2 .full [old0] ∗ (exclFuel (k + 1) ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
        refine wpOps_cons_loadAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
        step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
        by_cases heq : old0 = rb.x0.truncate 8
        · have hsub : (old0.zeroExtend 64).truncate 32 - ((rb.x0.truncate 8).zeroExtend 64).truncate 32 = 0#32 := by
            rw [heq]; exact BitVec.sub_self _
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil, ProofLib.V4.W.bits, hsub, beq_self_eq_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          step_pures
          refine Entails.trans (by rw [arm64V4Arch_exclFuel]; sep_perm : _ ⊢ arm64V4Arch.exclFuel (k + 1) ∗ ptsTo rb.x2 .full [old0] ∗ ptsTo lseAddr dqLse [lseFlag]) ?_
          refine wpOps_cons_storeExcl_full_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_ (fun _ => ?_)
          · step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
            simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              List.map_cons, List.map_nil]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
            apply wpOps_nil_erased; apply wpTerm_ret_erased
            refine Entails.trans ?_ (bupd_intro _)
            refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
            simp only [heq, beq_self_eq_true, ↓reduceIte]
            exact Entails.rfl
          · step_pures; apply wpOps_nil_erased; apply wpTerm_condBr_erased
            simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              List.map_cons, List.map_nil, Nat.add_sub_cancel, arm64V4Arch_exclFuel]
            exact Entails.trans (by dsimp only [ptsToU8]; sep_perm) ih
        · have hsub : (old0.zeroExtend 64).truncate 32 - ((rb.x0.truncate 8).zeroExtend 64).truncate 32 ≠ 0#32 := by
            intro h; apply heq; apply BitVec.eq_of_toNat_eq
            have heq32 : (old0.zeroExtend 64).truncate 32 = ((rb.x0.truncate 8).zeroExtend 64).truncate 32 := by bv_omega
            have := congrArg BitVec.toNat heq32; simp at this ⊢; have := old0.isLt; omega
          simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map_cons, List.map_nil, ProofLib.V4.W.bits, beq_false_of_ne hsub, Bool.not_false, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          apply wpOps_nil_erased; apply wpTerm_ret_erased
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
          rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [ptsToU8]; sep_cancel
    exact hloop fuel
  · simp only [ProofLib.V4.envGet, ProofLib.V4.envGetList, ProofLib.V4.Val.asBool,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, beq_false_of_ne (lse_ne_zero_32 hlse), Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    step_pures
    refine Entails.trans (by dsimp only [ptsToU8]; sep_perm : _ ⊢ ptsTo rb.x2 .full [old0] ∗ (exclFuel fuel ∗ ptsTo lseAddr dqLse [lseFlag])) ?_
    refine wpOps_cons_casAtm_erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    step_pures; apply wpOps_nil_erased; apply wpTerm_ret_erased
    refine Entails.trans ?_ (bupd_intro _)
    refine pure_sepConj_intro_left (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
    by_cases h : old0 = rb.x0.truncate 8
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; dsimp only [ptsToU8]; sep_cancel
    · have hneVal : ¬ (Val.int .w8 old0 = Val.int .w8 (rb.x0.truncate 8)) := by
        intro hv; exact h (by simpa using hv)
      simp only [ProofLib.V4.W.bits, beq_false_of_ne h, decide_eq_true_eq, hneVal, Bool.false_eq_true, ↓reduceIte]
      dsimp only [ptsToU8]; sep_cancel

end LibsignalBinary.Proofs.Cli.LinkPanicHookBase
