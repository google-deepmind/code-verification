/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Runtime.Spec

/-!
# Shared Placement & Out-of-Line Atomics (`Cli.LinkPanicHookBase`)

Foundation module for the `std::panicking::panic_with_hook` machine-code `SIGABRT` proof in
[LibsignalBinary](../../../README.md):
1. `PanicHookExtraPlacement` & `PanicHookExtraCtx` for carved `Runtime` / `MuslRust` atoms,
2. `.rodata` / `.data.rel.ro` `.abs64` slot extraction (`roDataAtomLoaded_abs64_target_slot`) and
   `reaches_mat_uninit`,
3. Out-of-line `compiler_builtins` atomics in `PanicHookAtoms` (`__aarch64_ldadd4_rel`,
   `__aarch64_swp1_relax`, `__aarch64_cas1_relax`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow exclFuel
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_mono_right sepExists_elim sepExists_mono subPState
)
open Carbon.ObjLink (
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

@[local simp] theorem aarch64Ldadd4Spec_frameX16 (l : BitVec 64) (d : Dfrac) (f : BitVec 8) (o : BitVec 32) :
    (aarch64Ldadd4Spec l d f o).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem aarch64Ldadd4Spec_frameX30 (l : BitVec 64) (d : Dfrac) (f : BitVec 8) (o : BitVec 32) :
    (aarch64Ldadd4Spec l d f o).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem ldadd4_rel_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 addend : BitVec 32) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1.toNat % 4 = 0 →
      rb.x16.truncate 32 = addend →
      Reaches onExit (pl.atomAddr aarch64_ldadd4_relAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗
          regsOwn rb ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes32 old0) ∗ exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineLdaddPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full (leBytes32 (old0 + addend)))) := by
  intro k; induction k with
  | zero =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr hk
    · rw [hx16]; sym_steps; sym_ret; exact OutlineLdaddPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb halign hx16
    sym_steps 2
    sym_stxr _hk
    · rw [hx16]; sym_steps; sym_ret; exact OutlineLdaddPreserved.of_fields
    · sym_step; rw [Nat.add_sub_cancel]; norm_regs
      refine Reaches.mono_post (fun _ => ?_)
        (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗
            regsOwn { rb with x0 := old0.zeroExtend 64,
                              x15 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                              x17 := (old0 + rb.x16.truncate 32).zeroExtend 64 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full (leBytes32 old0) ∗ exclFuel k)
          (by sep_perm) (ih _ halign hx16))
      exact sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs' =>
          pure_sepConj_intro_left (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                pure_sepConj_intro_left
                  ⟨hx0, OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa⟩
                  Entails.rfl))))

theorem aarch64_ldadd4_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 32)
    (hsym : pl.symAddr "__aarch64_ldadd4_rel" = pl.atomAddr aarch64_ldadd4_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel")
      (CodeAtomLoaded aarch64_ldadd4_relAtom pl)
      (aarch64Ldadd4Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [aarch64Ldadd4Spec, ptsToU8, ptsToU32]
  apply Reaches.mono_pre (P' := ⌜rb.x1.toNat % 4 = 0⌝ ∗
    (CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
      ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
      ptsTo rb.x1 .full (leBytes32 old0))) (by sep_perm)
  apply Reaches.pure_left; intro halign
  sym_steps 2; sym_branch hlse
  · sym_steps 1; norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    let x16Val : BitVec 64 :=
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)))
    have hx16 : x16Val.truncate 32 = rb.x0.truncate 32 := by
      dsimp only [x16Val]; apply BitVec.eq_of_toNat_eq; simp
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_ldadd4_relAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full (leBytes32 old0) ∗ exclFuel k)
        (by sep_perm) (ldadd4_rel_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 32) k
          { rb with x16 := x16Val } halign hx16))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineLdaddPreserved.trans OutlineLdaddPreserved.of_fields hoa⟩
                Entails.rfl))))
  · sym_steps 1
    have hlse_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 old0 + (rb.x0 &&& 4294967295#64)) =
        old0 + BitVec.truncate 32 rb.x0 := by
      apply BitVec.eq_of_toNat_eq; simp
      rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := old0.isLt; omega
    rw [hlse_eq]; sym_ret; exact OutlineLdaddPreserved.of_fields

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

@[local simp] theorem aarch64Swp1Spec_frameX16 (l : BitVec 64) (d : Dfrac) (f o : BitVec 8) :
    (aarch64Swp1Spec l d f o).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem aarch64Swp1Spec_frameX30 (l : BitVec 64) (d : Dfrac) (f o : BitVec 8) :
    (aarch64Swp1Spec l d f o).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem swp1_relax_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag old0 desired : BitVec 8) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x16.truncate 8 = desired →
      Reaches onExit (pl.atomAddr aarch64_swp1_relaxAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_swp1_relaxAtom pl ∗
          regsOwn rb ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full [old0] ∗ exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x1 .full [desired])) := by
  intro k; induction k with
  | zero =>
    intro rb hx16
    sym_steps 1; sym_stxr hk
    · rw [hx16]; sym_steps; sym_ret; exact OutlineAtomicPreserved.of_fields
    · omega
  | succ k ih =>
    intro rb hx16
    sym_steps 1; sym_stxr _hk
    · rw [hx16]; sym_steps; sym_ret; exact OutlineAtomicPreserved.of_fields
    · sym_step; rw [Nat.add_sub_cancel]; norm_regs
      refine Reaches.mono_post (fun _ => ?_)
        (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_swp1_relaxAtom pl ∗
            regsOwn { rb with x0 := old0.zeroExtend 64,
                              x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64 } ∗
            StackBelow rb.sp 0 ∗
            ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
            ptsTo rb.x1 .full [old0] ∗ exclFuel k)
          (by sep_perm) (ih _ hx16))
      exact sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs' =>
          pure_sepConj_intro_left (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                pure_sepConj_intro_left
                  ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                  Entails.rfl))))

theorem aarch64_swp1_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8)
    (hsym : pl.symAddr "__aarch64_swp1_relax" = pl.atomAddr aarch64_swp1_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_swp1_relax")
      (CodeAtomLoaded aarch64_swp1_relaxAtom pl)
      (aarch64Swp1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [aarch64Swp1Spec, ptsToU8]
  sym_steps 2; sym_branch hlse
  · sym_steps 1; norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    let x16Val : BitVec 64 :=
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)))
    have hx16 : x16Val.truncate 8 = rb.x0.truncate 8 := by
      dsimp only [x16Val]; apply BitVec.eq_of_toNat_eq; simp
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_swp1_relaxAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x1 .full [old0] ∗ exclFuel k)
        (by sep_perm) (swp1_relax_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 8) k
          { rb with x16 := x16Val } hx16))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                Entails.rfl))))
  · sym_steps 1
    have hlse_eq : BitVec.truncate 8 (rb.x0 &&& 255#64 &&& 255#64) = BitVec.truncate 8 rb.x0 := by
      apply BitVec.eq_of_toNat_eq; simp
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [hlse_eq]; sym_ret; exact OutlineAtomicPreserved.of_fields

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

@[local simp] theorem aarch64Cas1Spec_frameX16 (l : BitVec 64) (d : Dfrac) (f o : BitVec 8) :
    (aarch64Cas1Spec l d f o).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem aarch64Cas1Spec_frameX30 (l : BitVec 64) (d : Dfrac) (f o : BitVec 8) :
    (aarch64Cas1Spec l d f o).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem cas1_relax_llsc_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag old0 expected : BitVec 8) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x16.truncate 32 = expected.zeroExtend 32 →
      Reaches onExit (pl.atomAddr aarch64_cas1_relaxAtom.id + 0x18#64)
        (CodeAtomLoaded aarch64_cas1_relaxAtom pl ∗
          regsOwn rb ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full [old0] ∗ exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 0 ∗
            (⌜rb'.x0 = old0.zeroExtend 64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full [if old0 == expected then rb.x1.truncate 8 else old0])) := by
  intro k; induction k with
  | zero =>
    intro rb hx16
    sym_steps 2; sym_branch hne
    · have hneq : (old0 == expected) = false := by
        have h32 : ((old0.zeroExtend 64).truncate 32 == expected.zeroExtend 32) = false := by
          simpa [hx16] using hne
        cases h : (old0 == expected)
        · rfl
        · exfalso; rw [beq_iff_eq.mp h] at h32
          have ht : (expected.zeroExtend 64).truncate 32 = expected.zeroExtend 32 := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [ht] at h32; simp at h32
      rw [hneq]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        have h32 : ((old0.zeroExtend 64).truncate 32 == expected.zeroExtend 32) = true := by
          simpa [hx16] using hne
        apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp h32)
        simp at ht; have := old0.isLt; have := expected.isLt; omega
      rw [heq]; simp only [↓reduceIte]
      sym_stxr hk
      · sym_steps; sym_ret; exact OutlineAtomicPreserved.of_fields
      · omega
  | succ k ih =>
    intro rb hx16
    sym_steps 2; sym_branch hne
    · have hneq : (old0 == expected) = false := by
        have h32 : ((old0.zeroExtend 64).truncate 32 == expected.zeroExtend 32) = false := by
          simpa [hx16] using hne
        cases h : (old0 == expected)
        · rfl
        · exfalso; rw [beq_iff_eq.mp h] at h32
          have ht : (expected.zeroExtend 64).truncate 32 = expected.zeroExtend 32 := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [ht] at h32; simp at h32
      rw [hneq]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_ret
      exact OutlineAtomicPreserved.of_fields
    · have heq : (old0 == expected) = true := by
        have h32 : ((old0.zeroExtend 64).truncate 32 == expected.zeroExtend 32) = true := by
          simpa [hx16] using hne
        apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp h32)
        simp at ht; have := old0.isLt; have := expected.isLt; omega
      sym_stxr _hk
      · rw [heq]; simp only [↓reduceIte]; sym_steps; sym_ret
        exact OutlineAtomicPreserved.of_fields
      · sym_step; rw [Nat.add_sub_cancel]; norm_regs
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas1_relaxAtom pl ∗
              regsOwn { rb with x0 := old0.zeroExtend 64,
                                x17 := (1#64 : BitVec 64).truncate 32 |>.zeroExtend 64,
                                pstate := subPState (old0.zeroExtend 32) (rb.x16.truncate 32) } ∗
              StackBelow rb.sp 0 ∗
              ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
              ptsTo rb.x2 .full [old0] ∗ exclFuel k)
            (by sep_perm) (ih _ hx16))
        exact sepConj_mono_right _ (sepExists_mono fun rb' =>
          pure_sepConj_elim_left fun hcs' =>
            pure_sepConj_intro_left (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
              (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
                  pure_sepConj_intro_left
                    ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                    Entails.rfl))))

theorem aarch64_cas1_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag old0 : BitVec 8)
    (hsym : pl.symAddr "__aarch64_cas1_relax" = pl.atomAddr aarch64_cas1_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas1_relax")
      (CodeAtomLoaded aarch64_cas1_relaxAtom pl)
      (aarch64Cas1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [aarch64Cas1Spec, ptsToU8]
  sym_steps 2; sym_branch hlse
  · sym_steps 1; norm_regs
    refine Reaches.intro_exclFuel fun k => ?_
    let x16Val : BitVec 64 :=
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0) &&& 0xff#64))
    have hx16 : x16Val.truncate 32 = (rb.x0.truncate 8).zeroExtend 32 := by
      dsimp only [x16Val]; apply BitVec.eq_of_toNat_eq
      simp; rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    refine Reaches.mono_post (fun _ => ?_)
      (Reaches.mono_pre (P' := CodeAtomLoaded aarch64_cas1_relaxAtom pl ∗
          regsOwn { rb with x16 := x16Val } ∗ StackBelow rb.sp 0 ∗
          ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
          ptsTo rb.x2 .full [old0] ∗ exclFuel k)
        (by sep_perm) (cas1_relax_llsc_loop onExit pl dqLse lseFlag old0 (rb.x0.truncate 8) k
          { rb with x16 := x16Val } hx16))
    exact sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs' =>
        pure_sepConj_intro_left (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_elim_left fun ⟨hx0, hoa⟩ =>
              pure_sepConj_intro_left
                ⟨hx0, OutlineAtomicPreserved.trans OutlineAtomicPreserved.of_fields hoa⟩
                Entails.rfl))))
  · sym_steps 1
    have hbeq : (old0.zeroExtend 64 == (rb.x0.truncate 8).zeroExtend 64) =
        (old0 == rb.x0.truncate 8) := by
      cases h : (old0 == rb.x0.truncate 8)
      · simp only [beq_eq_false_iff_ne] at h ⊢
        intro heq; apply h; apply BitVec.eq_of_toNat_eq
        have ht := congrArg BitVec.toNat heq
        simp at ht ⊢; have := old0.isLt; omega
      · simp only [beq_iff_eq] at h ⊢; rw [h]
    simp only [hbeq]
    cases (old0 == rb.x0.truncate 8) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]; sym_ret; exact OutlineAtomicPreserved.of_fields)

end LibsignalBinary.Proofs.Cli.LinkPanicHookBase
