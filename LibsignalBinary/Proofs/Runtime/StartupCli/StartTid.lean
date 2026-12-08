/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
import LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTid

/-!
# CRT Entry `_start` & `_start_c` over `TransparentExecveStackLayout` (`StartupCli.StartTid`)

Proves `start_c_tid_reaches`, `muslRust_start_tid_reaches`, `start_c_with_tid_sym_ok`
(`startCTidSpec`), `start_with_tid_sym_ok` (`startTidSpec`), and turnkey
`muslRust_execve_start_with_tid_reaches` (wiring `init_libc_with_tid_sym_ok` so
`ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid`), `tpidrOwn .discarded tp`, and
`LibcPostInitCtx` are exposed persistently to `.init_array` and `main`) for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StartTid

open Arm64 ProofLib
open Arm64.Process (ProcessInputs ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails AbiSpec AbiCallOk Reaches MachineRegs
  CalleeSavedPreserved StackBelow ptsTo ptsToU32 ptsToU64 tpidrOwn regsOwn
  pers_dup sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen)
open AtomSep.Process (execveArgvPtr execveEnvpPtr execveAuxvPtr
  argv_envp_count_bounds sp_and_neg16_eq_self)
open VerifiedLibraries.MuslRust (
  startAtom start_cAtom libc_start_mainAtom builtin_tlsAtom
  ErrnoOwn LibcPostInitCtx libcPostInitCtx_need_locks_zero
  memsetUninitSpec memcpySpec
  MuslRustStartPlacement MuslRustStartupPlacement MuslRustTlsPhdrLayout
  startCRustCtx muslRustStartCtx libcStartMainRustCtx initLibcRustCtx
  initLibcRustGlobalsInit initLibcRustGlobalsPost
  libcStartEnvpPtr libcStartEnvpPtr_eq_execveEnvpPtr stage2StackNeed
  MuslRustStage2Hooks libc_start_main_reaches)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentInitialSp transparentArgvStrBase TransparentExecveStackLayout
  initLibcTidSpec startCTidSpec startTidSpec)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (
  valid_and_sp argc_ptsTo argv0_ptr_ptsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTid (init_libc_with_tid_sym_ok)

private theorem zeroExtend64_truncate32_argc {inputs : ProcessInputs} (hv : inputs.Valid) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32) =
      BitVec.ofNat 64 inputs.argv.length := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem transparentExecveStackLayout_startup_dup64 {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = transparentInitialSp inputs ∧ sp.toNat % 16 = 0⌝ ∗
      ptsToU64 sp .discarded (BitVec.ofNat 64 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr sp) .discarded (transparentArgvStrBase inputs) ∗
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ∗
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr := by
  let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
  change E ⊢ _
  rw [pers_dup E]
  refine sepConj_mono valid_and_sp ?_
  rw [pers_dup E]
  refine sepConj_mono argc_ptsTo ?_
  rw [pers_dup E]
  refine sepConj_mono argv0_ptr_ptsTo ?_
  rw [← pers_dup E]
  exact Entails.refl E

/-- `start_cAtom` (`_start_c`) with `rb.x0 = rb.sp` reads 64-bit `argc` and `argv` from
    `TransparentExecveStackLayout`, loads `_init`, `_fini`, and `main` via GOT, and tail-jumps into
    `__libc_start_main`. -/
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
        StackBelow rb.sp cap ∗ preInit ∗ R) post := by
  have hcode_sc : ctx ⊢ CodeAtomLoaded start_cAtom pl := Entails.trans hctx (sepConj_elim_left _ _)
  have hr1 := Entails.trans hctx (sepConj_elim_right _ _)
  have hgot_init : ctx ⊢ GotSlotFrozen pl (.sym "_init" true) :=
    Entails.trans hr1 (sepConj_elim_left _ _)
  have hr2 := Entails.trans hr1 (sepConj_elim_right _ _)
  have hgot_fini : ctx ⊢ GotSlotFrozen pl (.sym "_fini" true) :=
    Entails.trans hr2 (sepConj_elim_left _ _)
  have hr3 := Entails.trans hr2 (sepConj_elim_right _ _)
  have hgot_main : ctx ⊢ GotSlotFrozen pl (.sym "main" false) :=
    Entails.trans hr3 (sepConj_elim_left _ _)
  have hctx_lsm : ctx ⊢ libcStartMainRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hr3 (sepConj_elim_right _ _)
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = transparentInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx ∗ regsOwn rb ∗
      ptsToU64 rb.sp .discarded (BitVec.ofNat 64 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr rb.sp) .discarded (transparentArgvStrBase inputs) ∗
      StackBelow rb.sp cap ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ transparentExecveStackLayout_startup_dup64)))
        ?_
      sep_cancel)
    ?_
  refine Reaches.pure_left fun ⟨hv, _, hsp_al⟩ => ?_
  sym_steps 1
  rw [hx0]
  sym_steps 8
  have hcall_lsm :
      pl.callTarget start_cAtom.id 0x24 (.sym "__libc_start_main" false) =
        pl.atomAddr libc_start_mainAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_lsm, LinkPlacement.targetBase, hpl.start_main_sym]
  sym_jump
  rw [hcall_lsm]
  have hmain_addr : pl.targetBase (.sym "main" false) = pl.symAddr "main" := rfl
  have henvp_val :
      libcStartEnvpPtr (BitVec.ofNat 64 inputs.argv.length) (execveArgvPtr rb.sp) =
        execveEnvpPtr rb.sp inputs :=
    libcStartEnvpPtr_eq_execveEnvpPtr hv
  have hargc_trunc :
      BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32) =
        BitVec.ofNat 64 inputs.argv.length :=
    zeroExtend64_truncate32_argc hv
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ StackBelow rb.sp cap ∗
      ptsToU64 (rb.sp + 8#64) .discarded (transparentArgvStrBase inputs) ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (by
      have hargv_eq : execveArgvPtr rb.sp = rb.sp + 8#64 := rfl
      rw [hargv_eq]
      sep_cancel)
    ?_
  refine libc_start_main_reaches
    (preInit := TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit)
    (R := TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R)
    (R_main := R_main) (R_exit := R_exit)
    hpl.toMuslRustLibcStartMainPlacement hk hctx_lsm hsp_al hcap hinit_libc
    (fun rb_in hx0_in hx1_in => ?_)
    (fun rb_in rb_out hcs_i hx0_in hx1_in => ?_)
    hpost_locks
    (by simpa [hmain_addr] using hmain)
    hmain_x30
    (fun rb_in hx0_m hx1_m hx2_m => ?_)
    (fun rb_in rb_main hcs_m hx0_m hx1_m hx2_m => ?_)
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargv_eq, henvp_val] at hx0_in
    exact hinit_pre rb_in hv hx0_in hx1_in
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargv_eq, henvp_val] at hx0_in
    exact hinit_post rb_in rb_out hcs_i hv hx0_in hx1_in
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
    refine Entails.trans ?_ (hmain_pre rb_in hv hx0_m hx1_m hx2_m)
    refine Entails.trans (sepConj_mono_right _ (sepConj_elim_right _ _)) ?_
    sep_perm
  · have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
    simp only [hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
    exact hmain_post rb_in rb_main hcs_m hv hx0_m hx1_m hx2_m

/-- `startAtom` (`_start`) clears `x29` and `x30`, moves `sp` into `x0`, resolves `_DYNAMIC` into
    `x1`, aligns `sp` by `-16`, and tail-jumps via `b _start_c` into `start_c_tid_reaches`. -/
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
        StackBelow rb.sp cap ∗ preInit ∗ R) post := by
  have hcode_start : ctx ⊢ CodeAtomLoaded startAtom pl := Entails.trans hctx (sepConj_elim_left _ _)
  have hctx_sc : ctx ⊢ startCRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hctx (sepConj_elim_right _ _)
  have hexec_valid :
      TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ⊢
        ⌜inputs.Valid ∧ rb.sp = transparentInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
          TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr := by
    let E := TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr
    change E ⊢ _; rw [pers_dup E]
    exact sepConj_mono_left E valid_and_sp
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = transparentInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx ∗ regsOwn rb ∗ TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
      StackBelow rb.sp cap ∗ preInit ∗ R)
    (by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hexec_valid))) ?_
      sep_cancel)
    ?_
  refine Reaches.pure_left fun ⟨_, _, hsp_al⟩ => ?_
  sym_steps 5
  rw [sp_and_neg16_eq_self hsp_al]
  have hcall_sc :
      pl.callTarget startAtom.id 0x18 (.sym "_start_c" false) =
        pl.atomAddr start_cAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_start_c, LinkPlacement.targetBase, hpl.start_c_sym]
  sym_jump
  rw [hcall_sc]
  exact start_c_tid_reaches hpl hk hctx_sc rfl hcap hinit_libc hinit_pre hinit_post
    hpost_locks hmain hmain_x30 hmain_pre hmain_post

/-- Symbol-addressed `_start_c` contract `startCTidSpec` over `TransparentExecveStackLayout`. -/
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
        hk.sInit hk.sFini initLibcSpec mainSpec preInit R) := by
  rw [hpl.start_c_sym]
  apply AbiCallOk.of_exact_stack
  intro rb _; dsimp only [startCTidSpec]
  let need := max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini)
  have hp :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp need ∗
        (⌜rb.x0 = sp0 ∧ rb.sp = sp0⌝ ∗
          TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R)) ⊢
      (⌜rb.x0 = sp0 ∧ rb.sp = sp0⌝ ∗
        (ctx ∗ regsOwn rb ∗ TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗
          StackBelow rb.sp need ∗ preInit ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp (Reaches.pure_left fun ⟨hx0, hsp0⟩ => ?_)
  subst hsp0
  exact start_c_tid_reaches hpl hk hctx hx0 (Nat.le_refl _)
    hinit_libc hinit_pre hinit_post hpost_locks hmain hmain_x30 hmain_pre hmain_post

/-- Symbol-addressed `_start` contract `startTidSpec` over `TransparentExecveStackLayout`. -/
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
        hk.sInit hk.sFini initLibcSpec mainSpec preInit R) := by
  rw [hpl.start_sym]
  apply AbiCallOk.of_exact_stack
  intro rb _; dsimp only [startTidSpec]
  let need := max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini)
  have hp :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp need ∗
        (⌜rb.sp = sp0⌝ ∗
          TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R)) ⊢
      (⌜rb.sp = sp0⌝ ∗
        (ctx ∗ regsOwn rb ∗ TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗
          StackBelow rb.sp need ∗ preInit ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp (Reaches.pure_left fun hsp0 => ?_)
  subst hsp0
  exact muslRust_start_tid_reaches hpl hk hctx (Nat.le_refl _)
    hinit_libc hinit_pre hinit_post hpost_locks hmain hmain_x30 hmain_pre hmain_post

/-- Turnkey `_start` contract pre-wired with `init_libc_with_tid_sym_ok` (`initLibcTidSpec`),
    exposing persistent `LibcPostInitCtx`, `tpidrOwn .discarded tp`, and
    `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid`) to `.init_array`, `main`, and `.fini_array`
    alongside `ErrnoOwn`. -/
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
        R) := by
  let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let postCtx : SepProp :=
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
      tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa8#64) .discarded 1#32
  have hinit_ok : AbiCallOk onExit (pl.symAddr "__init_libc") ctx
      ((initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          phdrBytes tdataBytes oldTp).frame initFrame) :=
    AbiCallOk.mono_ctx hctx_init
      (AbiCallOk.frame initFrame
        (init_libc_with_tid_sym_ok sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          phdrBytes tdataBytes oldTp hpl.toMuslRustInitLibcPlacement hmemset hmemcpy))
  have hlocks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (sepConj_elim_left _ _) libcPostInitCtx_need_locks_zero
  exact start_tid_sym_ok (postCtx := postCtx) hpl.toMuslRustStartPlacement hk hctx_start hinit_ok
    (fun rb_in _ hx0 hx1 => by
      dsimp only [AbiSpec.frame, initLibcTidSpec]; rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
          htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
          htls.tls_memsz, htls.tls_align, htls.tdata_align, htls.tdata_bound, htls.tdata_len⟩
        (by sep_perm))
    (fun _ _ _ _ _ _ => by
      dsimp only [AbiSpec.frame, initLibcTidSpec, postCtx, tp]
      have hdup_p : postCtx ⊢ postCtx ∗ postCtx := by rw [← pers_dup postCtx]; exact Entails.rfl
      have hextract :
          (⌜tp.toNat % 8 = 0⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
            ErrnoOwn ∗ ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
            LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
            TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
            ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
            initLibcRustGlobalsPost pl sp0 inputs) ∗ initFrame ⊢
          postCtx ∗
            (⌜tp.toNat % 8 = 0⌝ ∗ ErrnoOwn ∗
              ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
              TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
              ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
              initLibcRustGlobalsPost pl sp0 inputs ∗ initFrame) := by
        dsimp only [postCtx]; sep_perm
      refine Entails.trans hextract (Entails.trans (sepConj_mono_left _ hdup_p) ?_)
      have hrepack :
          (postCtx ∗ postCtx) ∗
            (⌜tp.toNat % 8 = 0⌝ ∗ ErrnoOwn ∗
              ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
              TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
              ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
              initLibcRustGlobalsPost pl sp0 inputs ∗ initFrame) ⊢
          postCtx ∗
            (⌜tp.toNat % 8 = 0⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
              ErrnoOwn ∗ ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
              LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
              TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
              ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
              initLibcRustGlobalsPost pl sp0 inputs ∗ initFrame) := by
        dsimp only [postCtx]; sep_perm
      exact Entails.trans hrepack (sepConj_mono_right postCtx hinit_post))
    hlocks hmain hmain_x30 hmain_pre hmain_post

end LibsignalBinary.Proofs.Runtime.StartupCli.StartTid
