/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.LibcStartInit
public import VerifiedLibraries.Musl.Proofs.Exit
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.LibcStartMainV4
import VerifiedLibraries.Musl.Proofs.V5Helpers

/-!
# Musl `__libc_start_main` & `libc_start_main_stage2` Proofs (`VerifiedLibraries.Musl.Proofs.LibcStartMain`)

Verifies musl's two-stage C runtime handoff:
1. `libc_start_main_stage2Atom` (`libc_start_main_stage2(main, argc, argv)`): direct `sym_*`
   proof over its 14 instructions (48-byte prologue, `bl __libc_start_init`, `envp` arithmetic,
   polymorphic `blr x21` into `main(argc, argv, envp)`, and non-returning `bl exit`).
2. `libc_start_mainAtom` (`__libc_start_main(main, argc, argv, _init, _fini, ldso_fini)`):
   single whole-atom `NoTpidr` ProofLib V5 Tier-0 (`MidProg`) proof against out-of-source
   `VerifiedLibraries.Musl.Generated.LibcStartMainV4`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.Musl.V5Helpers
open VerifiedLibraries.Musl.Generated.LibcStartMainV4

private theorem sp_sub_aligned {sp : BitVec 64} {n : Nat}
    (hsp : sp.toNat % 16 = 0) (hn : n % 16 = 0) (hbound : n ≤ sp.toNat) (hn64 : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  have hle : BitVec.ofNat 64 n ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    exact hbound
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  omega

/-- Atom-level `BLR` call rule with `FrameX30` and pre/post consequence at a
    non-relocated `CodeAtom` offset. -/
private theorem step_atom_blr_frameX30_conseq {onExit : ProcessOutcome → Prop}
    {ctx P_rest R : SepProp} [SepPersistent ctx]
    {postS : MachineRegs → SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn : Reg} {entry sp' : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide)
    (htarget : rb.readReg64 rn = entry)
    (hsp_eq : rb.sp = sp')
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : P_rest ⊢ spec.pre rb ∗ R)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → (spec.post rb rb' ∗ R) ⊢ postS rb')
    (hok : AbiCallOk onExit entry ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap ∗ postS rb')
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' cap ∗ P_rest)
      post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hw := Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hpure :
      (ctx ∗ regsOwn rb ∗ StackBelow sp' cap ∗ P_rest) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode : ctx ⊢ codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) :=
    Entails.trans hw (sepConj_elim_right _ _)
  refine Reaches.assert_pure hpure fun halign_pc => ?_
  have hmono :
      (ctx ∗ regsOwn rb ∗ StackBelow sp' cap ∗ P_rest) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ R) := by
    rw [hx30.1 rb (pc + 4#64), hsp_eq]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))
  refine Reaches.mono_pre hmono ?_
  refine AbiCallOk.step_blr hcode halign_pc hdec htarget hsp hcap hok fun rb' hcs => ?_
  rw [hx30.2 rb rb' (pc + 4#64), ← hcs.sp_eq]
  have hpc_add : pc + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    dsimp only [pc]
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = BitVec.ofNat 64 (off + 4)
    rw [← BitVec.ofNat_add]
  rw [hpc_add]
  exact Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))))
    (hcont rb' hcs)

private def initLibcV4Spec (envp argv0Ptr : BitVec 64) (preInit postInit : SepProp) :
    V4CallSpec SepProp where
  cc := 1
  pre := fun args => ⌜args = [.int .w64 envp, .int .w64 argv0Ptr]⌝ ∗ preInit
  post := fun _ rets => ⌜rets = []⌝ ∗ postInit

private def stage2V4Spec (mainAddr argcZext argvPtr : BitVec 64) (preStage2 : SepProp) :
    V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    ⌜args = [.int .w64 mainAddr, .int .w64 argcZext, .int .w64 argvPtr]⌝ ∗ preStage2
  post := fun _ _ => ⌜False⌝

private def lsmV4Spec (mainAddr argcReg argvPtr : BitVec 64)
    (argv0Dq : Dfrac) (argv0Ptr : BitVec 64) (preInit R : SepProp) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜∃ a3 a4 a5, args = [.int .w64 mainAddr, .int .w64 argcReg, .int .w64 argvPtr, a3, a4, a5]⌝ ∗
    ptsToU64 argvPtr argv0Dq argv0Ptr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

private theorem abiCallOk_specialize2 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx preS postS : SepProp} {spec : AbiSpec} {v0 v1 : BitVec 64}
    (hpre : ∀ rb : MachineRegs, rb.x0 = v0 → rb.x1 = v1 → preS ⊢ spec.pre rb)
    (hpost : ∀ rb rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      rb.x0 = v0 → rb.x1 = v1 → spec.post rb rb' ⊢ postS)
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ preS
        post := fun _ _ => postS } := by
  intro rb cap hsp hle
  dsimp only
  have hperm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ preS)) ⊢
      (⌜rb.x0 = v0 ∧ rb.x1 = v1⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preS)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb hx0 hx1))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs =>
        pure_sepConj_intro_left hcs
          (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs hx0 hx1)))))
    (hok rb cap hsp hle)

private def lsmCc1 : CallConv Arm64Loc := aapcs64CallConv 2 0 0 0
private def lsmCc2 : CallConv Arm64Loc := aapcs64CallConv 3 0 0 0

public section

/-- Persistent code and GOT context required by `libc_start_main_stage2Atom` and its fixed musl
    callees (`__libc_start_init` and `exit`). -/
@[expose] def libcStartMainStage2Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  libcStartInitCtx pl ∗
  exitCtx pl

instance instSepPersistentLibcStartMainStage2Ctx (pl : LinkPlacement) :
    SepPersistent (libcStartMainStage2Ctx pl) := by
  unfold libcStartMainStage2Ctx
  infer_instance

theorem libcStartMainStage2Ctx_code (pl : LinkPlacement) :
    libcStartMainStage2Ctx pl ⊢ CodeAtomLoaded libc_start_main_stage2Atom pl :=
  sepConj_elim_left _ _

theorem libcStartMainStage2Ctx_init_ctx (pl : LinkPlacement) :
    libcStartMainStage2Ctx pl ⊢ libcStartInitCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

theorem libcStartMainStage2Ctx_exit_ctx (pl : LinkPlacement) :
    libcStartMainStage2Ctx pl ⊢ exitCtx pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)

/-- Persistent code and GOT context required by `libc_start_mainAtom` and
    `libc_start_main_stage2Atom` (excluding caller-supplied `__init_libc` and `main` contexts). -/
@[expose] def libcStartMainCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_mainAtom pl ∗
  libcStartMainStage2Ctx pl

instance instSepPersistentLibcStartMainCtx (pl : LinkPlacement) :
    SepPersistent (libcStartMainCtx pl) := by
  unfold libcStartMainCtx
  infer_instance

theorem libcStartMainCtx_code (pl : LinkPlacement) :
    libcStartMainCtx pl ⊢ CodeAtomLoaded libc_start_mainAtom pl :=
  sepConj_elim_left _ _

theorem libcStartMainCtx_stage2 (pl : LinkPlacement) :
    libcStartMainCtx pl ⊢ libcStartMainStage2Ctx pl :=
  sepConj_elim_right _ _

/-- Computes the `envp` pointer `(argv + (w_argc sxtw #3)) + 8` constructed by
    `__libc_start_main` and `libc_start_main_stage2`. -/
@[expose] def libcStartEnvpPtr (argcReg argvPtr : BitVec 64) : BitVec 64 :=
  (argvPtr + ((argcReg.truncate 32).signExtend 64 <<< 3)) + 8#64

/-- `libc_start_main_stage2Atom` runs `__libc_start_init`, calls `main(argc, argv, envp)` at
    `rb.x0` via `blr x21`, and passes `main`'s return code `rb_main.x0` to `exit`, establishing
    `Reaches` for any `post`. -/
theorem libc_start_main_stage2_reaches {onExit : ProcessOutcome → Prop}
    {ctx preMain R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ libcStartMainStage2Ctx pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 48 + max 64 mainSpec.stackNeed ≤ cap)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x20 = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x0c = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit rb.x0 ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      preMain ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x34 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none) :
    Reaches onExit (pl.atomAddr libc_start_main_stage2Atom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preMain)
      post := by
  have hcode_stage2 : ctx ⊢ CodeAtomLoaded libc_start_main_stage2Atom pl :=
    Entails.trans hctx (libcStartMainStage2Ctx_code pl)
  have hctx_start_init : ctx ⊢ libcStartInitCtx pl :=
    Entails.trans hctx (libcStartMainStage2Ctx_init_ctx pl)
  have hctx_exit : ctx ⊢ exitCtx pl :=
    Entails.trans hctx (libcStartMainStage2Ctx_exit_ctx pl)
  have hcap_main : mainSpec.stackNeed ≤ cap - 48 := by omega
  have hcap_exit : (exitSpec onExit outBytes errBytes dq entries).stackNeed ≤ cap - 48 := by
    change 64 ≤ cap - 48; omega
  sym_stack_alloc 48
  have hsp48 : (rb.sp - 48#64).toNat % 16 = 0 :=
    sp_sub_aligned hsp (by decide) hsp_bound (by decide)
  sym_steps 8
  sym_call ((libc_start_init_sym_ok (onExit := onExit) hstart_init hinit hndef_init hven_init hempty_init).mono_ctx hctx_start_init)
  sym_steps 3
  refine step_atom_blr_frameX30_conseq (atom := libc_start_main_stage2Atom) (off := 0x30)
    (rn := .gpr 21#5) (entry := rb.x0) (R := R_main)
    hmain_x30 hcode_stage2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl hsp48 hcap_main
    (by
      refine Entails.trans (by sep_cancel : _ ⊢ preMain) ?_
      exact hmain_pre _ (by simp [BitVec.zero_or]) rfl rfl)
    (fun rb_main hcs_main => hmain_post _ rb_main hcs_main (by simp [BitVec.zero_or]) rfl rfl)
    hmain fun rb_main hcs_main => ?_
  have hperm :
      (ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
        (⌜∀ fs : FsState, fs.entries = entries →
            onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                     signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) ⊢
      (⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
        (ctx ∗ regsOwn rb_main ∗ StackBelow rb_main.sp (cap - 48) ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries)) := by
    sep_perm
  refine Reaches.mono_pre hperm (Reaches.pure_left fun hexit => ?_)
  have hsp_main : rb_main.sp.toNat % 16 = 0 := by
    rw [hcs_main.sp_eq]; exact hsp48
  sym_call (exit_sym_ok outBytes errBytes dq entries hexit_sym
    hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit)
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
  exact Reaches.pure_left False.elim

/-- Non-returning AAPCS64 contract for `__libc_start_main(main, argc, argv, ...)`, parameterized
    over `initLibcSpec` and `mainSpec` (`post := fun _ _ => ⌜False⌝`). -/
@[expose] def libcStartMainSpec (mainAddr argcReg argvPtr : BitVec 64)
    (argv0Dq : Dfrac) (argv0Ptr : BitVec 64)
    (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (48 + max 64 mainSpec.stackNeed)
  pre := fun rb =>
    ⌜rb.x0 = mainAddr ∧ rb.x1 = argcReg ∧ rb.x2 = argvPtr⌝ ∗
    ptsToU64 argvPtr argv0Dq argv0Ptr ∗
    preInit ∗
    R
  post := fun _ _ => ⌜False⌝

#derive_abi_frames libcStartMainSpec

/-- `libc_start_mainAtom` satisfies the non-returning `libcStartMainSpec`. -/
theorem libc_start_main_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {mainAddr argcReg argvPtr : BitVec 64}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hctx : ctx ⊢ libcStartMainCtx pl)
    (hven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x28 = none)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x20 = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x0c = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit mainAddr ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (postInit ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x34 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none) :
    AbiCallOk onExit (pl.atomAddr libc_start_mainAtom.id) ctx
      (libcStartMainSpec mainAddr argcReg argvPtr argv0Dq argv0Ptr initLibcSpec mainSpec preInit R) := by
  have hcode_lsm : ctx ⊢ CodeAtomLoaded libc_start_mainAtom pl :=
    Entails.trans hctx (libcStartMainCtx_code pl)
  have hctx_stage2 : ctx ⊢ libcStartMainStage2Ctx pl :=
    Entails.trans hctx (libcStartMainCtx_stage2 pl)
  let envp := libcStartEnvpPtr argcReg argvPtr
  let argcZext := BitVec.zeroExtend 64 (argcReg.truncate 32)
  let stage2Stack := 48 + max 64 mainSpec.stackNeed
  let maxCalleeStack := max initLibcSpec.stackNeed (max 64 mainSpec.stackNeed)
  let initSpecV4 := initLibcV4Spec envp argv0Ptr preInit postInit
  let stage2SpecV4 := stage2V4Spec mainAddr argcZext argvPtr (postInit ∗ R)
  let lsmSpecV4 := lsmV4Spec mainAddr argcReg argvPtr argv0Dq argv0Ptr preInit R
  let symAddr : SymId → BitVec 64 := fun
    | 0 => pl.symAddr "__init_libc"
    | 1 => pl.atomAddr libc_start_main_stage2Atom.id
    | 2 => pl.atomAddr libc_start_mainAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun
    | 0 => initLibcSpec.stackNeed
    | _ => 48 + maxCalleeStack
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr libcStartMain_ccTable).withCall 0 1 initSpecV4).withCallInd
      (pl.atomAddr libc_start_main_stage2Atom.id) 2 stage2SpecV4
  have hVen : ctx ⊢ AtomVeneersLoaded libc_start_mainAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs (by
      intro r hr
      simp only [libc_start_mainAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [hven_init_libc]))
  let initAbiSpec : AbiSpec :=
    { stackNeed := initLibcSpec.stackNeed
      pre := fun rb => ⌜rb.x0 = envp ∧ rb.x1 = argv0Ptr⌝ ∗ preInit
      post := fun _ _ => postInit }
  have hInitOk : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initAbiSpec :=
    abiCallOk_specialize2 hinit_pre hinit_post hinit_libc
  have hInitFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__init_libc")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 initLibcSpec.stackNeed .sysv) initSpecV4) := by
    refine fnSpecAt_of_abiCallOk_v5 (cc := lsmCc1) (abiSpec := initAbiSpec)
      (callConvToCallSig?_aapcs64C 2 0 initLibcSpec.stackNeed) rfl (Nat.le_refl _)
      (fun rb => ?_) (fun _ _ => pure_sepConj_intro_left rfl (Entails.refl _)) hInitOk
    refine pure_sepConj_elim_left fun hEq => ?_
    change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] =
      [Val.int .w64 envp, Val.int .w64 argv0Ptr] at hEq
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
    exact pure_sepConj_intro_left hEq (Entails.refl _)
  have hStage2Ok : AbiCallOk onExit (pl.atomAddr libc_start_main_stage2Atom.id) ctx
      { stackNeed := stage2Stack
        pre := fun rb =>
          ⌜rb.x0 = mainAddr ∧ rb.x1 = argcZext ∧ rb.x2 = argvPtr⌝ ∗ (postInit ∗ R)
        post := fun _ _ => ⌜False⌝ } := by
    rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    dsimp only
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = mainAddr ∧ rb.x1 = argcZext ∧ rb.x2 = argvPtr⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (postInit ∗ R)))
      (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_
    have henvp_eq : libcStartEnvpPtr argcZext argvPtr = envp := by
      simp [envp, argcZext, libcStartEnvpPtr]
    have hmain_eq : AbiCallOk onExit rb.x0 ctx mainSpec := by rw [hx0]; exact hmain
    exact libc_start_main_stage2_reaches
      (R_main := R_main) (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
      hctx_stage2 hsp hcap
      hstart_init hndef_start_init hven_start_init hinit hndef_init hven_init hempty_init
      hmain_eq hmain_x30
      (fun rb_in h0 h1 h2 => by
        rw [hx1] at h0 h2; rw [hx2] at h1 h2
        simp only [argcZext, truncate32_zeroExtend64, henvp_eq] at h0 h2
        exact hmain_pre rb_in h0 h1 h2)
      (fun rb_in rb_main hcs h0 h1 h2 => by
        rw [hx1] at h0 h2; rw [hx2] at h1 h2
        simp only [argcZext, truncate32_zeroExtend64, henvp_eq] at h0 h2
        exact hmain_post rb_in rb_main hcs h0 h1 h2)
      hexit_sym hven_exit hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
      hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
      hunder_exit hven_under_exit
  have hStage2Fn : ctx ⊢ FnSpecAt onExit (pl.atomAddr libc_start_main_stage2Atom.id)
      (V4CallSpec.toCallSpec (CallSig.c 3 0 stage2Stack .sysv) stage2SpecV4) := by
    refine fnSpecAt_of_abiCallOk_v5 (cc := lsmCc2)
      (callConvToCallSig?_aapcs64C 3 0 stage2Stack) rfl (Nat.le_refl _)
      (fun rb => ?_) (fun _ _ => Entails.refl _) hStage2Ok
    refine pure_sepConj_elim_left fun hEq => ?_
    change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
      [Val.int .w64 mainAddr, Val.int .w64 argcZext, Val.int .w64 argvPtr] at hEq
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
    exact pure_sepConj_intro_left hEq (Entails.refl _)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    have h0 : Arm64ExtSound onExit ctx
        ((Arm64EnvCtx.empty symAddr libcStartMain_ccTable).withCall 0 1 initSpecV4) stackOf .sysv :=
      arm64ExtSound_withCall (arm64ExtSound_empty symAddr libcStartMain_ccTable stackOf)
        (cc := lsmCc1) rfl (callConvToCallSig?_aapcs64C 2 0 initLibcSpec.stackNeed) hInitFn
    exact fun s cId c sig sp hCall hLk hSig => h0 s cId c sig sp hCall hLk hSig
  have hAbiV4 : AbiCallOk onExit (pl.atomAddr libc_start_mainAtom.id) ctx
      (V4CallSpec.toAbiSpec libcStartMain_cc (48 + maxCalleeStack) lsmSpecV4) .sysv :=
    abiCallOk_of_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 2) (ccId := 0)
      (cc := libcStartMain_cc) (sig := CallSig.c 6 0 (48 + maxCalleeStack) .sysv)
      (fn := libcStartMain_l2) (spec := lsmSpecV4)
      hExt rfl (callConvToCallSig?_aapcs64C 6 0 (48 + maxCalleeStack))
      (fun envCtx hSym hInd hConv hEnvCalls =>
        (libcStartMain_lowerSoundWith onExit pl ctx envCtx maxCalleeStack
          (fun _ => initLibcSpec.stackNeed) hcode_lsm hVen
          (fun d _ => Nat.le_max_left _ _)
          (fun desc calleeCc sig spec hMem hCc hSig hCall => by
            simp only [libcStartMain_hints, List.mem_singleton] at hMem
            subst hMem
            refine ⟨rfl, ?_⟩
            have hFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__init_libc") (V4CallSpec.toCallSpec sig spec) :=
              hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFn)
          (hIndCalls := fun desc calleeCc targetPc spec hMem hCc hCall => by
            simp only [libcStartMain_hints, List.mem_singleton] at hMem
            subst hMem
            rw [hInd] at hCall
            rcases hCall with ⟨rfl, _, rfl⟩ | hFalse
            · have hCcEq : calleeCc = lsmCc2 := by
                have hLu : libcStartMain_ccTable.lookup 2 = some lsmCc2 := rfl
                rw [hLu] at hCc; exact Option.some.inj hCc.symm
              subst hCcEq
              refine ⟨stage2Stack, CallSig.c 3 0 stage2Stack .sysv, ?_,
                callConvToCallSig?_aapcs64C 3 0 stage2Stack, hStage2Fn⟩
              simp only [↓reduceIte]
              dsimp only [libcStartMain_hints, stage2Stack, maxCalleeStack]
              omega
            · exact False.elim hFalse)
          (hSyms := fun desc hMem => by
            simp only [libcStartMain_hints, List.mem_singleton] at hMem
            subst hMem
            rw [hSym]
            simp only [ext, symAddr, Arm64EnvCtx.withCallInd_symAddr,
              LinkPlacement.resolveTarget, LinkPlacement.targetBase]
            change pl.atomAddr libc_start_main_stage2Atom.id =
              pl.atomAddr libc_start_main_stage2Atom.id + 0#64 + BitVec.ofInt 64 0
            bv_omega)).forget)
      (fun args => by
        dsimp only [lsmSpecV4, lsmV4Spec]
        refine pure_sepConj_elim_left fun ⟨a3, a4, a5, hArgs⟩ => ?_
        subst hArgs
        prog_inline; intro ab _
        prog_steps
        prog_ext_call! => _
        prog_steps
        prog_ind_call! => _
        exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec libcStartMain_cc (48 + maxCalleeStack) lsmSpecV4)
    (by dsimp only [libcStartMainSpec, V4CallSpec.toAbiSpec, maxCalleeStack]; omega)
    (fun rb => by
      dsimp only [libcStartMainSpec, V4CallSpec.toAbiSpec, lsmSpecV4, lsmV4Spec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
      refine pure_sepConj_intro_left ⟨.int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5, ?_⟩
        (Entails.refl _)
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
        Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5] = _
      rw [h0, h1, h2])
    (fun _ _ => by
      dsimp only [libcStartMainSpec, V4CallSpec.toAbiSpec, lsmSpecV4, lsmV4Spec]
      exact Entails.refl _)
    hAbiV4

/-- `libc_start_mainAtom` (`__libc_start_main`) loads `argv[0]` from `[rb.x2]`, invokes
    `__init_libc(envp, argv[0])`, restores its 48-byte frame, and jumps via `br x3` into
    `libc_start_main_stage2Atom`, establishing `Reaches` for any `post`. -/
theorem libc_start_main_reaches {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ libcStartMainCtx pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : max (48 + initLibcSpec.stackNeed) (48 + max 64 mainSpec.stackNeed) ≤ cap)
    (hven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x28 = none)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr rb.x1 rb.x2 →
      rb_in.x1 = argv0Ptr →
      preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr rb.x1 rb.x2 →
      rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x20 = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x0c = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit rb.x0 ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (postInit ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (rb.x1.truncate 32) →
      rb_in.x1 = rb.x2 →
      rb_in.x2 = libcStartEnvpPtr rb.x1 rb.x2 →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x34 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none) :
    Reaches onExit (pl.atomAddr libc_start_mainAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToU64 rb.x2 argv0Dq argv0Ptr ∗ preInit ∗ R)
      post := by
  have hOk := libc_start_main_atom_ok (onExit := onExit)
    (mainAddr := rb.x0) (argcReg := rb.x1) (argvPtr := rb.x2)
    (argv0Dq := argv0Dq) (argv0Ptr := argv0Ptr)
    (postInit := postInit) (R_main := R_main)
    (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    hctx hven_init_libc hinit_libc hinit_pre hinit_post
    hstart_init hndef_start_init hven_start_init hinit hndef_init hven_init hempty_init
    hmain hmain_x30 hmain_pre hmain_post
    hexit_sym hven_exit hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit
  rw [AbiCallOk.def_iff] at hOk
  refine Reaches.conseq
    (by
      dsimp only [libcStartMainSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _)))))
    (fun pc' => by
      dsimp only [libcStartMainSpec]
      exact pure_sepConj_elim_left fun _ =>
        sepExists_elim fun rb' =>
          pure_sepConj_elim_left fun _ =>
            Entails.trans (by sep_perm :
              (regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜False⌝) ⊢
                ⌜False⌝ ∗ (regsOwn rb' ∗ StackBelow rb.sp cap))
              (pure_sepConj_elim_left False.elim))
    (hOk rb cap hsp hcap)

@[fn_spec "__libc_start_main"]
theorem libc_start_main_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx preInit postInit R R_main : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {mainAddr argcReg argvPtr : BitVec 64}
    {argv0Dq : Dfrac} {argv0Ptr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hsym : pl.symAddr "__libc_start_main" = pl.atomAddr libc_start_mainAtom.id)
    (hctx : ctx ⊢ libcStartMainCtx pl)
    (hven_init_libc : pl.veneerAt libc_start_mainAtom.id 0x28 = none)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      preInit ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs,
      CalleeSavedPreserved rb_in rb_out →
      rb_in.x0 = libcStartEnvpPtr argcReg argvPtr →
      rb_in.x1 = argv0Ptr →
      initLibcSpec.post rb_in rb_out ⊢ postInit)
    (hstart_init : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hndef_start_init : pl.undefWeak "__libc_start_init" = false)
    (hven_start_init : pl.veneerAt libc_start_main_stage2Atom.id 0x20 = none)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x0c = none)
    (hempty_init : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end")
    (hmain : AbiCallOk onExit mainAddr ctx mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs,
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (postInit ∗ R) ⊢ mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs,
      CalleeSavedPreserved rb_in rb_main →
      rb_in.x0 = BitVec.zeroExtend 64 (argcReg.truncate 32) →
      rb_in.x1 = argvPtr →
      rb_in.x2 = libcStartEnvpPtr argcReg argvPtr →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢
        ⌜∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                   signal := none,
                   stdout := outBytes,
                   stderr := errBytes,
                   fs := fs }⌝ ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dq entries)
    (hexit_sym : pl.symAddr "exit" = pl.atomAddr exitAtom.id)
    (hven_exit : pl.veneerAt libc_start_main_stage2Atom.id 0x34 = none)
    (hfuncs : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_funcs : pl.undefWeak "__funcs_on_exit" = false)
    (hven_funcs : pl.veneerAt exitAtom.id 0x10 = none)
    (hexit_fini : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hndef_exit_fini : pl.undefWeak "__libc_exit_fini" = false)
    (hven_exit_fini : pl.veneerAt exitAtom.id 0x14 = none)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x44 = none)
    (hempty_fini : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end")
    (hstdio : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_stdio : pl.undefWeak "__stdio_exit" = false)
    (hven_stdio : pl.veneerAt exitAtom.id 0x18 = none)
    (hunder_exit : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id)
    (hven_under_exit : pl.veneerAt exitAtom.id 0x20 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_start_main") ctx
      (libcStartMainSpec mainAddr argcReg argvPtr argv0Dq argv0Ptr initLibcSpec mainSpec preInit R) := by
  rw [hsym]
  exact libc_start_main_atom_ok hctx hven_init_libc hinit_libc hinit_pre hinit_post
    hstart_init hndef_start_init hven_start_init hinit hndef_init hven_init hempty_init
    hmain hmain_x30 hmain_pre hmain_post
    hexit_sym hven_exit hfuncs hndef_funcs hven_funcs hexit_fini hndef_exit_fini hven_exit_fini
    hfini hndef_fini hven_fini hempty_fini hstdio hndef_stdio hven_stdio
    hunder_exit hven_under_exit

end

end VerifiedLibraries.Musl
