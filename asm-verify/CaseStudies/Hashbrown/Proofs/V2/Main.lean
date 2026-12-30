/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V2.RustMain
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Rt.LangStartAt
import CaseStudies.Hashbrown.Generated.LangStartClosureDecomp
import CaseStudies.Hashbrown.Generated.LangStartVtableShimDecomp
import CaseStudies.Hashbrown.Generated.CMainDecomp

/-!
# Layout-Generic `hashbrown_cli` Entrypoint Proofs (`CaseStudies.Hashbrown.Proofs.Main`)

Verifies the `std::rt::lang_start` wrappers (`backtraceAtom`, 20 B; `langStartClosureAtom` and
`langStartVtableShimAtom`, 28 B each; `.data.rel.ro` vtable `langStartVtableDataAtom`) and the C-ABI
entrypoint `main` (`mainAtom`, 64 B, `@[fn_spec "main"]`) strictly over `pl : LinkPlacement`,
`MallocngIface`, `HashbrownTableAlloc`, and `RustStdIface`, parameterized over `hrust_main`
(`rustMainSpec`). `langStartClosureAtom`, `langStartVtableShimAtom`, and `mainAtom` are proved via
`ProofLib.Arm64.V5`, while the uninitialized-`STDOUT` path delegates to
`VerifiedLibraries.RustStd.lang_start_internal_uninit_ready_at_sym_ok`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.LangStartClosureDecomp
open CaseStudies.Hashbrown.Generated.LangStartVtableShimDecomp
open CaseStudies.Hashbrown.Generated.CMainDecomp

attribute [local irreducible] langStartSigActionsPost

/-! ## 1. Wrapper Symbols, Static Placement, & Code Context -/

abbrev backtraceSym : String :=
  "_RINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace28___rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsgSBH4q8JdHO_13hashbrown_cli"

abbrev langStartClosureSym : String :=
  "_RNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsgSBH4q8JdHO_13hashbrown_cli"

abbrev langStartVtableShimSym : String :=
  "_RNSNvYNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceuE9call_once6vtableCsgSBH4q8JdHO_13hashbrown_cli"

abbrev mainSym : String := "main"

abbrev langStartVtableGlobalAtom : ObjDataAtom := langStartVtableDataAtom

/-- Static symbol-to-atom, non-null global, and direct-branch (`veneerAt = none`) conditions for
    the `hashbrown_cli` C-ABI `main` and `lang_start` wrapper atoms.
    Every field defaults to `by decide` so `Link.lean` discharges `{}` in 1 line. -/
structure HashbrownMainPlacement (pl : LinkPlacement) : Prop where
  sym_main : pl.symAddr "main" = pl.atomAddr mainAtom.id := by decide
  stdin_nonnull : stdinInstanceAddr pl ≠ 0#64 := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  ven_closure_bt : pl.veneerAt langStartClosureAtom.id 0xc = none := by decide
  ven_vtable_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none := by decide
  ven_c_main_ls : pl.veneerAt mainAtom.id 0x30 = none := by decide

/-- Persistent `CodeAtomLoaded` and `RODataAtomLoaded` bundle for `hashbrown_cli`'s `lang_start`
    wrappers and C `main` entrypoint. -/
@[expose] def HashbrownMainCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded backtraceAtom pl ∗
  CodeAtomLoaded langStartClosureAtom pl ∗
  CodeAtomLoaded langStartVtableShimAtom pl ∗
  CodeAtomLoaded mainAtom pl ∗
  RODataAtomLoaded langStartVtableDataAtom pl

instance instSepPersistentHashbrownMainCodeCtx (pl : LinkPlacement) :
    SepPersistent (HashbrownMainCodeCtx pl) := by
  unfold HashbrownMainCodeCtx; infer_instance

/-- Extract 8-byte alignment and the `+0x28` (`Fn::call`) `.abs64` vtable slot pointing to
    `langStartClosureAtom` from `RODataAtomLoaded langStartVtableDataAtom pl`. -/
theorem langStartVtable_fn_slot (pl : LinkPlacement) :
    RODataAtomLoaded langStartVtableDataAtom pl ⊢
      ⌜(pl.atomAddr langStartVtableDataAtom.id + 40#64).toNat % 8 = 0⌝ ∗
      ptsToU64 (pl.atomAddr langStartVtableDataAtom.id + 40#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) := by
  have hdup : RODataAtomLoaded langStartVtableDataAtom pl ⊢
      RODataAtomLoaded langStartVtableDataAtom pl ∗
        RODataAtomLoaded langStartVtableDataAtom pl := by
    rw [← pers_dup (RODataAtomLoaded langStartVtableDataAtom pl)]; exact Entails.rfl
  refine Entails.trans hdup (sepConj_mono ?_
    (roDataAtomLoaded_abs64_slot (atom := langStartVtableDataAtom) (pl := pl) (off := 0x28)))
  refine Entails.trans (roDataAtomLoaded_bounds langStartVtableDataAtom pl) ?_
  apply pure_elim; rintro ⟨hal, hbnd⟩
  apply pure_intro
  change (pl.atomAddr langStartVtableDataAtom.id).toNat % 8 = 0 at hal
  change (pl.atomAddr langStartVtableDataAtom.id).toNat + 48 ≤ 2 ^ 48 at hbnd
  have hlt : (pl.atomAddr langStartVtableDataAtom.id).toNat + 40 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, show (40#64 : BitVec 64).toNat = 40 from rfl, Nat.mod_eq_of_lt hlt]
  omega

/-! ## 2. `backtrace` Leaf & VDec V2 `lang_start` Closure / Vtable Shim -/

/-- AAPCS64 contract for zero-argument `fn() -> ExitCode` (`u8` in `w0` low byte). -/
@[expose] def exitCodeFnSpec (retByte : BitVec 8) (fnStack : Nat)
    (fnPre fnPost : SepProp) : AbiSpec where
  stackNeed := fnStack
  pre := fun _ => fnPre
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost

#derive_abi_frames exitCodeFnSpec

/-- AAPCS64 contract for `__rust_begin_short_backtrace(f: fn() -> ExitCode) -> ExitCode` (`x0 = f`). -/
@[expose] def backtraceSpec (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat)
    (fnPre fnPost : SepProp) : AbiSpec where
  stackNeed := 16 + fnStack
  pre := fun rb => ⌜rb.x0 = fnAddr⌝ ∗ fnPre
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost

#derive_abi_frames backtraceSpec

/-- `__rust_begin_short_backtrace` (`backtraceAtom`, 20 B) calls `blr x0` after allocating a
    16-byte frame record and returns `rb'.x0.truncate 8 = retByte`. -/
theorem backtrace_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr backtraceAtom.id) ctx
      (backtraceSpec fnAddr retByte fnStack fnPre fnPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [backtraceSpec]
  apply Reaches.assert_pure (φ := rb.x0 = fnAddr) (by sep_frame)
  intro hx0
  sym_stack_alloc 16
  rw [show 16 + fnStack - 16 = fnStack by omega]
  sym_steps 2
  have hsp' : (rb.sp - 16#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 16 ≤ rb.sp.toNat; omega))]
    change (rb.sp.toNat - 16) % 16 = 0
    omega
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn { rb with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } ∗
      StackBelow (rb.sp - 16#64) fnStack ∗
      (exitCodeFnSpec retByte fnStack fnPre fnPost).pre { rb with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))
    (by dsimp only [exitCodeFnSpec]; sep_perm) ?_
  refine step_atom_blr_frameX30 (atom := backtraceAtom) (pl := pl) (off := 8) (rn := .x0)
    (exitCodeFnSpec_frameX30 retByte fnStack fnPre fnPost)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by dsimp [MachineRegs.readReg64]; exact hx0) hsp' (Nat.le_refl _) hfn ?_
  intro rb_ret hcs
  have hpc12 : (pl.atomAddr backtraceAtom.id + BitVec.ofNat 64 8) + 4#64 =
      pl.atomAddr backtraceAtom.id + BitVec.ofNat 64 12 := by
    rw [BitVec.add_assoc]; rfl
  rw [hpc12]
  dsimp only [exitCodeFnSpec]
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 8 = retByte) (by sep_frame)
  intro hret
  have hrb_sp : rb_ret.sp = rb.sp - 16#64 := hcs.sp_eq
  have hrb_x29 : rb_ret.x29 = rb.sp - 16#64 := hcs.x29_eq
  have hreg_norm :
      regsOwn rb_ret = regsOwn { rb_ret with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } := by
    congr 1; cases rb_ret; simp_all
  rw [hreg_norm]
  sym_steps
  sym_stack_free
  rw [show fnStack + 16 = 16 + fnStack by omega]
  sym_ret

@[fn_spec "_RINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace28___rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsgSBH4q8JdHO_13hashbrown_cli"]
theorem backtrace_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hsym : pl.symAddr backtraceSym = pl.atomAddr backtraceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr backtraceSym) ctx
      (backtraceSpec fnAddr retByte fnStack fnPre fnPost) := by
  rw [hsym]
  exact backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode hfn

section LangStartV5

open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

private theorem setWidth32_and_ff_eq (x : BitVec 64) :
    (BitVec.setWidth 32 x &&& 255#32) = (x.truncate 8).zeroExtend 32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.zeroExtend, BitVec.truncate]
  have h255 : ∀ (j : Nat) (hj : j < 32), (255#32)[j] = decide (j < 8) := by decide
  rw [h255 i hi]
  by_cases h8 : i < 8 <;> simp [h8]

/-- `lang_start` closure (`langStartClosureAtom`, 28 B) satisfies `langStartMainCallbackSpec`
    with `retCode = retByte.zeroExtend 32` and `mainStack = 32 + fnStack`. -/
theorem lang_start_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartClosureAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  have hven : ctx ⊢ AtomVeneersLoaded langStartClosureAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => by
        have hall : langStartClosureAtom.relocs.all (fun r =>
            (r.kind != .call26 && r.kind != .jump26) || r.offset == 0xc) = true := by decide
        have hmem := List.all_eq_true.mp hall r hr
        have hnot : (r.kind != .call26 && r.kind != .jump26) = false := by
          rcases hkind with h | h <;> rw [h] <;> rfl
        rw [hnot, Bool.false_or, beq_iff_eq] at hmem
        rw [hmem]; exact hven_bt
  have hbt := backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode_bt hfn
  let callees : List (Arm64ExtCallee onExit ctx langStartClosure_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.atomAddr backtraceAtom.id)
        (fun xs => ⌜xs.getD 0 0#64 = fnAddr⌝ ∗ fnPre)
        (fun _ rs => ⌜(rs.getD 0 0#64).truncate 8 = retByte⌝ ∗ fnPost)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl)
        hbt ]
  refine abiCallOk_of_midFn_ext 100 0 1 1 langStartClosure_l2 callees
    (langStartClosure_hints.frameSize + (16 + fnStack))
    (fun xs => ⌜xs.getD 0 0#64 = mainDataPtr⌝ ∗ ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
    (fun _ rs =>
      ⌜(rs.getD 0 0#64).truncate 32 = retByte.zeroExtend 32⌝ ∗
        ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      langStartClosure_lowerSoundWith onExit pl ctx envCtx (16 + fnStack)
        (fun d => Arm64ExtCallee.stackOf 100
          (langStartClosure_hints.frameSize + (16 + fnStack)) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [langStartClosure_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          dsimp only [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, backtraceSpec]
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [langStartClosure_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp only [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.resolveTarget_atom_zero]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun hx0 => ?_
        rw [hx0]
        prog_inline; intro ab _
        prog_steps_block
        prog_ext_call! => r0
        prog_steps_block
        dsimp only [matchGprList]
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        ipm enter as [[pure hret, hpost], hptr]
        ipm frame!
        rw [← hret]
        exact setWidth32_and_ff_eq r0)
    (hStack := by dsimp only [langStartClosure_hints, langStartMainCallbackSpec]; omega)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

end LangStartV5

@[fn_spec "_RNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsgSBH4q8JdHO_13hashbrown_cli"]
theorem lang_start_closure_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hsym : pl.symAddr langStartClosureSym = pl.atomAddr langStartClosureAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartClosureAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr langStartClosureSym) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  rw [hsym]
  exact lang_start_closure_atom_ok mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    hcode hcode_bt hven_bt hfn

section LangStartVtableShimV5

open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

/-- `FnOnce::call_once` vtable shim (`langStartVtableShimAtom`, 28 B) satisfies the identical
    `langStartMainCallbackSpec` contract. -/
theorem lang_start_vtable_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded langStartVtableShimAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr langStartVtableShimAtom.id) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  have hven : ctx ⊢ AtomVeneersLoaded langStartVtableShimAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => by
        have hall : langStartVtableShimAtom.relocs.all (fun r =>
            (r.kind != .call26 && r.kind != .jump26) || r.offset == 0xc) = true := by decide
        have hmem := List.all_eq_true.mp hall r hr
        have hnot : (r.kind != .call26 && r.kind != .jump26) = false := by
          rcases hkind with h | h <;> rw [h] <;> rfl
        rw [hnot, Bool.false_or, beq_iff_eq] at hmem
        rw [hmem]; exact hven_bt
  have hbt := backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode_bt hfn
  let callees : List (Arm64ExtCallee onExit ctx langStartVtableShim_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.atomAddr backtraceAtom.id)
        (fun xs => ⌜xs.getD 0 0#64 = fnAddr⌝ ∗ fnPre)
        (fun _ rs => ⌜(rs.getD 0 0#64).truncate 8 = retByte⌝ ∗ fnPost)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl)
        hbt ]
  refine abiCallOk_of_midFn_ext 100 0 1 1 langStartVtableShim_l2 callees
    (langStartVtableShim_hints.frameSize + (16 + fnStack))
    (fun xs => ⌜xs.getD 0 0#64 = mainDataPtr⌝ ∗ ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
    (fun _ rs =>
      ⌜(rs.getD 0 0#64).truncate 32 = retByte.zeroExtend 32⌝ ∗
        ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      langStartVtableShim_lowerSoundWith onExit pl ctx envCtx (16 + fnStack)
        (fun d => Arm64ExtCallee.stackOf 100
          (langStartVtableShim_hints.frameSize + (16 + fnStack)) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [langStartVtableShim_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          dsimp only [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, backtraceSpec]
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [langStartVtableShim_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp only [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.resolveTarget_atom_zero]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun hx0 => ?_
        rw [hx0]
        prog_inline; intro ab _
        prog_steps_block
        prog_ext_call! => r0
        prog_steps_block
        dsimp only [matchGprList]
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        ipm enter as [[pure hret, hpost], hptr]
        ipm frame!
        rw [← hret]
        exact setWidth32_and_ff_eq r0)
    (hStack := by dsimp only [langStartVtableShim_hints, langStartMainCallbackSpec]; omega)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

end LangStartVtableShimV5

@[fn_spec "_RNSNvYNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceuE9call_once6vtableCsgSBH4q8JdHO_13hashbrown_cli"]
theorem lang_start_vtable_shim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hsym : pl.symAddr langStartVtableShimSym = pl.atomAddr langStartVtableShimAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded langStartVtableShimAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr langStartVtableShimSym) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  rw [hsym]
  exact lang_start_vtable_shim_atom_ok mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    hcode hcode_bt hven_bt hfn

/-! ## 3. Uninitialized-`STDOUT` `lang_start_internal` via `VerifiedLibraries.RustStd.LangStartAt` -/

private theorem mmapAnonRwSpecAt_gib64 : mmapAnonRwSpecAt .gib64 = mmapAnonRwSpec := by
  unfold mmapAnonRwSpecAt mmapAnonRwSpec
  congr 1; funext rb
  simp only [VaGranularity.slotBytes, vaSlotsAt_gib64]

private theorem langStartMuslDeps_to_at_gib64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {tp auxvPtr : BitVec 64} {dqThr dqLibc dqAuxv dq1 dq2 : Dfrac}
    {thrByte : BitVec 8} {auxPairs : List (BitVec 64 × BitVec 64)}
    {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    (d : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2) :
    LangStartMuslDepsAt .gib64 onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2 where
  poll_ok := d.poll_ok
  signal_ok := d.signal_ok
  sysconf_ok := d.sysconf_ok
  sigaction_query_ok := d.sigaction_query_ok
  sigaction_set_ok := d.sigaction_set_ok
  sigaltstack_query_ok := d.sigaltstack_query_ok
  sigaltstack_set_ok := d.sigaltstack_set_ok
  sigaltstack_disable_ok := d.sigaltstack_disable_ok
  getauxval_ok := d.getauxval_ok
  mmap_ok := mmapAnonRwSpecAt_gib64 ▸ d.mmap_ok
  mprotect_ok := d.mprotect_ok
  munmap_ok := d.munmap_ok
  errno_ok := d.errno_ok

/-- `std::rt::lang_start_internal` on the uninitialized-`STDOUT` path (`Once = 3#32`,
    `StdoutPayloadZero pl`), delegating directly to
    `VerifiedLibraries.RustStd.lang_start_internal_uninit_ready_at_sym_ok .gib64`. -/
private theorem lang_start_internal_uninit_ready_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp)
    (hpl : RustStdPlacement pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hdeps : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr ctx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest)))) :
    AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
      (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPost postMainRest) := by
  have hls_code : ctx ⊢ langStartCodeCtx pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hst_code : ctx ⊢ stdoutCleanupUninitCodeCtx pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx, stdoutCleanupUninitCodeCtx]; sep_cancel)
  have hlk : StdoutCleanupUninitLinked pl :=
    { hpl.toLangStartLinked with
      stdout_bound48 := hpl.stdout_bound48
      ven_stdout_cl_out72 := hpl.ven_stdout_cl_out72
      ven_stdout_cl_once := hpl.ven_stdout_cl_once }
  intro rb cap hsp_al hcap
  let argsFrame : SepProp :=
    ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3
  have hmain_args : AbiCallOk onExit mainFnAddr ctx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainArgsEnvPre pl tp rb.x2 rb.x3 dqLse dqPanic dqLibc dq1 dq2 lseFlag
          stdinBytes e1 e2 P_main)
        (langStartMainArgsUninitPost pl tp rb.x2 rb.x3 dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest))) := by
    refine AbiCallOk.conseq (Nat.le_refl mainStack) (fun r => ?_) (fun r r' => ?_)
      (AbiCallOk.frame argsFrame hmain)
    · dsimp only [AbiSpec.frame, langStartMainCallbackSpec, langStartMainArgsEnvPre, argsFrame]
      sep_perm
    · dsimp only [AbiSpec.frame, langStartMainCallbackSpec, langStartMainArgsUninitPost, argsFrame]
      sep_perm
  have hat := lang_start_internal_uninit_ready_at_sym_ok .gib64 tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr rb.x2 rb.x3 retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
    dropGlueStack P_main lineWriterPost postMainRest hlk hls_code hst_code hlse
    (langStartMuslDeps_to_at_gib64 hdeps) hmain_args rb cap hsp_al hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hat)
  · dsimp only [langStartInternalSpec, langStartInternalAtSpec, langStartEntryPre,
      langStartEntryPreAt]
    rw [vaSlotsAt_gib64]
    ipm enter as [hctx, hregs, hstk, [pure hp, hrest]]
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    ipm frame [hctx, hregs, hstk, hrest]
    ipm goal pure
    exact ⟨h1, h2, rfl, rfl, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · intro pc'
    dsimp only [langStartInternalSpec, langStartInternalAtSpec, langStartExitPostCommon,
      langStartExitPostAtCommon]
    exact Entails.rfl

/-! ## 4. C-ABI Entrypoint `main` (`hashbrownMainSpec` & `main_sym_ok`) -/

/-- Total stack requirement for C `main` (`32` B frame + `std::rt::lang_start_internal`). -/
abbrev hashbrownCMainStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : Nat :=
  32 + (256 + Nat.max 544
    (Nat.max (32 + rustMainStackNeed m ta rs)
      (192 + Nat.max (48 + Nat.max 144 rs.deallocStackNeed) 304)))

/-- End-to-end AAPCS64 contract for C `main(argc, argv) -> i32` (`mainAtom`, 64 B):
    initializes the Rust runtime via `lang_start_internal`, invokes `hashbrown_cli::main` through
    the vtable closure + `__rust_begin_short_backtrace`, flushes/cleans up `Stdout` across both
    `cliFinalSc origStdin = false` and `cliFinalSc origStdin = true`, and returns
    `rb'.x0 = (cliExitByte origStdin).zeroExtend 64`. -/
@[expose] def hashbrownMainSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp auxvPtr : BitVec 64)
    (dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin outInit errInit : List (BitVec 8)) (e1 e2 : FdEntry)
    (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := hashbrownCMainStackNeed m ta rs
  pre := fun _ =>
    ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdinStream origStdin ∗
    stdoutStream outInit ∗
    stderrStream errInit ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2 ∗
    sigActionsOwn (fun _ => {}) ∗
    sigMaskOwn 0#64 ∗
    sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2 ∗
    ta.InitHeap 0 physInit slotsInit
  post := fun rb rb' =>
    ∃ₛ base : BitVec 64,
      ⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      langStartUnixPostGlobals pl tp base ((rb.x0.truncate 32).signExtend 64) rb.x1
        dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      langStartSigActionsPost ∗
      sigMaskOwn 0#64 ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗
      StdinInstanceReady pl m ∗
      stdoutReentrantLockUnlocked pl ∗
      stdoutLineWriterCleaned pl ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
      stdinStream [] ∗
      stdoutStream (outInit ++ cliFinalOut origStdin) ∗
      stderrStream (errInit ++ cliFinalErr origStdin) ∗
      fdOwn 1#64 dq1 e1 ∗
      fdOwn 2#64 dq2 e2 ∗
      m.Heap (Pure.hashbrownNetBudget origStdin.length) 64

private theorem cliExitByte_eq_zero_or_one (stdin : List (BitVec 8)) :
    cliExitByte stdin = 0#8 ∨ cliExitByte stdin = 1#8 := by
  unfold cliExitByte
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem cliExitByte_zeroExtend64_truncate8 (stdin : List (BitVec 8)) :
    ((cliExitByte stdin).zeroExtend 64).truncate 8 = cliExitByte stdin := by
  rcases cliExitByte_eq_zero_or_one stdin with h | h <;> simp [h]

private theorem cliExitByte_zeroExtend32_signExtend64 (stdin : List (BitVec 8)) :
    ((cliExitByte stdin).zeroExtend 32).signExtend 64 = (cliExitByte stdin).zeroExtend 64 := by
  rcases cliExitByte_eq_zero_or_one stdin with h | h <;> simp [h]

private def cMainCallSpec (pl : LinkPlacement)
    (tp auxvPtr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat) (P_user lineWriterPost postUserRest : SepProp) : CallSpec :=
  CallSpec.fn2 (32 + (256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))))
    (pre := fun _ _ =>
      ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
        (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
        (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
        auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
      ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
      physMem (altStackTotalPgLen auxPairs) ∗
      vaSlots 2 ∗ P_user)
    (post := fun x0 x1 r0 => ∃ₛ base : BitVec 64,
      ⌜r0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      langStartUnixPostGlobals pl tp base ((x0.truncate 32).signExtend 64) x1
        dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗
      stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postUserRest)

section CMainV5

open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

private theorem shl32_sshiftRight32_eq_sxtw (x : BitVec 64) :
    (x <<< 32).sshiftRight 32 = (x.truncate 32).signExtend 64 := by
  ext i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_signExtend, BitVec.truncate, BitVec.msb_eq_getLsbD_last]
  by_cases h32 : i < 32
  · have hlt : 32 + i < 64 := by omega
    have hge : ¬ (32 + i < 32) := by omega
    have hsub : 32 + i - 32 = i := by omega
    simp [h32, hlt, hge, hsub, BitVec.getLsbD_eq_getElem hi]
  · have hge : ¬ (32 + i < 64) := by omega
    simp [h32, hge]

private def langStartInternalAnyPtrSpec (pl : LinkPlacement)
    (tp auxvPtr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat) (P_user lineWriterPost postUserRest : SepProp) : AbiSpec where
  stackNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  pre := fun rb =>
    langStartEntryPre pl rb tp auxvPtr rb.x0
      (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id)
      dqLse dqThr dqLibc dqAuxv .discarded .discarded dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs stdinBytes e1 e2
      (ptsToU64 rb.x0 .full (pl.symAddr rustMainSym) ∗ P_user)
  post := fun rb rb' => ∃ₛ base : BitVec 64,
    langStartExitPostCommon pl rb rb' tp auxvPtr
      (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id) base retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv .discarded .discarded dqPanic dqRoot dqPoison
      lseFlag thrByte auxPairs
      (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
        (ptsToU64 rb.x0 .full (pl.symAddr rustMainSym) ∗ postUserRest))

private theorem c_main_of_lang_start_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (tp auxvPtr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat) (P_user lineWriterPost postUserRest : SepProp)
    (hcode_main : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hvtab_ro : ctx ⊢ RODataAtomLoaded langStartVtableDataAtom pl)
    (hcl_vtab :
      ctx ⊢ ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded
        (pl.atomAddr rtCleanupClosureAtom.id))
    (hven_ls : pl.veneerAt mainAtom.id 0x30 = none)
    (hls : ∀ mainDataPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
        (langStartInternalSpec pl tp auxvPtr mainDataPtr
          (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id)
          retCode dqTidOut dqLse dqThr dqLibc dqAuxv .discarded .discarded dqOnce
          dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
          mainStack dropGlueStack
          (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
          lineWriterPost
          (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest))) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (cMainCallSpec pl tp auxvPtr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce
        dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
        mainStack dropGlueStack P_user lineWriterPost postUserRest).toAbiSpec := by
  have hven : ctx ⊢ AtomVeneersLoaded mainAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => by
        have hall : mainAtom.relocs.all (fun r =>
            (r.kind != .call26 && r.kind != .jump26) || r.offset == 0x30) = true := by decide
        have hmem := List.all_eq_true.mp hall r hr
        have hnot : (r.kind != .call26 && r.kind != .jump26) = false := by
          rcases hkind with h | h <;> rw [h] <;> rfl
        rw [hnot, Bool.false_or, beq_iff_eq] at hmem
        rw [hmem]; exact hven_ls
  let lsNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  have hlsAny :
      AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
        (langStartInternalAnyPtrSpec pl tp auxvPtr retCode
          dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
          P_user lineWriterPost postUserRest) :=
    AbiCallOk.def_iff.mpr fun rb cap hsp hcap =>
      AbiCallOk.def_iff.mp (hls rb.x0) rb cap hsp hcap
  let prePure : Prop :=
    (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
    (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
    auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64
  let preCore : SepProp :=
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
    ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2 ∗ P_user
  let postCore (base argc argv r0 : BitVec 64) : SepProp :=
    ⌜r0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    langStartUnixPostGlobals pl tp base argc argv dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
    ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗
    stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postUserRest
  let vtabSlot : SepProp :=
    ptsToU64 (pl.atomAddr langStartVtableDataAtom.id + 40#64) .discarded
      (pl.atomAddr langStartClosureAtom.id)
  let clVtabSlot : SepProp :=
    ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded
      (pl.atomAddr rtCleanupClosureAtom.id)
  let callees : List (Arm64ExtCallee onExit ctx cMain_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 2 1 5 1 (pl.symAddr langStartInternalSym)
        (fun xs => match xs with
          | [x0, x1, _x2, _x3, x4] =>
              ⌜x1 = pl.atomAddr langStartVtableDataAtom.id ∧ x4.truncate 32 = 0#32 ∧
                (pl.atomAddr langStartVtableDataAtom.id + 40#64).toNat % 8 = 0 ∧ prePure⌝ ∗
              vtabSlot ∗ clVtabSlot ∗ preCore ∗
              ptsTo x0 .full (leBytes64 (pl.symAddr rustMainSym))
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [x0, _x1, x2, x3, _x4], [r0] =>
              ∃ₛ base : BitVec 64,
                postCore base x2 x3 r0 ∗ vtabSlot ∗ clVtabSlot ∗
                ptsTo x0 .full (leBytes64 (pl.symAddr rustMainSym))
          | _, _ => ⌜False⌝)
        (fun rb => by
          dsimp only [aapcs64GprVals, langStartInternalAnyPtrSpec, langStartEntryPre,
            prePure, preCore, vtabSlot, clVtabSlot, ptsToU64]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
          refine pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ?_
          sep_perm)
        (fun rb rb' => by
          dsimp only [aapcs64GprVals, langStartInternalAnyPtrSpec, langStartExitPostCommon,
            postCore, vtabSlot, clVtabSlot, ptsToU64]
          apply sepExists_mono; intro base
          sep_perm)
        hlsAny ]
  let extraSymAddr (s : SymId) : BitVec 64 :=
    match cMain_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64
  have hNodup : (callees.map (·.sym)).Nodup := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hSelfNotIn : (100 : SymId) ∉ callees.map (·.sym) := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hEntryCc : cMain_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 100) (entryCcId := 0) (entryAddr := pl.atomAddr mainAtom.id)
    (entryStack := cMain_hints.frameSize + lsNeed)
    (cc := aapcs64CallConv 2 1 0 0 false)
    (fn := cMain_l2)
    (abPred := FrameChunksAbLayout cMain_hints.frameSize cMain_hints.chunks)
    (callees := callees) (extraSymAddr := extraSymAddr)
    hEntryCc hNodup hSelfNotIn
    (fun envCtx hSym _ _ hEnvCalls =>
      cMain_lowerSoundWith onExit pl ctx envCtx lsNeed
        (fun d => Arm64ExtCallee.stackOf 100 (cMain_hints.frameSize + lsNeed) callees d.sym)
        hcode_main hven
        (by
          intro d hd
          simp only [cMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          dsimp only [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
            langStartInternalAnyPtrSpec, lsNeed]
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero,
              langStartInternalSym]⟩))
        (by
          intro d hd
          rw [hSym]
          simp only [cMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              extraSymAddr, cMain_hints]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 100) (ccId := 0) (nArgs := 2) (nRets := 1)
    (tp := 0#64)
    (abiSpec := (cMainCallSpec pl tp auxvPtr retCode dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce
      dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
      mainStack dropGlueStack P_user lineWriterPost postUserRest).toAbiSpec)
    hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by
      have hst : Arm64ExtCallee.stackOf 100 (cMain_hints.frameSize + lsNeed) callees 100 =
          cMain_hints.frameSize + lsNeed := by
        simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk]
      rw [hst]
      dsimp only [cMain_hints, cMainCallSpec, CallSpec.toAbiSpec, CallSpec.fn2, CallSig.c, lsNeed]
      omega)
    (fun _ => ⌜prePure⌝ ∗ preCore)
    (fun xs rs => ∃ₛ base : BitVec 64,
      postCore base (((xs.getD 0 0#64).truncate 32).signExtend 64) (xs.getD 1 0#64)
        (rs.getD 0 0#64))
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [x0, x1] =>
        have hctx_extract : ctx ⊢
            ⌜(pl.atomAddr langStartVtableDataAtom.id + 40#64).toNat % 8 = 0⌝ ∗
            vtabSlot ∗ clVtabSlot := by
          ipm enter as [pers hctx]
          ipm have [pure hvtab_al, pers hvtab_fn] borrowing hctx by
            Entails.trans hvtab_ro (langStartVtable_fn_slot pl)
          ipm have pers hcl_fn borrowing hctx by hcl_vtab
          ipm frame!
        refine Entails.trans (sepConj_mono_left _ hctx_extract) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hvtab_al => ?_
        refine Entails.trans (Q := ⌜prePure⌝ ∗ (vtabSlot ∗ clVtabSlot ∗ preCore)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hpre => ?_
        prog_inline; intro ab _
        have hMid : midAllocaRes instIpmLogicAtomSep cMain_l2.allocas ab =
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
        conv => lhs; rw [hMid]
        prog_alloca_split (ab 0) into [8, 8]
        prog_steps_block
        have hSymMain :
            (progArch arm64V4Arch .erased
              (Arm64ExtCallee.progOf 100 0 cMain_l2
                (FrameChunksAbLayout cMain_hints.frameSize cMain_hints.chunks))
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr mainAtom.id) callees extraSymAddr)
              { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr mainAtom.id) callees extraSymAddr) 0 =
              pl.symAddr rustMainSym := by
          change pl.resolveTarget (.sym rustMainSym false) 0 = pl.symAddr rustMainSym
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
        have hSymVtab :
            (progArch arm64V4Arch .erased
              (Arm64ExtCallee.progOf 100 0 cMain_l2
                (FrameChunksAbLayout cMain_hints.frameSize cMain_hints.chunks))
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr mainAtom.id) callees extraSymAddr)
              { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr mainAtom.id) callees extraSymAddr) 1 =
              pl.atomAddr langStartVtableDataAtom.id := by
          change pl.resolveTarget (.atom langStartVtableDataAtom.id 0) 0 =
            pl.atomAddr langStartVtableDataAtom.id
          exact LinkPlacement.resolveTarget_atom_zero pl _
        dsimp only [Val.encodeLE, Val.as64, preCore, vtabSlot, clVtabSlot]
        rw [hSymMain, hSymVtab, shl32_sshiftRight32_eq_sxtw]
        prog_ext_call! => r0
        prog_steps_block
        simp only [sepExists_sepConj_left]
        apply sepExists_elim; intro base
        prog_reclaim
        dsimp only [matchGprList]
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine Entails.trans ?_ (sepExists_intro _ base)
        dsimp only [vtabSlot, clVtabSlot]
        sep_cancel)
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr mainAtom.id) callees extraSymAddr).symAddr 100 =
        pl.atomAddr mainAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
      Arm64ExtCallee.ofAbiCallOk]
  rwa [hEntryAddr] at hRes

end CMainV5

@[fn_spec "main"]
theorem main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp auxvPtr : BitVec 64)
    (dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin outInit errInit : List (BitVec 8)) (e1 e2 : FdEntry)
    (physInit slotsInit : Nat)
    (hpl : HashbrownMainPlacement pl)
    (hpl_rs : RustStdPlacement pl)
    (hmusl : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs origStdin e1 e2)
    (hmain_code : ctx ⊢ HashbrownMainCodeCtx pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hrust_main : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
      (rustMainSpec pl m ta rs tp 1#64 dqCap .discarded .full dqLse dqPanic lseFlag
        origStdin outInit errInit physInit slotsInit)) :
    AbiCallOk onExit (pl.symAddr "main") ctx
      (hashbrownMainSpec pl m ta rs tp auxvPtr
        dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs origStdin outInit errInit e1 e2 physInit slotsInit) := by
  rw [hpl.sym_main]
  have hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcode_cl : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcode_cm : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hvtab_ro : ctx ⊢ RODataAtomLoaded langStartVtableDataAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcl_vtab := Entails.trans hrs rs.cleanup_vtable_slot
  let rmNeed := rustMainStackNeed m ta rs
  let netBudget := Pure.hashbrownNetBudget origStdin.length
  let outAfter := outInit ++ cliFinalOut origStdin
  let errAfter := errInit ++ cliFinalErr origStdin
  let retByte := cliExitByte origStdin
  let retCode := retByte.zeroExtend 32
  let P_user :=
    RWDataAtomInit stdinInstanceAtom pl ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdoutStream outInit ∗
    stderrStream errInit ∗
    ta.InitHeapCore 0 physInit slotsInit
  let lineWriterPost := m.HeapCore netBudget 64 ∗ stdoutStream outAfter
  let postUserRest :=
    StdinInstanceReady pl m ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdinStream [] ∗
    stderrStream errAfter ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  let fnFrame :=
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
  let fnPre :=
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    ErrnoOwn ∗ stdinStream origStdin ∗ P_user ∗ fnFrame
  have hbase_call : ∀ (hstdin_len : origStdin.length ≤ HashbrownCliMaxStdin)
      (hphys_in : hashbrownMainPhysNeed origStdin.length ≤ physInit)
      (hslots_in : hashbrownMainSlotsNeed ≤ slotsInit)
      (htp_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0),
      AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
        (hashbrownMainSpec pl m ta rs tp auxvPtr
          dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs origStdin outInit errInit e1 e2 physInit slotsInit) := by
    intro hstdin_len hphys_in hslots_in htp_al
    have hinvs : StdoutCliInvs pl tp 1#64 :=
      { stdout_nonnull := hpl.stdout_nonnull
        tid_nonnull := by decide
        tls_align := htp_al }
    have hrust_framed := AbiCallOk.frame fnFrame hrust_main
    have hpre_rust : ∀ r, (exitCodeFnSpec retByte rmNeed fnPre emp).pre r ⊢
        ((rustMainSpec pl m ta rs tp 1#64 dqCap .discarded .full dqLse dqPanic lseFlag
          origStdin outInit errInit physInit slotsInit).frame fnFrame).pre r := fun _ => by
      dsimp only [AbiSpec.frame, exitCodeFnSpec, rustMainSpec, fnPre, P_user, StdoutCliEnv,
        stdinGlobalPanicCountSym, globalPanicCountSym]
      rw [show StdoutCliOwn pl m true outInit =
            RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outInit from rfl,
        ta.initHeap_eq_errno_sep 0 physInit slotsInit]
      ipm enter as [h1, h2, h3, h4, h5, h6, [hp1, hp2, hp3, hp4, hp5, hp6, hp7], hfr]
      ipm frame!
    have hc := c_main_of_lang_start_ok tp auxvPtr retCode
      .full dqLse dqThr dqLibc dqAuxv .full dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs origStdin e1 e2
      (32 + rmNeed) (48 + Nat.max 144 rs.deallocStackNeed)
      P_user lineWriterPost postUserRest
      hcode_cm hvtab_ro hcl_vtab hpl.ven_c_main_ls
      (fun mainDataPtr => by
        cases hsc : cliFinalSc origStdin
        · -- `cliFinalSc origStdin = false`: `STDOUT` initialized during `rustMainSym`
          let fnPost :=
            langStartMainInitPost pl tp .full dqLse .full dqPanic dqLibc lseFlag
              (StdoutLineWriterReady pl m [] ∗ m.HeapCore netBudget 64 ∗ stdoutStream outAfter)
              postUserRest
          have hfn_ok : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
              (exitCodeFnSpec retByte rmNeed fnPre fnPost) := by
            refine AbiCallOk.conseq (Nat.le_refl rmNeed) hpre_rust (fun _ rb' => ?_) hrust_framed
            dsimp only [AbiSpec.frame, exitCodeFnSpec, rustMainSpec, fnPost, langStartMainInitPost,
              postUserRest, fnFrame, StdoutCliEnv, stdinGlobalPanicCountSym, globalPanicCountSym,
              netBudget, outAfter, errAfter, retByte]
            rw [hsc,
              show StdoutCliOwn pl m false (outInit ++ cliFinalOut origStdin) =
                StdoutInstanceReady pl m [] ∗ stdoutStream (outInit ++ cliFinalOut origStdin) from rfl,
              m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
            ipm enter as [[pure h0, h1, [h2, h3, h4, h5], [h6, h7], h8, h9, h10, h11, h12, h13], [hf1, hf2, hf3]]
            ipm have [_, hs1, hs2, hs3, hs4] consuming h6 by stdoutReady_to_cleanup pl m []
            ipm frame!
            rw [h0]; exact cliExitByte_zeroExtend64_truncate8 origStdin
          have hclos := lang_start_closure_atom_ok mainDataPtr (pl.symAddr rustMainSym) .full
            retByte rmNeed fnPre fnPost hcode_cl hcode_bt hpl.ven_closure_bt hfn_ok
          have hclos' : AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
              (langStartMainCallbackSpec mainDataPtr retCode (32 + rmNeed)
                (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag origStdin e1 e2
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user))
                (langStartMainInitPost pl tp .full dqLse .full dqPanic dqLibc lseFlag
                  (StdoutLineWriterReady pl m [] ∗ m.HeapCore netBudget 64 ∗ stdoutStream outAfter)
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest))) := by
            refine AbiCallOk.conseq (Nat.le_refl (32 + rmNeed)) (fun _ => ?_) (fun _ _ => ?_) hclos
            · dsimp only [langStartMainCallbackSpec, langStartMainEnvPre, fnPre, fnFrame]
              sep_perm
            · dsimp only [langStartMainCallbackSpec, langStartMainInitPost, fnPost, retCode]
              sep_perm
          have hls0 := rs.lang_start_internal_ok hrs tp auxvPtr mainDataPtr
            (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id) retCode
            .full dqLse dqThr dqLibc dqAuxv .discarded .discarded .full dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs origStdin [] outAfter e1 e2
            (32 + rmNeed) netBudget 64
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)
            hlse hmusl hclos'
          rw [List.append_nil] at hls0
          exact hls0
        · -- `cliFinalSc origStdin = true`: `STDOUT` never initialized during `rustMainSym`
          let fnPost :=
            langStartMainUninitPost pl tp .full dqLse dqPanic dqLibc lseFlag
              (StdoutPayloadZero pl) (lineWriterPost ∗ postUserRest)
          have hfn_ok : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
              (exitCodeFnSpec retByte rmNeed fnPre fnPost) := by
            refine AbiCallOk.conseq (Nat.le_refl rmNeed) hpre_rust (fun _ rb' => ?_) hrust_framed
            dsimp only [AbiSpec.frame, exitCodeFnSpec, rustMainSpec, fnPost, langStartMainUninitPost,
              lineWriterPost, postUserRest, fnFrame, StdoutCliEnv, stdinGlobalPanicCountSym,
              globalPanicCountSym, netBudget, outAfter, errAfter, retByte]
            rw [hsc,
              show StdoutCliOwn pl m true (outInit ++ cliFinalOut origStdin) =
                RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream (outInit ++ cliFinalOut origStdin) from rfl,
              m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
            ipm enter as [[pure h0, h1, [h2, h3, h4, h5], [h6, h7], h8, h9, h10, h11, h12, h13], [hf1, hf2, hf3]]
            ipm have [_, hs1, hs2, hs3] consuming h6 by stdoutGlobal_rwInit_split pl
            ipm frame!
            rw [h0]; exact cliExitByte_zeroExtend64_truncate8 origStdin
          have hclos := lang_start_closure_atom_ok mainDataPtr (pl.symAddr rustMainSym) .full
            retByte rmNeed fnPre fnPost hcode_cl hcode_bt hpl.ven_closure_bt hfn_ok
          have hclos' : AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
              (langStartMainCallbackSpec mainDataPtr retCode (32 + rmNeed)
                (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag origStdin e1 e2
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user))
                (langStartMainUninitPost pl tp .full dqLse dqPanic dqLibc lseFlag
                  (StdoutPayloadZero pl)
                  (lineWriterPost ∗
                    (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)))) := by
            refine AbiCallOk.conseq (Nat.le_refl (32 + rmNeed)) (fun _ => ?_) (fun _ _ => ?_) hclos
            · dsimp only [langStartMainCallbackSpec, langStartMainEnvPre, fnPre, fnFrame]
              sep_perm
            · dsimp only [langStartMainCallbackSpec, langStartMainUninitPost, fnPost, retCode]
              sep_perm
          exact lang_start_internal_uninit_ready_sym_ok tp auxvPtr mainDataPtr
            (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id) retCode
            .full dqLse dqThr dqLibc dqAuxv .discarded .discarded dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs origStdin e1 e2
            (32 + rmNeed) (48 + Nat.max 144 rs.deallocStackNeed)
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
            lineWriterPost
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)
            hpl_rs hrs_code hlse hmusl hclos')
    refine AbiCallOk.conseq (Nat.le_refl (hashbrownCMainStackNeed m ta rs))
      (fun _ => ?_) (fun rb rb' => ?_) hc
    · dsimp only [hashbrownMainSpec, cMainCallSpec, CallSpec.toAbiSpec, CallSpec.fn2, P_user]
      rw [ta.initHeap_eq_errno_sep 0 physInit slotsInit]
      apply pure_sepConj_elim_left
      rintro ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ ?_
      sep_perm
    · change (∃ₛ base : BitVec 64,
        ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
          base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
        tpidrOwn .discarded tp ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        langStartUnixPostGlobals pl tp base ((rb.x0.truncate 32).signExtend 64) rb.x1
          dqPanic dqRoot dqPoison ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
        ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
        sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
        physMem (altStackTotalPgLen auxPairs - 4096) ∗
        stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ postUserRest) ⊢ _
      dsimp only [hashbrownMainSpec, lineWriterPost, postUserRest,
        netBudget, outAfter, errAfter, retCode, retByte]
      apply sepExists_mono; intro base
      rw [cliExitByte_zeroExtend32_signExtend64 origStdin,
        m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
      sep_perm
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hashbrownMainSpec]
  apply Reaches.assert_pure
    (φ := (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit)
    (by sep_frame)
  rintro ⟨htp_al, hstdin_len, hphys_in, hslots_in⟩
  exact hbase_call hstdin_len hphys_in hslots_in htp_al rb _ hsp (Nat.le_refl _)

end CaseStudies.Hashbrown.Proofs.V2

end
