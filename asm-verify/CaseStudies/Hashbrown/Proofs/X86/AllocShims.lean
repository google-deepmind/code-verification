/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs

import CaseStudies.Hashbrown.Generated.X86.HbAllocShimCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proofs of Rust Allocator Shims (`CaseStudies.Hashbrown.Proofs.X86.AllocShims`)

Verifies all 5 compiler-generated Rust allocator shims in `HashbrownX86Atoms`:
- `__rust_no_alloc_shim_is_unstable_v2` (1-insn `ret`),
- `__rust_alloc`, `__rust_dealloc`, `__rust_realloc`, `__rust_alloc_zeroed` (1-insn `jmp rel32`
  tail-call forwarders to `__rdl_alloc`, `__rdl_dealloc`, `__rdl_realloc`, `__rdl_alloc_zeroed`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbAllocShimCerts
open scoped X86.SepNotation

private theorem envGetList_rev6 {args : List Val} (h : args.length = 6) :
    envGetList args.reverse [5, 4, 3, 2, 1, 0] = args := by
  match args, h with
  | [a0, a1, a2, a3, a4, a5], _ => rfl

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

public section

/-- ProofLib V5 proof of `__rust_no_alloc_shim_is_unstable_v2` (1-insn `ret`). -/
theorem rustNoAllocShim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr rustNoAllocShimAtom.id) ctx
      { cc := sysv6Cc, stackNeed := 2048, tls := tls, spec := rustNoAllocShimV4Spec } := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr rustNoAllocShimAtom.id
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 2048, tls := tls }
  let P : MidProg := MidProg.empty.add 0
    rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc
      (fun _ _ _ _ => rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2LowerCert
        (calleeStack := env.stackOf) (X86AtomEnvOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [rustNoAllocShimV4Spec]
  refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  prog_steps
  exact X86.pure_intro ⟨_, rfl⟩

/-- Generic tail-call forwarding proof for `__rust_alloc` → `__rdl_alloc`. -/
theorem rustAllocShim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (spec : V4CallSpec X86.SepProp) (stackNeed : Nat) (hStack : stackNeed ≤ 2048)
    (hPre6 : ∀ args, args.length ≠ 6 → spec.pre args = ⌜False⌝)
    (hCode : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDef : pl.isUndefWeakTarget (.sym rdlAllocSym false) = false)
    (hRdl : FnSpecAt runCfg (pl.symAddr rdlAllocSym) ctx
      { cc := sysv6Cc, stackNeed := stackNeed, tls := tls, spec := spec }) :
    FnSpecAt runCfg (pl.atomAddr rustAllocShimAtom.id) ctx
      { cc := sysv6Cc, stackNeed := 2048, tls := tls, spec := spec } := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr rustAllocShimAtom.id else pl.symAddr rdlAllocSym
      calls := fun s cId sp => s = 1 ∧ cId = ccSysv6 ∧ sp = spec
      callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else stackNeed, tls := tls }
  let P : MidProg := MidProg.empty.add 0 rNvCs1njKG4L9aB3_7_rustc12_rust_allocCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk; cases hLk; exact hRdl
    · exact rNvCs1njKG4L9aB3_7_rustc12_rust_allocLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc12_rust_allocCert, List.mem_singleton] at hc
            subst hc; exact ⟨hDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc12_rust_allocCert, List.mem_singleton] at hc
            subst hc; simpa [env, rNvCs1njKG4L9aB3_7_rustc12_rust_allocCert] using hStack
          dataRefAddrs := fun _ hd => by simp [rNvCs1njKG4L9aB3_7_rustc12_rust_allocCert] at hd }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  by_cases h6 : args.length = 6
  · refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    refine wpProgTerm_tailCall_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 1) (cc := ccSysv6)
      (spec := spec) (F := X86.emp)
      (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]) ⟨rfl, rfl, rfl⟩
      (by change _ ⊢ (_ ∗ _); norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; sep_perm)
      (fun _ => by change (_ ∗ _) ⊢ _; norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; exact X86.sepConj_elim_left _ _)
  · rw [hPre6 args h6]; exact X86.pure_elim False.elim

/-- Generic tail-call forwarding proof for `__rust_dealloc` → `__rdl_dealloc`. -/
theorem rustDeallocShim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (spec : V4CallSpec X86.SepProp) (stackNeed : Nat) (hStack : stackNeed ≤ 2048)
    (hPre6 : ∀ args, args.length ≠ 6 → spec.pre args = ⌜False⌝)
    (hCode : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDef : pl.isUndefWeakTarget (.sym rdlDeallocSym false) = false)
    (hRdl : FnSpecAt runCfg (pl.symAddr rdlDeallocSym) ctx
      { cc := sysv6Cc, stackNeed := stackNeed, tls := tls, spec := spec }) :
    FnSpecAt runCfg (pl.atomAddr rustDeallocShimAtom.id) ctx
      { cc := sysv6Cc, stackNeed := 2048, tls := tls, spec := spec } := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr rustDeallocShimAtom.id else pl.symAddr rdlDeallocSym
      calls := fun s cId sp => s = 1 ∧ cId = ccSysv6 ∧ sp = spec
      callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else stackNeed, tls := tls }
  let P : MidProg := MidProg.empty.add 0 rNvCs1njKG4L9aB3_7_rustc14_rust_deallocCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk; cases hLk; exact hRdl
    · exact rNvCs1njKG4L9aB3_7_rustc14_rust_deallocLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc14_rust_deallocCert, List.mem_singleton] at hc
            subst hc; exact ⟨hDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc14_rust_deallocCert, List.mem_singleton] at hc
            subst hc; simpa [env, rNvCs1njKG4L9aB3_7_rustc14_rust_deallocCert] using hStack
          dataRefAddrs := fun _ hd => by simp [rNvCs1njKG4L9aB3_7_rustc14_rust_deallocCert] at hd }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  by_cases h6 : args.length = 6
  · refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    refine wpProgTerm_tailCall_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 1) (cc := ccSysv6)
      (spec := spec) (F := X86.emp)
      (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]) ⟨rfl, rfl, rfl⟩
      (by change _ ⊢ (_ ∗ _); norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; sep_perm)
      (fun _ => by change (_ ∗ _) ⊢ _; norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; exact X86.sepConj_elim_left _ _)
  · rw [hPre6 args h6]; exact X86.pure_elim False.elim

/-- Generic tail-call forwarding proof for `__rust_realloc` → `__rdl_realloc`. -/
theorem rustReallocShim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (spec : V4CallSpec X86.SepProp) (stackNeed : Nat) (hStack : stackNeed ≤ 2048)
    (hPre6 : ∀ args, args.length ≠ 6 → spec.pre args = ⌜False⌝)
    (hCode : ctx ⊢ CodeAtomLoaded rustReallocShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDef : pl.isUndefWeakTarget (.sym rdlReallocSym false) = false)
    (hRdl : FnSpecAt runCfg (pl.symAddr rdlReallocSym) ctx
      { cc := sysv6Cc, stackNeed := stackNeed, tls := tls, spec := spec }) :
    FnSpecAt runCfg (pl.atomAddr rustReallocShimAtom.id) ctx
      { cc := sysv6Cc, stackNeed := 2048, tls := tls, spec := spec } := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr rustReallocShimAtom.id else pl.symAddr rdlReallocSym
      calls := fun s cId sp => s = 1 ∧ cId = ccSysv6 ∧ sp = spec
      callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else stackNeed, tls := tls }
  let P : MidProg := MidProg.empty.add 0 rNvCs1njKG4L9aB3_7_rustc14_rust_reallocCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk; cases hLk; exact hRdl
    · exact rNvCs1njKG4L9aB3_7_rustc14_rust_reallocLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc14_rust_reallocCert, List.mem_singleton] at hc
            subst hc; exact ⟨hDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc14_rust_reallocCert, List.mem_singleton] at hc
            subst hc; simpa [env, rNvCs1njKG4L9aB3_7_rustc14_rust_reallocCert] using hStack
          dataRefAddrs := fun _ hd => by simp [rNvCs1njKG4L9aB3_7_rustc14_rust_reallocCert] at hd }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  by_cases h6 : args.length = 6
  · refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    refine wpProgTerm_tailCall_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 1) (cc := ccSysv6)
      (spec := spec) (F := X86.emp)
      (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]) ⟨rfl, rfl, rfl⟩
      (by change _ ⊢ (_ ∗ _); norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; sep_perm)
      (fun _ => by change (_ ∗ _) ⊢ _; norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; exact X86.sepConj_elim_left _ _)
  · rw [hPre6 args h6]; exact X86.pure_elim False.elim

/-- Generic tail-call forwarding proof for `__rust_alloc_zeroed` → `__rdl_alloc_zeroed`. -/
theorem rustAllocZeroedShim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (spec : V4CallSpec X86.SepProp) (stackNeed : Nat) (hStack : stackNeed ≤ 2048)
    (hPre6 : ∀ args, args.length ≠ 6 → spec.pre args = ⌜False⌝)
    (hCode : ctx ⊢ CodeAtomLoaded rustAllocZeroedShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDef : pl.isUndefWeakTarget (.sym rdlAllocZeroedSym false) = false)
    (hRdl : FnSpecAt runCfg (pl.symAddr rdlAllocZeroedSym) ctx
      { cc := sysv6Cc, stackNeed := stackNeed, tls := tls, spec := spec }) :
    FnSpecAt runCfg (pl.atomAddr rustAllocZeroedShimAtom.id) ctx
      { cc := sysv6Cc, stackNeed := 2048, tls := tls, spec := spec } := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr rustAllocZeroedShimAtom.id else pl.symAddr rdlAllocZeroedSym
      calls := fun s cId sp => s = 1 ∧ cId = ccSysv6 ∧ sp = spec
      callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else stackNeed, tls := tls }
  let P : MidProg := MidProg.empty.add 0 rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk; cases hLk; exact hRdl
    · exact rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedCert, List.mem_singleton] at hc
            subst hc; exact ⟨hDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedCert, List.mem_singleton] at hc
            subst hc; simpa [env, rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedCert] using hStack
          dataRefAddrs := fun _ hd => by simp [rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedCert] at hd }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  by_cases h6 : args.length = 6
  · refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    refine wpProgTerm_tailCall_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 1) (cc := ccSysv6)
      (spec := spec) (F := X86.emp)
      (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]) ⟨rfl, rfl, rfl⟩
      (by change _ ⊢ (_ ∗ _); norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; sep_perm)
      (fun _ => by change (_ ∗ _) ⊢ _; norm_l2_alias; rw [show [0, 1, 2, 3, 4, 5].reverse = [5, 4, 3, 2, 1, 0] from rfl, envGetList_rev6 h6]; exact X86.sepConj_elim_left _ _)
  · rw [hPre6 args h6]; exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
