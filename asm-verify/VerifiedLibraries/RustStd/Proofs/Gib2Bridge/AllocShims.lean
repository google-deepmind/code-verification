/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase
public import VerifiedLibraries.Mallocng.Proofs.Allzerop
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import VerifiedLibraries.RustStd.Proofs.Alloc.AllocShimTemplates
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsV4
import VerifiedLibraries.RustStd.Generated.Alloc.RdlShimsV4

/-!
# ProofLib V5 Custom-Spec `__rdl_*` Lifters & Crate Allocator Shims (`VerifiedLibraries.RustStd.Proofs.Gib2Bridge.AllocShims`)

Lifts arbitrary custom `malloc` / `free` / `realloc` / `calloc` `AbiSpec`s (such as `.gib2`
`SlabPool`, `RefundHeap`, or table-pool contracts) through `VerifiedLibraries.RustStd`'s
`__rdl_{alloc,dealloc,realloc,alloc_zeroed}` atoms and any binary crate's 5 `rustc`-generated
`___rust_*` allocator shim atoms using **ProofLib V5** Tier-0 `MidProg` over the existing
`RdlShimsV4` and `RdlAllocZeroed` certificates (zero `tpidrOwn` requirement, zero new
`decompile.toml` entries).

Lives in dedicated sub-namespace `VerifiedLibraries.RustStd.Gib2Bridge` (opt-in; not
`public import`ed by `VerifiedLibraries.RustStd`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Gib2Bridge

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.AllocV4

/-! ## Private `NoTpidr` Lowering Soundness Over Existing `RdlShimsV4` Certs -/

private theorem rdlAlloc_lower_l2_noTpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (mallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hMalloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 mallocStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx envCtx
      cc2_1 mallocStack .sysv rdlAlloc_l2 := by
  let atom := rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded atom rdlAlloc_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    have hcases : r = { offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 } ∨
        r = { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 } := by
      have : r ∈ [{ offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 },
                  { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 }] := hr
      simpa using this
    rcases hcases with rfl | rfl
    · exact hVen
    · exfalso; simp [isLiveAtomOffset, rdlAlloc_hints] at hlive
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    rustStdCallConvTable cc2_1 rdlAlloc_hints rdlAlloc_l1 envCtx
    mallocStack (fun _ => mallocStack) rfl (fun _ hl => hl) (by decide)
    hCode hVen' rdlAlloc_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlAlloc_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc1_1 := by
        simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 1 1 mallocStack .sysv := by
        simpa [callConvToCallSig?_cc1_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMalloc spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAlloc_l2 rdlAlloc_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAlloc_l1 rdlAlloc_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlAlloc_cert2
  simpa [rdlAlloc_hints] using Arm64AbiLowerSoundTermNoTpidr.of_refines
    (fnHi := rdlAlloc_l2) (fnLo := rdlAlloc_l1) rfl (affine_elim ctx) hRef hL1.forget

private theorem rdlDealloc_lower_l2_noTpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (freeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hFree : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "free")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 freeStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id) ctx envCtx
      cc1_0 freeStack .sysv rdlDealloc_l2 := by
  let atom := rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom
  have hVen' : ctx ⊢ AtomVeneersLoaded atom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    have : r = { offset := 0x0, kind := .jump26, target := .sym "free" false, addend := 0 } := by
      have : r ∈ [{ offset := 0x0, kind := .jump26, target := .sym "free" false, addend := 0 }] := hr
      simpa using this
    subst this; exact hVen
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit atom pl ctx
    rustStdCallConvTable cc1_0 rdlDealloc_hints rdlDealloc_l1 envCtx
    freeStack (fun _ => freeStack) rfl (fun _ hl => hl) (by decide) hCode hVen' rdlDealloc_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlDealloc_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc1_0 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 1 0 freeStack .sysv := by
        simpa [callConvToCallSig?_cc1_0] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFree spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlDealloc_l2 rdlDealloc_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlDealloc_l1 rdlDealloc_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlDealloc_cert2
  simpa [rdlDealloc_hints] using Arm64AbiLowerSoundTermNoTpidr.of_refines
    (fnHi := rdlDealloc_l2) (fnLo := rdlDealloc_l1) rfl (affine_elim ctx) hRef hL1.forget

private def dummyRegs : MachineRegs := AtomSep.Process.initMachineRegs 0#64

public section

/-! ## 1. Placement & Persistent Code Context Bundles -/

/-- Static `calloc` + `__malloc_allzerop` + `memset` placement obligations needed by
    `__rdl_alloc_zeroed` and `calloc` contracts. -/
structure SlabCallocPlacement (pl : LinkPlacement) : Prop where
  sym_calloc : pl.symAddr "calloc" = pl.atomAddr Mallocng.callocAtom.id := by decide
  sym_allzerop : pl.symAddr "__malloc_allzerop" = pl.atomAddr Mallocng.malloc_allzeropAtom.id := by decide
  ndef_allzerop : pl.undefWeak "__malloc_allzerop" = false := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr MuslRust.memsetAtom.id := by decide
  ven_calloc_malloc : pl.veneerAt Mallocng.callocAtom.id 0x20 = none := by decide
  ven_calloc_memset1 : pl.veneerAt Mallocng.callocAtom.id 0x58 = none := by decide
  ven_calloc_allzerop : pl.veneerAt Mallocng.callocAtom.id 0xac = none := by decide
  ven_calloc_memset2 : pl.veneerAt Mallocng.callocAtom.id 0xdc = none := by decide

/-- Persistent code context bundling all four `RustStd` `__rdl_*` atoms. -/
@[expose] def RdlFullCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl

instance instSepPersistentRdlFullCodeCtx (pl : LinkPlacement) :
    SepPersistent (RdlFullCodeCtx pl) := by
  unfold RdlFullCodeCtx
  infer_instance

/-- Re-export of the generic 1-instruction `.jump26` tail-call allocator shim template. -/
theorem slab_alloc_shim_tail_jump26_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 })
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec :=
  alloc_shim_tail_jump26_ok hcode hrel hw0 halign hven hcallee

/-! ## 2. ProofLib V5 Generic `__rdl_{alloc,dealloc,realloc}` Custom-Spec Lifters -/

/-- Lift any `x0`-only `malloc` `AbiSpec` through `__rdl_alloc(size, align)` on the
    `align ≤ 16 ∧ align ≤ size` fast path (ProofLib V5 Tier-0 `MidProg`, zero `tpidrOwn`). -/
theorem rdl_alloc_lift_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mallocSpec rustSpec : AbiSpec}
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hneed : mallocSpec.stackNeed ≤ rustSpec.stackNeed)
    (hmalloc_pre_x0 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → mallocSpec.pre rb1 = mallocSpec.pre rb2)
    (hmalloc_post_x0 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → rb1'.x0 = rb2'.x0 → mallocSpec.post rb1 rb1' = mallocSpec.post rb2 rb2')
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢ ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ mallocSpec.pre rb)
    (hpost : ∀ rb rb' : MachineRegs, mallocSpec.post rb rb' ⊢ rustSpec.post rb rb')
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx mallocSpec) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx rustSpec := by
  let mallocPre : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [reqBv] => mallocSpec.pre { dummyRegs with x0 := reqBv }
    | _ => ⌜False⌝
  let mallocPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [reqBv], [ptr] =>
        mallocSpec.post { dummyRegs with x0 := reqBv } { dummyRegs with x0 := ptr }
    | _, _ => ⌜False⌝
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [reqBv, alignBv] =>
        ⌜alignBv.toNat ≤ 16 ∧ alignBv.toNat ≤ reqBv.toNat⌝ ∗
        mallocSpec.pre { dummyRegs with x0 := reqBv }
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [reqBv, _], [ptr] =>
        mallocSpec.post { dummyRegs with x0 := reqBv } { dummyRegs with x0 := ptr }
    | _, _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext (ccTable := rustStdCallConvTable)
    1 (ccId_gpr 2 1) 2 1 rdlAlloc_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 (ccId_gpr 1 1) 1 1 (pl.symAddr "malloc")
        mallocPre mallocPost
        (fun rb => by
          simp only [mallocPre, aapcs64GprVals]
          rw [hmalloc_pre_x0 { dummyRegs with x0 := rb.x0 } rb rfl]; exact Entails.rfl)
        (fun rb rb' => by
          simp only [mallocPost, aapcs64GprVals]
          rw [hmalloc_post_x0 rb { dummyRegs with x0 := rb.x0 } rb' { dummyRegs with x0 := rb'.x0 } rfl rfl]
          exact Entails.rfl)
        hmalloc (by decide) ]
    mallocSpec.stackNeed preFn postFn
    (fun rb => by
      simp only [preFn, aapcs64GprVals]
      refine Entails.trans (hpre rb) ?_
      rw [hmalloc_pre_x0 rb { dummyRegs with x0 := rb.x0 } rfl]
      exact Entails.rfl)
    (fun rb rb' => by
      simp only [postFn, aapcs64GprVals]
      rw [hmalloc_post_x0 { dummyRegs with x0 := rb.x0 } rb { dummyRegs with x0 := rb'.x0 } rb' rfl rfl]
      exact hpost rb rb')
    (fun envCtx _ _ _ hEnvCalls =>
      arm64NoTpidr_to_with (rdlAlloc_lower_l2_noTpidr mallocSpec.stackNeed hrdl hven
        (fun spec hcall => by
          simpa [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.stackOf,
            Arm64ExtCallee.ofAbiCallOk] using
            hEnvCalls 0 (ccId_gpr 1 1) cc1_1 (CallSig.c 1 1 mallocSpec.stackNeed .sysv) spec
              (by decide) (callConvToCallSig?_cc1_1 _ _) hcall)))
    (fun xs hLen => by
      match xs, hLen with
      | [reqBv, alignBv], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        dsimp only [preFn]
        refine pure_sepConj_elim_left fun ⟨halign16, halignReq⟩ => ?_
        have h16 : (16#64 : BitVec 64).ult alignBv = false := by
          rw [BitVec.ult]; simp; omega
        have hReq : reqBv.ult alignBv = false := by
          rw [BitVec.ult]; simp; omega
        prog_inline
        intro ab _
        prog_steps
        simp only [h16, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        simp only [hReq, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        refine wpProgTerm_tailCall_ext_gpr1 (preFn := mallocPre) (postFn := mallocPost)
          (F := emp) (xs := [reqBv]) rfl
          (by exact Or.inl ⟨rfl, rfl, rfl⟩)
          rfl rfl
          (by dsimp only [mallocPre]; exact Entails.of_eq (sepConj_emp _).symm)
          (fun r0 => by
            dsimp only [mallocPost, postFn, matchGprList]
            exact Entails.of_eq (sepConj_emp _)))
    (by decide) hneed

/-- Symbol-addressed wrapper for `rdl_alloc_lift_atom_ok`. -/
theorem rdl_alloc_lift_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mallocSpec rustSpec : AbiSpec}
    (hsym : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hneed : mallocSpec.stackNeed ≤ rustSpec.stackNeed)
    (hmalloc_pre_x0 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → mallocSpec.pre rb1 = mallocSpec.pre rb2)
    (hmalloc_post_x0 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → rb1'.x0 = rb2'.x0 → mallocSpec.post rb1 rb1' = mallocSpec.post rb2 rb2')
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢ ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ mallocSpec.pre rb)
    (hpost : ∀ rb rb' : MachineRegs, mallocSpec.post rb rb' ⊢ rustSpec.post rb rb')
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx mallocSpec) :
    AbiCallOk onExit (pl.symAddr rdlAllocSym) ctx rustSpec := by
  rw [hsym]
  exact rdl_alloc_lift_atom_ok hrdl hven hneed hmalloc_pre_x0 hmalloc_post_x0 hpre hpost hmalloc

/-- Lift any `x0`-only `free` `AbiSpec` through `__rdl_dealloc(ptr, size, align)`
    (ProofLib V5 Tier-0 `MidProg`, zero `tpidrOwn`). -/
theorem rdl_dealloc_lift_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {freeSpec : AbiSpec}
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hfree_pre_x0 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → freeSpec.pre rb1 = freeSpec.pre rb2)
    (hfree_post_x0 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → freeSpec.post rb1 rb1' = freeSpec.post rb2 rb2')
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx freeSpec) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id) ctx freeSpec := by
  let freePre : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [ptr] => freeSpec.pre { dummyRegs with x0 := ptr }
    | _ => ⌜False⌝
  let freePost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [ptr], [] => freeSpec.post { dummyRegs with x0 := ptr } dummyRegs
    | _, _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext (ccTable := rustStdCallConvTable)
    1 (ccId_gpr 1 0) 1 0 rdlDealloc_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 (ccId_gpr 1 0) 1 0 (pl.symAddr "free")
        freePre freePost
        (fun rb => by
          simp only [freePre, aapcs64GprVals]
          rw [hfree_pre_x0 { dummyRegs with x0 := rb.x0 } rb rfl]; exact Entails.rfl)
        (fun rb rb' => by
          simp only [freePost, aapcs64GprVals]
          rw [hfree_post_x0 rb { dummyRegs with x0 := rb.x0 } rb' dummyRegs rfl]
          exact Entails.rfl)
        hfree (by decide) ]
    freeSpec.stackNeed freePre freePost
    (fun rb => by
      simp only [freePre, aapcs64GprVals]
      rw [hfree_pre_x0 rb { dummyRegs with x0 := rb.x0 } rfl]; exact Entails.rfl)
    (fun rb rb' => by
      simp only [freePost, aapcs64GprVals]
      rw [hfree_post_x0 { dummyRegs with x0 := rb.x0 } rb dummyRegs rb' rfl]
      exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      arm64NoTpidr_to_with (rdlDealloc_lower_l2_noTpidr freeSpec.stackNeed hrdl hven
        (fun spec hcall => by
          simpa [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.stackOf,
            Arm64ExtCallee.ofAbiCallOk] using
            hEnvCalls 0 (ccId_gpr 1 0) cc1_0 (CallSig.c 1 0 freeSpec.stackNeed .sysv) spec
              (by decide) (callConvToCallSig?_cc1_0 _ _) hcall)))
    (fun xs hLen => by
      match xs, hLen with
      | [ptr], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        dsimp only [freePre]
        prog_inline
        intro ab _
        prog_steps
        refine wpProgTerm_tailCall_ext_gpr0 (preFn := freePre) (postFn := freePost)
          (F := emp) (xs := [ptr]) rfl
          (by exact Or.inl ⟨rfl, rfl, rfl⟩)
          rfl rfl
          (by dsimp only [freePre]; exact Entails.of_eq (sepConj_emp _).symm)
          (by
            dsimp only [freePost, matchGprList]
            exact Entails.of_eq (sepConj_emp _)))
    (by decide) (Nat.le_refl _)

/-- Symbol-addressed wrapper for `rdl_dealloc_lift_atom_ok`. -/
theorem rdl_dealloc_lift_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {freeSpec : AbiSpec}
    (hsym : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hfree_pre_x0 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → freeSpec.pre rb1 = freeSpec.pre rb2)
    (hfree_post_x0 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → freeSpec.post rb1 rb1' = freeSpec.post rb2 rb2')
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx freeSpec) :
    AbiCallOk onExit (pl.symAddr rdlDeallocSym) ctx freeSpec := by
  rw [hsym]
  exact rdl_dealloc_lift_atom_ok hrdl hven hfree_pre_x0 hfree_post_x0 hfree

/-- Lift any `(x0, x1)`-only `realloc` `AbiSpec` through `__rdl_realloc(ptr, old_size, align, new_size)`
    on the `align ≤ 16 ∧ align ≤ new_size` fast path (ProofLib V5 Tier-0 `MidProg`, zero `tpidrOwn`). -/
theorem rdl_realloc_lift_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {reallocSpec rustSpec : AbiSpec}
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hneed : Nat.max 64 reallocSpec.stackNeed ≤ rustSpec.stackNeed)
    (hrealloc_pre_x01 : ∀ rb1 rb2 : MachineRegs,
      rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → reallocSpec.pre rb1 = reallocSpec.pre rb2)
    (hrealloc_post_x01 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1'.x0 = rb2'.x0 →
      reallocSpec.post rb1 rb1' = reallocSpec.post rb2 rb2')
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢
        ⌜rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat⌝ ∗
        reallocSpec.pre { rb with x1 := rb.x3 })
    (hpost : ∀ rb rb' : MachineRegs,
      reallocSpec.post { rb with x1 := rb.x3 } rb' ⊢ rustSpec.post rb rb')
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") ctx reallocSpec) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx rustSpec := by
  let reallocPre : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [p, newReqBv] => reallocSpec.pre { dummyRegs with x0 := p, x1 := newReqBv }
    | _ => ⌜False⌝
  let reallocPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [p, newReqBv], [newPtr] =>
        reallocSpec.post { dummyRegs with x0 := p, x1 := newReqBv } { dummyRegs with x0 := newPtr }
    | _, _ => ⌜False⌝
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [p, _, alignBv, newReqBv] =>
        ⌜alignBv.toNat ≤ 16 ∧ alignBv.toNat ≤ newReqBv.toNat⌝ ∗
        reallocSpec.pre { dummyRegs with x0 := p, x1 := newReqBv }
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [p, _, _, newReqBv], [newPtr] =>
        reallocSpec.post { dummyRegs with x0 := p, x1 := newReqBv } { dummyRegs with x0 := newPtr }
    | _, _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext (ccTable := rustStdCallConvTable)
    1 (ccId_gpr 4 1) 4 1 rdlRealloc_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 (ccId_gpr 2 1) 2 1 (pl.symAddr "realloc")
        reallocPre reallocPost
        (fun rb => by
          simp only [reallocPre, aapcs64GprVals]
          rw [hrealloc_pre_x01 { dummyRegs with x0 := rb.x0, x1 := rb.x1 } rb rfl rfl]
          exact Entails.rfl)
        (fun rb rb' => by
          simp only [reallocPost, aapcs64GprVals]
          rw [hrealloc_post_x01 rb { dummyRegs with x0 := rb.x0, x1 := rb.x1 } rb' { dummyRegs with x0 := rb'.x0 } rfl rfl rfl]
          exact Entails.rfl)
        hrealloc (by decide) ]
    (Nat.max 64 reallocSpec.stackNeed) preFn postFn
    (fun rb => by
      simp only [preFn, aapcs64GprVals]
      refine Entails.trans (hpre rb) ?_
      rw [hrealloc_pre_x01 { rb with x1 := rb.x3 } { dummyRegs with x0 := rb.x0, x1 := rb.x3 } rfl rfl]
      exact Entails.rfl)
    (fun rb rb' => by
      simp only [postFn, aapcs64GprVals]
      rw [hrealloc_post_x01 { dummyRegs with x0 := rb.x0, x1 := rb.x3 } { rb with x1 := rb.x3 }
        { dummyRegs with x0 := rb'.x0 } rb' rfl rfl rfl]
      exact hpost rb rb')
    (fun envCtx _ _ _ hEnvCalls =>
      arm64NoTpidr_to_with (rdlRealloc_lower_l2 reallocSpec.stackNeed hrdl hven
        (fun spec hcall => by
          simpa [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.stackOf,
            Arm64ExtCallee.ofAbiCallOk] using
            hEnvCalls 0 (ccId_gpr 2 1) cc2_1 (CallSig.c 2 1 reallocSpec.stackNeed .sysv) spec
              (by decide) (callConvToCallSig?_cc2_1 _ _) hcall)))
    (fun xs hLen => by
      match xs, hLen with
      | [p, _, alignBv, newReqBv], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        dsimp only [preFn]
        refine pure_sepConj_elim_left fun ⟨halign16, halignNew⟩ => ?_
        have h16 : (16#64 : BitVec 64).ult alignBv = false := by
          rw [BitVec.ult]; simp; omega
        have hReq : newReqBv.ult alignBv = false := by
          rw [BitVec.ult]; simp; omega
        prog_inline
        intro ab _
        prog_steps
        simp only [h16, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        simp only [hReq, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        refine wpProgTerm_tailCall_ext_gpr1 (preFn := reallocPre) (postFn := reallocPost)
          (F := emp) (xs := [p, newReqBv]) rfl
          (by exact Or.inl ⟨rfl, rfl, rfl⟩)
          rfl rfl
          (by dsimp only [reallocPre]; exact Entails.of_eq (sepConj_emp _).symm)
          (fun newPtr => by
            dsimp only [reallocPost, postFn, matchGprList]
            exact Entails.of_eq (sepConj_emp _)))
    (by decide) hneed

/-- Symbol-addressed wrapper for `rdl_realloc_lift_atom_ok`. -/
theorem rdl_realloc_lift_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {reallocSpec rustSpec : AbiSpec}
    (hsym : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hneed : Nat.max 64 reallocSpec.stackNeed ≤ rustSpec.stackNeed)
    (hrealloc_pre_x01 : ∀ rb1 rb2 : MachineRegs,
      rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → reallocSpec.pre rb1 = reallocSpec.pre rb2)
    (hrealloc_post_x01 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1'.x0 = rb2'.x0 →
      reallocSpec.post rb1 rb1' = reallocSpec.post rb2 rb2')
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢
        ⌜rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat⌝ ∗
        reallocSpec.pre { rb with x1 := rb.x3 })
    (hpost : ∀ rb rb' : MachineRegs,
      reallocSpec.post { rb with x1 := rb.x3 } rb' ⊢ rustSpec.post rb rb')
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") ctx reallocSpec) :
    AbiCallOk onExit (pl.symAddr rdlReallocSym) ctx rustSpec := by
  rw [hsym]
  exact rdl_realloc_lift_atom_ok hrdl hven hneed hrealloc_pre_x01 hrealloc_post_x01 hpre hpost hrealloc

/-! ## 3. Turnkey Crate-Parametric `___rust_*` Custom-Spec Builders -/

/-- Turnkey `___rust_no_alloc_shim_is_unstable_v2` builder for any binary crate. -/
theorem rust_no_alloc_shim_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atoms : RustAllocShimAtoms}
    (hok : RustAllocShimAtomsOk atoms)
    (hpl : RustAllocShimPlacement atoms pl)
    (hctx : ctx ⊢ RustAllocShimCtx atoms pl) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_template_sym_ok hok.no_alloc_shim_ok hpl.sym_rust_no_alloc_shim
    (Entails.trans hctx (by unfold RustAllocShimCtx; sep_frame))

/-- Turnkey `mallocCustomSpec` → `__rdl_alloc` → `___rust_alloc` builder for any binary crate. -/
theorem rust_alloc_of_mallocCustom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atoms : RustAllocShimAtoms}
    (hok : RustAllocShimAtomsOk atoms)
    (hpl : RustAllocShimPlacement atoms pl)
    (hsym_rdl : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hctx_shim : ctx ⊢ RustAllocShimCtx atoms pl)
    (hctx_rdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    {mallocStack : Nat} {heapPre : Nat → SepProp} {heapPost : Nat → BitVec 64 → SepProp}
    {rustSpec : AbiSpec}
    (hneed : mallocStack ≤ rustSpec.stackNeed)
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢ ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ heapPre rb.x0.toNat)
    (hpost : ∀ rb rb' : MachineRegs, heapPost rb.x0.toNat rb'.x0 ⊢ rustSpec.post rb rb')
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec mallocStack heapPre heapPost)) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx rustSpec := by
  refine rust_alloc_shim_jump_template_sym_ok hok.alloc_ok hpl.sym_rust_alloc
    (Entails.trans hctx_shim (by unfold RustAllocShimCtx; sep_frame)) hpl.ven_rust_alloc ?_
  exact rdl_alloc_lift_sym_ok hsym_rdl hctx_rdl hven_rdl hneed
    (fun _ _ h => by simp [mallocCustomSpec, h])
    (fun _ _ _ _ h1 h2 => by simp [mallocCustomSpec, h1, h2])
    hpre hpost hmalloc

/-- Turnkey `freeCustomSpec` → `__rdl_dealloc` → `___rust_dealloc` builder for any binary crate. -/
theorem rust_dealloc_of_freeCustom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atoms : RustAllocShimAtoms}
    (hok : RustAllocShimAtomsOk atoms)
    (hpl : RustAllocShimPlacement atoms pl)
    (hsym_rdl : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hctx_shim : ctx ⊢ RustAllocShimCtx atoms pl)
    (hctx_rdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    {freeStack : Nat} {heapPre heapPost : BitVec 64 → SepProp}
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec freeStack heapPre heapPost)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeCustomSpec freeStack heapPre heapPost) := by
  refine rust_alloc_shim_jump_template_sym_ok hok.dealloc_ok hpl.sym_rust_dealloc
    (Entails.trans hctx_shim (by unfold RustAllocShimCtx; sep_frame)) hpl.ven_rust_dealloc ?_
  exact rdl_dealloc_lift_sym_ok hsym_rdl hctx_rdl hven_rdl
    (fun _ _ h => by simp [freeCustomSpec, h])
    (fun _ _ _ _ h => by simp [freeCustomSpec, h])
    hfree

/-- Turnkey `reallocCustomSpec` → `__rdl_realloc` → `___rust_realloc` builder for any binary crate. -/
theorem rust_realloc_of_reallocCustom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atoms : RustAllocShimAtoms}
    (hok : RustAllocShimAtomsOk atoms)
    (hpl : RustAllocShimPlacement atoms pl)
    (hsym_rdl : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hctx_shim : ctx ⊢ RustAllocShimCtx atoms pl)
    (hctx_rdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    {reallocStack : Nat}
    {heapPre : BitVec 64 → Nat → SepProp}
    {heapPost : BitVec 64 → Nat → BitVec 64 → SepProp}
    {rustSpec : AbiSpec}
    (hneed : Nat.max 64 reallocStack ≤ rustSpec.stackNeed)
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢
        ⌜rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat⌝ ∗ heapPre rb.x0 rb.x3.toNat)
    (hpost : ∀ rb rb' : MachineRegs,
      heapPost rb.x0 rb.x3.toNat rb'.x0 ⊢ rustSpec.post rb rb')
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocCustomSpec reallocStack heapPre heapPost)) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx rustSpec := by
  refine rust_alloc_shim_jump_template_sym_ok hok.realloc_ok hpl.sym_rust_realloc
    (Entails.trans hctx_shim (by unfold RustAllocShimCtx; sep_frame)) hpl.ven_rust_realloc ?_
  exact rdl_realloc_lift_sym_ok hsym_rdl hctx_rdl hven_rdl hneed
    (fun _ _ h0 h1 => by simp [reallocCustomSpec, h0, h1])
    (fun _ _ _ _ h0 h1 h0' => by simp [reallocCustomSpec, h0, h1, h0'])
    hpre hpost hrealloc

/-- Turnkey `callocCustomSpec` → `__rdl_alloc_zeroed` → `___rust_alloc_zeroed` builder for any binary crate. -/
theorem rust_alloc_zeroed_of_callocCustom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atoms : RustAllocShimAtoms}
    (hok : RustAllocShimAtomsOk atoms)
    (hpl : RustAllocShimPlacement atoms pl)
    (hsym_rdl : pl.symAddr rdlAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hctx_shim : ctx ⊢ RustAllocShimCtx atoms pl)
    (hctx_rdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    {callocStack : Nat} {heapPre : Nat → Nat → SepProp}
    {heapPost : Nat → Nat → BitVec 64 → SepProp}
    {rustSpec : AbiSpec}
    (hneed : Nat.max 48 callocStack ≤ rustSpec.stackNeed)
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢ ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ heapPre rb.x0.toNat 1)
    (hpost : ∀ rb rb' : MachineRegs, heapPost rb.x0.toNat 1 rb'.x0 ⊢ rustSpec.post rb rb')
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocCustomSpec callocStack heapPre heapPost)) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx rustSpec :=
  rust_alloc_zeroed_of_callocCustom_shim_ok hpl.sym_rust_alloc_zeroed hsym_rdl
    (Entails.trans hctx_shim (by unfold RustAllocShimCtx; sep_frame)) hctx_rdl
    hok.alloc_zeroed_ok.reloc_ok hok.alloc_zeroed_ok.word0_ok hok.alloc_zeroed_ok.align_ok
    hpl.ven_rust_alloc_zeroed hven_rdl hneed hpre hpost hcalloc

end

end VerifiedLibraries.RustStd.Gib2Bridge
