/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import VerifiedLibraries.MuslRust.Proofs.V4.StartupTlsBaseV4
import VerifiedLibraries.MuslRust.Generated.LibcStartMainInitDecomp
import VerifiedLibraries.MuslRust.Generated.InitSspDecomp
import VerifiedLibraries.MuslRust.Generated.FuncsOnExitDecomp

/-!
# MuslRust CRT Stubs, `_init`/`_fini`, & `__do_init`/`__do_fini` (`VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy`)

Verifies `7` CRT startup/teardown helper functions in `MuslRust` via ProofLib V5 (`MidProg`):
1. `libc_start_main_initAtom` (`dummy`), `init_sspAtom` (`dummy1` / `__init_ssp`), and
   `funcs_on_exitAtom` (`dummy` / `__funcs_on_exit`): 1-instruction `ret` (`dummyNoopSpec`).
2. `_init` (`initAtom` + fallthrough `crtn_init_s3Atom`) and `_fini` (`finiAtom` + fallthrough
   `crtn_fini_s4Atom`): 16-byte CRT prologue/epilogue (`initFiniNoopSpec`).
3. `__do_init` (`do_initAtom`) and `__do_fini` (`do_finiAtom`) from GCC `crtbegin.o`: mark
   `__initialized` / `__finalized` := `1#8` and return cleanly when weak DWARF/atexit hooks
   (`__register_frame_info`, `__cxa_finalize`, `__deregister_frame_info`) resolve to `0#64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.LibcStartMainInitDecomp
open VerifiedLibraries.MuslRust.Generated.InitSspDecomp
open VerifiedLibraries.MuslRust.Generated.FuncsOnExitDecomp

private theorem dummy_v5_ok_fn {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig} {fn : V4Fn} {abiSpec : AbiSpec}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ emp)
    (hPost : ∀ rb rb' : MachineRegs, emp ⊢ abiSpec.post rb rb')
    (hAlloc : fn.allocas = [])
    (hBlk : fn.blocks[fn.entry]? = some { params := [], ops := [], term := .ret [] })
    (hLower : ∀ envCtx : Arm64EnvCtx,
      Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed .sysv fn) :
    AbiCallOk onExit entry ctx abiSpec := by
  let ext : Arm64EnvCtx :=
    { symAddr := fun _ => entry
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := { lookup := fun i => if i == 0 then some cc else none } }
  let v4Spec : V4CallSpec SepProp := { cc := 0, pre := fun _ => emp, post := fun _ _ => emp }
  have hOk : AbiCallOk onExit (ext.symAddr 0) ctx
      (V4CallSpec.toAbiSpec cc stackNeed v4Spec) .sysv :=
    abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => stackNeed)
      (sym := 0) (ccId := 0) (cc := cc) (sig := sig) (fn := fn) (spec := v4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl hSig
      (fun envCtx _ _ _ _ => hLower envCtx)
      fun _ => by
        dsimp only [v4Spec]
        prog_inline
        intro ab _
        rw [hAlloc]
        refine wpFnTerm_enter_erased_eq
          (A := progArch arm64V4Arch .erased (MidProg.empty.add 0 { fn, cc := 0 }) ext { } (fun o _ => onExit o))
          hBlk rfl ?_
        dsimp only [wpOps, wpTerm, midAllocaRes, allocaRes, allocaResAux]
        exact Entails.trans (by sep_perm : (emp ∗ emp) ⊢ (emp ∗ emp)) (bupd_intro _)
  exact AbiCallOk.conseq hStack (fun rb => hPre rb) (fun rb rb' => hPost rb rb') hOk

private theorem dummy_v5_ok {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {stackNeed : Nat} {abiSpec : AbiSpec}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ emp)
    (hPost : ∀ rb rb' : MachineRegs, emp ⊢ abiSpec.post rb rb')
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) →
      Arm64AbiLowerSoundTermTpidr onExit entry ctx' envCtx cc0_0 stackNeed .sysv dummy_l2) :
    AbiCallOk onExit entry ctx abiSpec := by
  let ext : Arm64EnvCtx :=
    { symAddr := fun _ => entry
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := { lookup := fun i => if i == 0 then some cc0_0 else none } }
  let v4Spec : V4CallSpec SepProp := { cc := 0, pre := fun _ => emp, post := fun _ _ => emp }
  have hOk : AbiCallOk onExit (ext.symAddr 0) ctx
      (V4CallSpec.toAbiSpec cc0_0 stackNeed v4Spec) .sysv :=
    abiCallOk_of_singleMidFn_tpidr (ext := ext) (stackOf := fun _ => stackNeed)
      (sym := 0) (ccId := 0) (cc := cc0_0) (sig := CallSig.c 0 0 stackNeed .sysv)
      (fn := dummy_l2) (spec := v4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl
      (fun ctx' _ envCtx hCtx _ _ _ _ => hLower ctx' envCtx hCtx)
      fun _ _ => by
        dsimp only [v4Spec]
        prog_inline
        intro ab _
        refine wpBlockTerm_enter_erased_eq
          (A := progArch arm64V4Arch .erased (MidProg.empty.add 0 { fn := dummy_l2, cc := 0 }) ext _ _)
          rfl rfl ?_
        dsimp only [wpOps, wpTerm]
        exact Entails.refl _
  exact AbiCallOk.conseq hStack (fun rb => hPre rb) (fun rb rb' => hPost rb rb') hOk

public section

/-! ## 1. 1-Instruction `ret` Stubs (`dummy`, `dummy1` / `__init_ssp`, `__funcs_on_exit`) -/

/-- `libc_start_main_initAtom` (`dummy` in `__libc_start_main.lo`) satisfies `dummyNoopSpec`. -/
theorem libc_start_main_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr libc_start_main_initAtom.id)
      (CodeAtomLoaded libc_start_main_initAtom pl) dummyNoopSpec :=
  dummy_v5_ok_fn (sig := AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (by rw [libcStartMainInit_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) rfl
    (fun envCtx => libcStartMainInit_lowerSound onExit pl _ envCtx
      (Entails.refl _) (Entails.trans (affine_elim _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)))

/-- `init_sspAtom` (`dummy1` / `__init_ssp`) satisfies `dummyNoopSpec`. -/
theorem init_ssp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr init_sspAtom.id)
      (CodeAtomLoaded init_sspAtom pl) dummyNoopSpec :=
  dummy_v5_ok_fn (sig := AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (by rw [initSsp_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) rfl
    (fun envCtx => initSsp_lowerSound onExit pl _ envCtx
      (Entails.refl _) (Entails.trans (affine_elim _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)))

@[fn_spec "__init_ssp"]
theorem init_ssp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id) :
    AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_sspAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact init_ssp_atom_ok onExit pl

/-- `funcs_on_exitAtom` (`dummy` / `__funcs_on_exit`) satisfies `dummyNoopSpec`. -/
theorem funcs_on_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr funcs_on_exitAtom.id)
      (CodeAtomLoaded funcs_on_exitAtom pl) dummyNoopSpec :=
  dummy_v5_ok_fn (sig := AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (by rw [funcsOnExit_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) rfl
    (fun envCtx => funcsOnExit_lowerSound onExit pl _ envCtx
      (Entails.refl _) (Entails.trans (affine_elim _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)))

@[fn_spec "__funcs_on_exit"]
theorem funcs_on_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit")
      (CodeAtomLoaded funcs_on_exitAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact funcs_on_exit_atom_ok onExit pl

/-! ## 2. 16-Byte `_init` and `_fini` (`crti.o` + `crtn.o`, `initFiniNoopSpec`) -/

/-- Persistent code context for `_init` (`crti.o` prologue + `crtn.o` epilogue). -/
@[expose] def crtInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded initAtom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl

instance instSepPersistentCrtInitCtx (pl : LinkPlacement) :
    SepPersistent (crtInitCtx pl) := by
  unfold crtInitCtx
  infer_instance

/-- `_init` (`initAtom` falling through at `+8#64` to `crtn_init_s3Atom`) satisfies
    `initFiniNoopSpec`. -/
theorem init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfall : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64) :
    AbiCallOk onExit (pl.atomAddr initAtom.id) (crtInitCtx pl) initFiniNoopSpec :=
  dummy_v5_ok (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun ctx' _ envCtx hCtx => init_lower_l2 pl ctx' envCtx hCtx hfall)

@[fn_spec "_init"]
theorem init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64) :
    AbiCallOk onExit (pl.symAddr "_init") (crtInitCtx pl) initFiniNoopSpec := by
  rw [hsym]
  exact init_atom_ok onExit pl hfall

/-- Persistent code context for `_fini` (`crti.o` prologue + `crtn.o` epilogue). -/
@[expose] def crtFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded finiAtom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl

instance instSepPersistentCrtFiniCtx (pl : LinkPlacement) :
    SepPersistent (crtFiniCtx pl) := by
  unfold crtFiniCtx
  infer_instance

/-- `_fini` (`finiAtom` falling through at `+8#64` to `crtn_fini_s4Atom`) satisfies
    `initFiniNoopSpec`. -/
theorem fini_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfall : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64) :
    AbiCallOk onExit (pl.atomAddr finiAtom.id) (crtFiniCtx pl) initFiniNoopSpec :=
  dummy_v5_ok (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun ctx' _ envCtx hCtx => fini_lower_l2 pl ctx' envCtx hCtx hfall)

@[fn_spec "_fini"]
theorem fini_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64) :
    AbiCallOk onExit (pl.symAddr "_fini") (crtFiniCtx pl) initFiniNoopSpec := by
  rw [hsym]
  exact fini_atom_ok onExit pl hfall

/-! ## 3. GCC `crtbegin.o` `__do_init` and `__do_fini` -/

/-- Persistent code and GOT context for `__do_init` (`do_initAtom`). -/
@[expose] def doInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded do_initAtom pl ∗
  GotSlotFrozen pl (.sym "__register_frame_info" true)

instance instSepPersistentDoInitCtx (pl : LinkPlacement) :
    SepPersistent (doInitCtx pl) := by
  unfold doInitCtx
  infer_instance

/-- Contract for `__do_init` when weak `__register_frame_info` is undefined (`0#64`):
    transitions `initialized_3266Atom` from `[0#8]` to `[1#8]`. -/
@[expose] def doInitSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8]
  post := fun _ _ => ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8]

#derive_abi_frames doInitSpec

/-- `do_initAtom` satisfies `doInitSpec pl` when `pl.symAddr "__register_frame_info" = 0#64`. -/
theorem do_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hreg_zero : pl.symAddr "__register_frame_info" = 0#64) :
    AbiCallOk onExit (pl.atomAddr do_initAtom.id) (doInitCtx pl) (doInitSpec pl) := by
  let initAddr := pl.atomAddr initialized_3266Atom.id
  let regPage := Arm64.Obj.pageOf (pl.gotSlot (.sym "__register_frame_info" true))
  let ext : Arm64EnvCtx :=
    { symAddr := fun s =>
        match s with
        | 0 => initAddr
        | 1 => pl.symAddr "__register_frame_info"
        | 2 => regPage
        | 10 => pl.atomAddr do_initAtom.id
        | _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := { lookup := fun i => if i == 0 then some cc0_0 else none } }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun _ => ptsTo initAddr .full [0#8]
      post := fun _ _ => ptsTo initAddr .full [1#8] }
  have hOk : AbiCallOk onExit (ext.symAddr 10) (doInitCtx pl)
      (V4CallSpec.toAbiSpec cc0_0 0 v4Spec) .sysv :=
    abiCallOk_of_singleMidFn_tpidr (ext := ext) (stackOf := fun _ => 0)
      (sym := 10) (ccId := 0) (cc := cc0_0) (sig := CallSig.c 0 0 0 .sysv)
      (fn := do_init_l2) (spec := v4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl
      (fun ctx' _ envCtx hCtx hSym _ _ _ =>
        do_init_lower_l2 (onExit := onExit) pl ctx' envCtx
          (Entails.trans hCtx (sepConj_elim_left _ _))
          (Entails.trans hCtx (sepConj_elim_right _ _))
          (by rw [hSym]; rfl) (by rw [hSym]; rfl) (by rw [hSym]; rfl))
      fun tp args => by
        dsimp only [v4Spec]
        prog_inline
        intro ab _
        let arch := progArch arm64V4Arch .erased (MidProg.empty.add 10 { fn := do_init_l2, cc := 0 }) ext
          { tlsBase := tp } (fun o _ => onExit o)
        refine Entails.trans (by sep_perm : ptsTo initAddr .full [0#8] ⊢ ptsTo initAddr .full [0#8] ∗ emp) ?_
        -- Block 0: load `initialized_3266Atom` (`0#8`), branch to Block 1
        refine wpBlockTerm_enter_erased_eq (A := arch) rfl rfl ?_
        repeat prog_pure
        refine wpOps_load_slice_erased (A := arch) (w := .w8) (bs := [0#8]) (off := 0) ?_ (by decide) ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
            ext, BitVec.add_zero]
          rfl
        rw [show Val.decodeLE .w8 (([0#8].drop 0).take MemW.w8.bytes) = .int .w8 0#8 from rfl]
        repeat prog_pure
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := arch) (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map_cons, List.map_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        change _ ⊢ _
        -- Block 1: store `1#8` at `initialized_3266Atom`, assert GOT page, check `__register_frame_info == 0`
        prog_enter
        repeat prog_pure
        refine wpOps_store_slice0_erased (A := arch) (w := .w8) (bs := [0#8]) (newBs := [1#8]) (wLen := 1)
          ?_ rfl rfl (by decide) rfl ?_
        · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, Val.as64, ext]
          rfl
        repeat prog_pure
        refine wpMidOps_assert (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            Val.asBool, beq_self_eq_true]) ?_
        repeat prog_pure
        dsimp only [wpOps, midArch, arm64V4Arch]
        have hSym1 : ext.symAddr 1 = 0#64 := hreg_zero
        simp only [hSym1]
        refine wpTerm_condBr_erased_eq (A := arch) (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, List.map_nil]
        change _ ⊢ _
        -- Block 3: return `[]`
        prog_enter
        dsimp only [wpOps, wpTerm]
        exact sepConj_elim_left _ _
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

/-- Persistent code and GOT context for `__do_fini` (`do_finiAtom`). -/
@[expose] def doFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded do_finiAtom pl ∗
  GotSlotFrozen pl (.sym "__cxa_finalize" true) ∗
  GotSlotFrozen pl (.sym "__deregister_frame_info" true)

instance instSepPersistentDoFiniCtx (pl : LinkPlacement) :
    SepPersistent (doFiniCtx pl) := by
  unfold doFiniCtx
  infer_instance

/-- Contract for `__do_fini` when weak `__cxa_finalize` and `__deregister_frame_info` are `0#64`:
    transitions `finalized_3275Atom` from `[0#8]` to `[1#8]`. -/
@[expose] def doFiniSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8]
  post := fun _ _ => ptsTo (pl.atomAddr finalized_3275Atom.id) .full [1#8]

#derive_abi_frames doFiniSpec

/-- `do_finiAtom` satisfies `doFiniSpec pl` when weak `__cxa_finalize` and
    `__deregister_frame_info` resolve to `0#64`. -/
theorem do_fini_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hcxa_zero : pl.symAddr "__cxa_finalize" = 0#64)
    (hdereg_zero : pl.symAddr "__deregister_frame_info" = 0#64) :
    AbiCallOk onExit (pl.atomAddr do_finiAtom.id) (doFiniCtx pl) (doFiniSpec pl) := by
  let finAddr := pl.atomAddr finalized_3275Atom.id
  let cxaPage := Arm64.Obj.pageOf (pl.gotSlot (.sym "__cxa_finalize" true))
  let deregPage := Arm64.Obj.pageOf (pl.gotSlot (.sym "__deregister_frame_info" true))
  let ext : Arm64EnvCtx :=
    { symAddr := fun s =>
        match s with
        | 0 => finAddr
        | 1 => pl.symAddr "__cxa_finalize"
        | 2 => cxaPage
        | 3 => pl.symAddr "__deregister_frame_info"
        | 4 => deregPage
        | 10 => pl.atomAddr do_finiAtom.id
        | _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := { lookup := fun i => if i == 0 then some cc0_0 else none } }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun _ => ptsTo finAddr .full [0#8]
      post := fun _ _ => ptsTo finAddr .full [1#8] }
  have hOk : AbiCallOk onExit (ext.symAddr 10) (doFiniCtx pl)
      (V4CallSpec.toAbiSpec cc0_0 0 v4Spec) .sysv :=
    abiCallOk_of_singleMidFn_tpidr (ext := ext) (stackOf := fun _ => 0)
      (sym := 10) (ccId := 0) (cc := cc0_0) (sig := CallSig.c 0 0 0 .sysv)
      (fn := do_fini_l2) (spec := v4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl
      (fun ctx' _ envCtx hCtx hSym _ _ _ =>
        do_fini_lower_l2 (onExit := onExit) pl ctx' envCtx
          (Entails.trans hCtx (sepConj_elim_left _ _))
          (Entails.trans hCtx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
          (Entails.trans hCtx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
          (by rw [hSym]; rfl) (by rw [hSym]; rfl) (by rw [hSym]; rfl) (by rw [hSym]; rfl) (by rw [hSym]; rfl))
      fun tp args => by
        dsimp only [v4Spec]
        prog_inline
        intro ab _
        let arch := progArch arm64V4Arch .erased (MidProg.empty.add 10 { fn := do_fini_l2, cc := 0 }) ext
          { tlsBase := tp } (fun o _ => onExit o)
        refine Entails.trans (by sep_perm : ptsTo finAddr .full [0#8] ⊢ ptsTo finAddr .full [0#8] ∗ emp) ?_
        -- Block 0: load `finalized_3275Atom` (`0#8`), branch to Block 1
        refine wpBlockTerm_enter_erased_eq (A := arch) rfl rfl ?_
        repeat prog_pure
        refine wpOps_load_slice_erased (A := arch) (w := .w8) (bs := [0#8]) (off := 0) ?_ (by decide) ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
            ext, BitVec.add_zero]
          rfl
        rw [show Val.decodeLE .w8 (([0#8].drop 0).take MemW.w8.bytes) = .int .w8 0#8 from rfl]
        repeat prog_pure
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := arch) (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map_cons, List.map_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        change _ ⊢ _
        -- Block 1: store `1#8` at `finalized_3275Atom`, assert GOT page, check `__cxa_finalize == 0`
        prog_enter
        repeat prog_pure
        refine wpOps_store_slice0_erased (A := arch) (w := .w8) (bs := [0#8]) (newBs := [1#8]) (wLen := 1)
          ?_ rfl rfl (by decide) rfl ?_
        · simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, Val.as64, ext]
          rfl
        repeat prog_pure
        refine wpMidOps_assert (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            Val.asBool, beq_self_eq_true]) ?_
        repeat prog_pure
        dsimp only [wpOps, midArch, arm64V4Arch]
        have hSym1 : ext.symAddr 1 = 0#64 := hcxa_zero
        simp only [hSym1]
        refine wpTerm_condBr_erased_eq (A := arch) (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, List.map_nil]
        change _ ⊢ _
        -- Block 3: check `__deregister_frame_info == 0`, branch to Block 5
        prog_enter
        repeat prog_pure
        dsimp only [wpOps]
        have hSym3 : arch.symAddr ext 3 = 0#64 := hdereg_zero
        simp only [hSym3]
        refine wpTerm_condBr_erased_eq (A := arch) (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, List.map_nil]
        change _ ⊢ _
        -- Block 5: return `[]`
        prog_enter
        dsimp only [wpOps, wpTerm]
        exact sepConj_elim_left _ _
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

end -- public section

end VerifiedLibraries.MuslRust
