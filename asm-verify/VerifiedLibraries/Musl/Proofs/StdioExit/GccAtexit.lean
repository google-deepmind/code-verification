/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.StdioExit.Defs
public import VerifiedLibraries.Musl.Proofs.StdioExit.GccAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Core.BV.Solve
import VerifiedLibraries.Musl.Generated.StdioExitGccAtexitV4
import VerifiedLibraries.Musl.Generated.StdioExitGccCxaAtexitV4
import VerifiedLibraries.Musl.Generated.StdioExitGccFuncsOnExitV4

/-!
# ProofLib V5 GCC Musl 1.2.5 `atexit`, `__cxa_atexit`, `__funcs_on_exit`, & `__do_fini` Proofs
(`VerifiedLibraries.Musl.Proofs.StdioExit.GccAtexit`)

Layout-generic proofs for GCC-compiled musl 1.2.5 `atexit.o` and `crtend`/`__do_fini` templates:
1. `call` (`gccCallCanon`, `2` insns `mov x16, x0; br x16`): trampoline transporting any
   register-independent callback contract (`matchesNoRelocAtom`).
2. `__cxa_atexit` (`gccCxaAtexitCanon`, `50` insns, `stackNeed = 64`): ProofLib V5 (`MidProg`)
   proof for concrete registration (`slot < 32`) and general `cxaAtexitSpec` / `cxaAtexitCtxSpec`.
3. `atexit` (`gccAtexitCanon`, `5` insns): ProofLib V5 (`MidProg`) tail-call wrapper over
   `__cxa_atexit`, plus turnkey `gcc_atexit_first_sym_ok` (`atexitFirstSpec 64`).
4. `__funcs_on_exit` (`gccFuncsOnExitCanon`, `39` insns, `stackNeed = 64 + cbStackNeed`):
   ProofLib V5 (`MidProg`) proof for both `head = 0` (`funcsOnExitEmptySpec`) and general LIFO
   drain of `entries` (`entries.length ≤ 32`), plus turnkey `gcc_funcs_on_exit_empty_sym_ok` and
   `gcc_funcs_on_exit_one_sym_ok` (`funcsOnExitOneSpec`).
5. `__do_fini` (`gccDoFiniCanon`, `29` insns with GOT relocs): clean `sym_*` proof for
   `doFiniCxaNoopSpec` (`gcc_do_fini_cxa_noop_codeAtom_ok` / `gcc_do_fini_cxa_noop_atom_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.StdioExit

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.StdioExitGccAtexitV4
open VerifiedLibraries.Musl.Generated.StdioExitGccCxaAtexitV4
open VerifiedLibraries.Musl.Generated.StdioExitGccFuncsOnExitV4

/-! ## 1. Private Helpers -/

private theorem matchGpr0_elim {P : List (BitVec 64) → SepProp} {Q : SepProp}
    {args : List Val} (h : args = [] → P [] ⊢ Q) :
    matchGprList 0 args P ⊢ Q := by
  cases args with
  | nil => exact h rfl
  | cons _ _ => exact pure_elim False.elim

private theorem matchGpr1_elim {P : List (BitVec 64) → SepProp} {Q : SepProp}
    {args : List Val} (h : ∀ x0 : BitVec 64, args = [.int .w64 x0] → P [x0] ⊢ Q) :
    matchGprList 1 args P ⊢ Q := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons v0 rest =>
    cases v0 with
    | int w x0 =>
      cases w with
      | w64 =>
        cases rest with
        | nil => exact h x0 rfl
        | cons _ _ => exact pure_elim False.elim
      | w8 | w16 | w32 => exact pure_elim False.elim
    | v128 _ | bool _ => exact pure_elim False.elim

private theorem matchGpr2_elim {P : List (BitVec 64) → SepProp} {Q : SepProp}
    {args : List Val}
    (h : ∀ x0 x1 : BitVec 64, args = [.int .w64 x0, .int .w64 x1] → P [x0, x1] ⊢ Q) :
    matchGprList 2 args P ⊢ Q := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons v0 rest =>
    cases v0 with
    | int w0 x0 =>
      cases w0 with
      | w64 =>
        cases rest with
        | nil => exact pure_elim False.elim
        | cons v1 rest1 =>
          cases v1 with
          | int w1 x1 =>
            cases w1 with
            | w64 =>
              cases rest1 with
              | nil => exact h x0 x1 rfl
              | cons _ _ => exact pure_elim False.elim
            | w8 | w16 | w32 => exact pure_elim False.elim
          | v128 _ | bool _ => exact pure_elim False.elim
      | w8 | w16 | w32 => exact pure_elim False.elim
    | v128 _ | bool _ => exact pure_elim False.elim

private theorem sxtw_shl3_ofNat_le32 {n : Nat} (hn : n ≤ 32) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< (3 : Nat) = BitVec.ofNat 64 (8 * n) := by
  have hall : ∀ m : Fin 33,
      BitVec.signExtend 64 (BitVec.ofNat 32 m.val) <<< (3 : Nat) = BitVec.ofNat 64 (8 * m.val) := by
    decide
  exact hall ⟨n, by omega⟩

private theorem ofNat32_beq_32_false {n : Nat} (hn : n < 32) :
    (BitVec.ofNat 32 n == 32#32) = false := by
  have hall : ∀ m : Fin 32, (BitVec.ofNat 32 m.val == 32#32) = false := by decide
  exact hall ⟨n, hn⟩

private theorem ofNat32_add_one {n : Nat} (hn : n < 32) :
    BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  have hall : ∀ m : Fin 32,
      BitVec.ofNat 32 m.val + 1#32 = BitVec.ofNat 32 (m.val + 1) := by decide
  exact hall ⟨n, hn⟩

private theorem ofNat32_sub_one_succ (k : Nat) (hk : k < 32) :
    BitVec.ofNat 32 (k + 1) - 1#32 = BitVec.ofNat 32 k := by
  have hall : ∀ m : Fin 32,
      BitVec.ofNat 32 (m.val + 1) - 1#32 = BitVec.ofNat 32 m.val := by decide
  exact hall ⟨k, hk⟩

private theorem slt_zero_ofNat32_succ (k : Nat) (hk : k < 32) :
    (0#32).slt (BitVec.ofNat 32 (k + 1)) = true := by
  have hall : ∀ m : Fin 32,
      (0#32).slt (BitVec.ofNat 32 (m.val + 1)) = true := by decide
  exact hall ⟨k, hk⟩

private theorem readSlice_8_eq_leBytes64 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 (word64OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm

private theorem addr_add_shl_8 (base : BitVec 64) (n : Nat) :
    (base + BitVec.ofNat 64 (8 * n)) + 8#64 = base + BitVec.ofNat 64 (8 + 8 * n) := by
  bv_omega

private theorem addr_add_shl_264 (base : BitVec 64) (n : Nat) :
    (base + BitVec.ofNat 64 (8 * n)) + 264#64 = base + BitVec.ofNat 64 (264 + 8 * n) := by
  bv_omega

private theorem addr_add_succ_shl_256 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (8 * (k + 1))) + 256#64 = base + BitVec.ofNat 64 (264 + 8 * k) := by
  bv_omega

private theorem addr_add_succ_shl (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (8 * (k + 1)) = base + BitVec.ofNat 64 (8 + 8 * k) := by
  bv_omega

private theorem unlockNoopSpec_at_addr {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {entry lockAddr : BitVec 64}
    (hunlock : AbiCallOk onExit entry ctx (unlockNoopSpec .full)) :
    AbiCallOk onExit entry ctx
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = lockAddr⌝ ∗ ptsToU32 lockAddr .full 0#32
        post := fun _ _ => ptsToU32 lockAddr .full 0#32 } := by
  rw [AbiCallOk.def_iff] at hunlock ⊢
  intro rb cap hsp hcap
  dsimp only [unlockNoopSpec] at hunlock ⊢
  refine Reaches.assert_pure (φ := rb.x0 = lockAddr) (by sep_cancel) fun hx0 => ?_
  refine Reaches.conseq ?_ (fun pc' => ?_) (hunlock rb cap hsp hcap)
  · rw [hx0]; sep_cancel
  · refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hx0]; exact Entails.refl _

/-! ## 2. GCC `call` Trampoline (`mov x16, x0; br x16`, 2 insns) -/

private theorem gcc_call_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fn : BitVec 64} {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded gccCallCanonAtom pl)
    (hfn : AbiCallOk onExit fn ctx spec)
    (hpre_indep : ∀ rb1 rb2, spec.pre rb1 = spec.pre rb2)
    (hpost_indep : ∀ rb1 rb2 rb', spec.post rb1 rb' = spec.post rb2 rb') :
    AbiCallOk onExit (pl.atomAddr gccCallCanonAtom.id) ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜rb.x0 = fn⌝ ∗ spec.pre rb
        post := fun rb rb' => spec.post rb rb' } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  sep_rw [Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hcode)]
  refine Reaches.assert_pure (φ := rb.x0 = fn) (by sep_cancel) fun hx0 => ?_
  sym_steps to 0x04
  sym_step
  rw [hx0]
  let rb1 : MachineRegs :=
    { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6,
      x7 := rb.x7, x8 := rb.x8, x9 := rb.x9, x10 := rb.x10, x11 := rb.x11, x12 := rb.x12,
      x13 := rb.x13, x14 := rb.x14, x15 := rb.x15, x16 := rb.x0,
      x17 := rb.x17, x18 := rb.x18, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
      x29 := rb.x29, x30 := rb.x30, sp := rb.sp, pstate := rb.pstate, fpsr := rb.fpsr,
      simd := rb.simd }
  have hcall : Reaches onExit fn
      (ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp spec.stackNeed ∗ spec.pre rb1)
      (fun pc' => ⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb1 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb1.sp spec.stackNeed ∗ spec.post rb1 rb') :=
    hfn rb1 spec.stackNeed (by dsimp [rb1]; exact hsp) (Nat.le_refl _)
  have hrbEq :
      ({ x0 := fn, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6,
         x7 := rb.x7, x8 := rb.x8, x9 := rb.x9, x10 := rb.x10, x11 := rb.x11, x12 := rb.x12,
         x13 := rb.x13, x14 := rb.x14, x15 := rb.x15, x16 := fn,
         x17 := rb.x17, x18 := rb.x18, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
         x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
         x29 := rb.x29, x30 := rb.x30, sp := rb.sp, pstate := rb.pstate, fpsr := rb.fpsr,
         simd := { v0 := rb.simd.v0, v1 := rb.simd.v1, v2 := rb.simd.v2, v3 := rb.simd.v3,
                   v4 := rb.simd.v4, v5 := rb.simd.v5, v6 := rb.simd.v6, v7 := rb.simd.v7,
                   v8 := rb.simd.v8, v9 := rb.simd.v9, v10 := rb.simd.v10, v11 := rb.simd.v11,
                   v12 := rb.simd.v12, v13 := rb.simd.v13, v14 := rb.simd.v14, v15 := rb.simd.v15,
                   v16 := rb.simd.v16, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19,
                   v20 := rb.simd.v20, v21 := rb.simd.v21, v22 := rb.simd.v22, v23 := rb.simd.v23,
                   v24 := rb.simd.v24, v25 := rb.simd.v25, v26 := rb.simd.v26, v27 := rb.simd.v27,
                   v28 := rb.simd.v28, v29 := rb.simd.v29, v30 := rb.simd.v30, v31 := rb.simd.v31 } } :
        MachineRegs) = rb1 := by
    dsimp only [rb1]
    cases rb with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; simp_all
  rw [hrbEq]
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall)
  · intro pc'
    refine sepConj_mono (by dsimp [rb1]; exact Entails.refl _) (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hcs' => ?_
    have hcs0 : CalleeSavedPreserved rb rb' := by
      rcases hcs' with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp',
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      exact ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp',
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
    rw [hpost_indep rb1 rb rb']
    dsimp only [rb1]
    sep_cancel
  · rw [hpre_indep rb1 rb]
    dsimp only [rb1]
    sep_cancel

public section

/-- Arbitrary-`CodeAtom` proof for GCC musl 1.2.5 `call` (`mov x16, x0; br x16`) trampoline. -/
theorem gcc_call_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fn : BitVec 64} {spec : AbiSpec} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfn : AbiCallOk onExit fn ctx spec)
    (hpre_indep : ∀ rb1 rb2, spec.pre rb1 = spec.pre rb2)
    (hpost_indep : ∀ rb1 rb2 rb', spec.post rb1 rb' = spec.post rb2 rb')
    (hMatch : matchesNoRelocAtom gccCallCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜rb.x0 = fn⌝ ∗ spec.pre rb
        post := fun rb rb' => spec.post rb rb' } := by
  have hRemapCode :
      ctx ⊢ CodeAtomLoaded gccCallCanonAtom (constAtomAddrPlacement atom.id pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom (by rfl) (by rfl) hMatch)
  have hRes := gcc_call_canon_ok (pl := constAtomAddrPlacement atom.id pl)
    hRemapCode hfn hpre_indep hpost_indep
  simpa only [constAtomAddrPlacement] using hRes

/-- Canonical-atom proof for GCC musl 1.2.5 `call` trampoline. -/
theorem gcc_call_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fn : BitVec 64} {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded gccCallCanon pl)
    (hfn : AbiCallOk onExit fn ctx spec)
    (hpre_indep : ∀ rb1 rb2, spec.pre rb1 = spec.pre rb2)
    (hpost_indep : ∀ rb1 rb2 rb', spec.post rb1 rb' = spec.post rb2 rb') :
    AbiCallOk onExit (pl.atomAddr gccCallCanon.id) ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜rb.x0 = fn⌝ ∗ spec.pre rb
        post := fun rb rb' => spec.post rb rb' } :=
  gcc_call_canon_ok hcode hfn hpre_indep hpost_indep

end

/-! ## 3. GCC `__cxa_atexit` (`50` insns, `stackNeed = 64`) -/

private theorem gcc_cxa_atexit_concrete_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {headVal func arg : BitVec 64} {slot : Nat} {builtinBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded gccCxaAtexitCanonAtom pl)
    (hven_lock : pl.veneerAt gccCxaAtexitCanonAtom.id 0x28 = none)
    (hven_unlock : pl.veneerAt gccCxaAtexitCanonAtom.id 0x60 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full)) :
    AbiCallOk onExit (pl.atomAddr gccCxaAtexitCanonAtom.id) ctx
      { stackNeed := 64
        pre := fun rb =>
          ⌜rb.x0 = func ∧ rb.x1 = arg ∧ slot < 32 ∧ builtinBs.length = 520 ∧
            (headVal = pl.atomAddr gccAtexitBuiltinAtomId ∨ headVal = 0#64)⌝ ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
          ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full headVal ∗
          ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full (BitVec.ofNat 32 slot) ∗
          ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
          ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full (pl.atomAddr gccAtexitBuiltinAtomId) ∗
          ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full (BitVec.ofNat 32 (slot + 1)) ∗
          ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full
            (AtomSep.Pure.writeSlice
              (AtomSep.Pure.writeSlice builtinBs (8 + 8 * slot) (leBytes64 func))
              (264 + 8 * slot) (leBytes64 arg)) } := by
  let builtinAddr := pl.atomAddr gccAtexitBuiltinAtomId
  let headAddr := pl.atomAddr gccAtexitHeadAtomId
  let slotAddr := pl.atomAddr gccAtexitSlotAtomId
  let lockAddr := pl.atomAddr gccAtexitLockAtomId
  let bs1 := AtomSep.Pure.writeSlice builtinBs (8 + 8 * slot) (leBytes64 func)
  let bs2 := AtomSep.Pure.writeSlice bs1 (264 + 8 * slot) (leBytes64 arg)
  let lockV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 0
      (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
      (fun _ _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
  let unlockV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 0
      (fun xs => match xs with
        | [x0] => ⌜x0 = lockAddr⌝ ∗ ptsToU32 lockAddr .full 0#32
        | _ => ⌜False⌝)
      (fun _ _ => ptsToU32 lockAddr .full 0#32)
  let cxaV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 1
      (fun xs => match xs with
        | [x0, x1] =>
          ⌜x0 = func ∧ x1 = arg ∧ slot < 32 ∧ builtinBs.length = 520 ∧
            (headVal = builtinAddr ∨ headVal = 0#64)⌝ ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          ptsToU32 lockAddr .full 0#32 ∗
          ptsToU64 headAddr .full headVal ∗
          ptsToU32 slotAddr .full (BitVec.ofNat 32 slot) ∗
          ptsTo builtinAddr .full builtinBs
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ⌜r0 = 0#64⌝ ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          ptsToU32 lockAddr .full 0#32 ∗
          ptsToU64 headAddr .full builtinAddr ∗
          ptsToU32 slotAddr .full (BitVec.ofNat 32 (slot + 1)) ∗
          ptsTo builtinAddr .full bs2
        | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then headAddr
    else if s == 1 then lockAddr
    else if s == 2 then pl.symAddr "__lock"
    else if s == 3 then slotAddr
    else if s == 4 then pl.symAddr "__unlock"
    else if s == 5 then builtinAddr
    else if s == 10 then pl.atomAddr gccCxaAtexitCanonAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s => if s == 10 then 64 else 0
  let baseEnv : Arm64EnvCtx := Arm64EnvCtx.empty symAddr gccCxaAtexit_ccTable
  let ext : Arm64EnvCtx := (baseEnv.withCall 2 1 lockV4).withCall 4 1 unlockV4
  have hExt0 : Arm64ExtSound onExit ctx (baseEnv.withCall 2 1 lockV4) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0)
      (arm64ExtSound_empty symAddr gccCxaAtexit_ccTable stackOf)
      rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hlock
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0)
      hExt0 rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (unlockNoopSpec_at_addr (lockAddr := lockAddr) hunlock)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded gccCxaAtexitCanonAtom gccCxaAtexit_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk hl => ?_)
    have hall : ∀ r ∈ gccCxaAtexitCanonAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        isLiveAtomOffset gccCxaAtexit_hints r.offset →
        r.offset = 0x28 ∨ r.offset = 0x60 := by
      unfold isLiveAtomOffset; decide
    rcases hall r hr hk hl with h | h <;> rw [h]
    · exact hven_lock
    · exact hven_unlock
  let prog : MidProg :=
    MidProg.add MidProg.empty 10
      { fn := gccCxaAtexit_l2, cc := 0,
        abPred := FrameChunksAbLayout gccCxaAtexit_hints.frameSize gccCxaAtexit_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl
      (fun envCtx hSym _ _ hCalls =>
        gccCxaAtexit_lowerSoundWith_liveVeneers onExit pl ctx envCtx 0 (fun _ => 0)
          hcode hVen (fun _ _ => Nat.le_refl 0)
          (hCalls := fun desc calleeCc sig spec hMem hCc' hSig hCall => by
            simp only [gccCxaAtexit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 2 1 calleeCc sig spec hCc' hSig hCall
              have hSym2 : ext.symAddr 2 = pl.symAddr "__lock" := rfl
              rw [hSym2] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 4 1 calleeCc sig spec hCc' hSig hCall
              have hSym4 : ext.symAddr 4 = pl.symAddr "__unlock" := rfl
              rw [hSym4] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes)
          (hSyms := fun desc hMem => by
            simp only [gccCxaAtexit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, lockAddr, headAddr, builtinAddr, slotAddr,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp))
          (hDataRefs := fun desc hMem => by
            simp only [gccCxaAtexit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, lockAddr, headAddr, builtinAddr, slotAddr,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp)))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 10) (ccId := 0) (tp := 0#64) (spec := cxaV4)
    hLinked rfl rfl (fun args => by
      dsimp only [cxaV4, mkV4GprSpec]
      refine matchGpr2_elim fun x0 x1 hargs => ?_
      subst hargs
      dsimp only []
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hlt, hlen, hhead⟩ => ?_
      subst hx0; subst hx1
      have hCallLock : ext.calls 2 1 lockV4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      have hCallUnlock : ext.calls 4 1 unlockV4 := Or.inl ⟨rfl, rfl, rfl⟩
      have hb1 : 8 + 8 * slot + 8 ≤ builtinBs.length := by omega
      have hlen1 : bs1.length = 520 := by
        dsimp only [bs1]
        rw [AtomSep.Pure.writeSlice_length (by rw [leBytes64_length]; omega), hlen]
      have hb2 : 264 + 8 * slot + 8 ≤ bs1.length := by omega
      prog_inline
      intro ab _
      prog_steps
      prog_ext_call! hCallLock => _
      prog_steps
      by_cases hhead0 : headVal = 0#64
      · subst hhead0
        rw [beq_self_eq_true]; simp only [↓reduceIte]
        prog_steps
        rw [ofNat32_beq_32_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps
        have hSym5 : (progArch arm64V4Arch LeakModel.erased prog ext {} fun o _ => onExit o).symAddr ext 5 =
            builtinAddr := rfl
        rw [hSym5, sxtw_shl3_ofNat_le32 (by omega), ofNat32_add_one hlt, addr_add_shl_8 builtinAddr slot]
        refine Entails.trans
          (Q := ptsTo builtinAddr .full builtinBs ∗
            (ptsToU32 slotAddr .full (BitVec.ofNat 32 (slot + 1)) ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr))
          (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (Entails.of_eq (by
            rw [ptsTo_focus_eq (base := builtinAddr)
              (addr := builtinAddr + BitVec.ofNat 64 (8 + 8 * slot))
              (off := 8 + 8 * slot) (len := 8) rfl hb1, readSlice_8_eq_leBytes64 hb1]))) ?_)
        prog_steps
        refine Entails.trans
          (Q := (ptsTo (builtinAddr + BitVec.ofNat 64 (8 + 8 * slot)) .full (leBytes64 x0) ∗
              PtsToFocusedRest builtinAddr .full builtinBs (8 + 8 * slot) 8) ∗
            (ptsToU32 slotAddr .full (BitVec.ofNat 32 (slot + 1)) ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr))
          (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (ptsTo_unfocus_write
            (base := builtinAddr) (addr := builtinAddr + BitVec.ofNat 64 (8 + 8 * slot))
            (fullBs := builtinBs) (patch := leBytes64 x0) (outBs := bs1)
            (off := 8 + 8 * slot) (len := 8) rfl (leBytes64_length x0) rfl)) ?_)
        rw [addr_add_shl_264 builtinAddr slot]
        refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (by
          rw [ptsTo_focus_eq (base := builtinAddr)
            (addr := builtinAddr + BitVec.ofNat 64 (264 + 8 * slot))
            (off := 264 + 8 * slot) (len := 8) rfl hb2, readSlice_8_eq_leBytes64 hb2]))) ?_
        prog_steps
        refine Entails.trans
          (Q := (ptsTo (builtinAddr + BitVec.ofNat 64 (264 + 8 * slot)) .full (leBytes64 x1) ∗
              PtsToFocusedRest builtinAddr .full bs1 (264 + 8 * slot) 8) ∗
            (ptsToU32 slotAddr .full (BitVec.ofNat 32 (slot + 1)) ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr))
          (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (ptsTo_unfocus_write
            (base := builtinAddr) (addr := builtinAddr + BitVec.ofNat 64 (264 + 8 * slot))
            (fullBs := bs1) (patch := leBytes64 x1) (outBs := bs2)
            (off := 264 + 8 * slot) (len := 8) rfl (leBytes64_length x1) rfl)) ?_)
        prog_ext_call! hCallUnlock => _
        prog_steps
        dsimp only [matchGprList]
        exact pure_sepConj_intro_left rfl (by sep_perm)
      · have hheadEq : headVal = builtinAddr := by
          rcases hhead with h | h
          · exact h
          · exact absurd h hhead0
        subst hheadEq
        rw [beq_eq_false_iff_ne.mpr hhead0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps
        rw [ofNat32_beq_32_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps
        rw [sxtw_shl3_ofNat_le32 (by omega), ofNat32_add_one hlt, addr_add_shl_8 builtinAddr slot]
        refine Entails.trans
          (Q := ptsTo builtinAddr .full builtinBs ∗
            (ptsToU32 slotAddr .full (BitVec.ofNat 32 (slot + 1)) ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr))
          (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (Entails.of_eq (by
            rw [ptsTo_focus_eq (base := builtinAddr)
              (addr := builtinAddr + BitVec.ofNat 64 (8 + 8 * slot))
              (off := 8 + 8 * slot) (len := 8) rfl hb1, readSlice_8_eq_leBytes64 hb1]))) ?_)
        prog_steps
        refine Entails.trans
          (Q := (ptsTo (builtinAddr + BitVec.ofNat 64 (8 + 8 * slot)) .full (leBytes64 x0) ∗
              PtsToFocusedRest builtinAddr .full builtinBs (8 + 8 * slot) 8) ∗
            (ptsToU32 slotAddr .full (BitVec.ofNat 32 (slot + 1)) ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr))
          (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (ptsTo_unfocus_write
            (base := builtinAddr) (addr := builtinAddr + BitVec.ofNat 64 (8 + 8 * slot))
            (fullBs := builtinBs) (patch := leBytes64 x0) (outBs := bs1)
            (off := 8 + 8 * slot) (len := 8) rfl (leBytes64_length x0) rfl)) ?_)
        rw [addr_add_shl_264 builtinAddr slot]
        refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (by
          rw [ptsTo_focus_eq (base := builtinAddr)
            (addr := builtinAddr + BitVec.ofNat 64 (264 + 8 * slot))
            (off := 264 + 8 * slot) (len := 8) rfl hb2, readSlice_8_eq_leBytes64 hb2]))) ?_
        prog_steps
        refine Entails.trans
          (Q := (ptsTo (builtinAddr + BitVec.ofNat 64 (264 + 8 * slot)) .full (leBytes64 x1) ∗
              PtsToFocusedRest builtinAddr .full bs1 (264 + 8 * slot) 8) ∗
            (ptsToU32 slotAddr .full (BitVec.ofNat 32 (slot + 1)) ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr))
          (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (ptsTo_unfocus_write
            (base := builtinAddr) (addr := builtinAddr + BitVec.ofNat 64 (264 + 8 * slot))
            (fullBs := bs1) (patch := leBytes64 x1) (outBs := bs2)
            (off := 264 + 8 * slot) (len := 8) rfl (leBytes64_length x1) rfl)) ?_)
        prog_ext_call! hCallUnlock => _
        prog_steps
        dsimp only [matchGprList]
        exact pure_sepConj_intro_left rfl (by sep_perm))
  exact hAbi.conseq (Nat.le_refl 64)
    (fun _ => by dsimp only [cxaV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)
    (fun _ _ => by dsimp only [cxaV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)

private theorem gcc_cxa_atexit_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)} {func arg : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded gccCxaAtexitCanonAtom pl)
    (hven_lock : pl.veneerAt gccCxaAtexitCanonAtom.id 0x28 = none)
    (hven_unlock : pl.veneerAt gccCxaAtexitCanonAtom.id 0x60 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full)) :
    AbiCallOk onExit (pl.atomAddr gccCxaAtexitCanonAtom.id) ctx
      (cxaAtexitSpec 64 (pl.symAddr "__libc") dqLibc
        (pl.atomAddr gccAtexitLockAtomId) (pl.atomAddr gccAtexitHeadAtomId)
        (pl.atomAddr gccAtexitSlotAtomId) (pl.atomAddr gccAtexitBuiltinAtomId)
        entries func arg) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [cxaAtexitSpec, AtexitState]
  refine Reaches.assert_pure (φ := rb.x0 = func ∧ rb.x1 = arg ∧ entries.length < 32)
    (by sep_cancel) fun ⟨hx0, hx1, hlt⟩ => ?_
  refine Reaches.mono_pre (P' :=
    (∃ₛ headVal, ∃ₛ builtinBs,
      ⌜entries.length ≤ 32 ∧
        (headVal = pl.atomAddr gccAtexitBuiltinAtomId ∨ (headVal = 0#64 ∧ entries = [])) ∧
        AtexitBuiltinMatches builtinBs entries⌝ ∗
      ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
      ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full headVal ∗
      ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full (BitVec.ofNat 32 entries.length) ∗
      ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs) ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]))
    (by sep_cancel) ?_
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine Reaches.exists_left fun headVal => ?_
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine Reaches.exists_left fun builtinBs => ?_
  refine Reaches.assert_pure
    (φ := entries.length ≤ 32 ∧
      (headVal = pl.atomAddr gccAtexitBuiltinAtomId ∨ (headVal = 0#64 ∧ entries = [])) ∧
      AtexitBuiltinMatches builtinBs entries)
    (by sep_cancel) fun ⟨_, hhead, hmatch⟩ => ?_
  have hConc := gcc_cxa_atexit_concrete_canon_ok (onExit := onExit)
    (dqLibc := dqLibc) (headVal := headVal) (func := func) (arg := arg)
    (slot := entries.length) (builtinBs := builtinBs) hcode hven_lock hven_unlock hlock hunlock
  rw [AbiCallOk.def_iff] at hConc
  have hHeadDisj : headVal = pl.atomAddr gccAtexitBuiltinAtomId ∨ headVal = 0#64 :=
    hhead.elim Or.inl (fun h => Or.inr h.1)
  have hMatch' := atexitBuiltinMatches_append (func := func) (arg := arg) hmatch hlt
  refine Reaches.conseq ?_ (fun pc' => ?_) (hConc rb cap hsp hcap)
  · dsimp only []
    have hPure : rb.x0 = func ∧ rb.x1 = arg ∧ entries.length < 32 ∧ builtinBs.length = 520 ∧
        (headVal = pl.atomAddr gccAtexitBuiltinAtomId ∨ headVal = 0#64) :=
      ⟨hx0, hx1, hlt, hmatch.1, hHeadDisj⟩
    sep_cancel
  · refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only []
    refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left hr0 ?_
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ (pl.atomAddr gccAtexitBuiltinAtomId))
    refine Entails.trans ?_ (sepExists_intro _
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice builtinBs (8 + 8 * entries.length) (leBytes64 func))
        (264 + 8 * entries.length) (leBytes64 arg)))
    have hLenApp : (entries ++ [(func, arg)]).length = entries.length + 1 := by simp
    rw [hLenApp]
    exact pure_sepConj_intro_left ⟨by omega, Or.inl rfl, hMatch'⟩ (by sep_perm)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for GCC musl 1.2.5 `__cxa_atexit` (`entries.length < 32`,
    `stackNeed = 64`). -/
theorem gcc_cxa_atexit_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)} {func arg : BitVec 64}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_lock : pl.veneerAt atom.id 0x28 = none)
    (hven_unlock : pl.veneerAt atom.id 0x60 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hMatch : matchesCodeAtomTemplate idMap gccCxaAtexitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (cxaAtexitSpec 64 (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        entries func arg) := by
  have hId : idMap gccCxaAtexitCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded gccCxaAtexitCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hRes := gcc_cxa_atexit_canon_ok (pl := remapAtomPlacement idMap pl)
    (entries := entries) (func := func) (arg := arg) hRemapCode
    (by simp [remapAtomPlacement, hId, hven_lock])
    (by simp [remapAtomPlacement, hId, hven_unlock]) hlock hunlock
  simpa only [remapAtomPlacement, hId] using hRes

/-- Canonical-atom ProofLib V5 proof for GCC musl 1.2.5 `__cxa_atexit`. -/
theorem gcc_cxa_atexit_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)} {func arg : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded gccCxaAtexitCanon pl)
    (hven_lock : pl.veneerAt gccCxaAtexitCanon.id 0x28 = none)
    (hven_unlock : pl.veneerAt gccCxaAtexitCanon.id 0x60 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full)) :
    AbiCallOk onExit (pl.atomAddr gccCxaAtexitCanon.id) ctx
      (cxaAtexitSpec 64 (pl.symAddr "__libc") dqLibc
        (pl.atomAddr gccAtexitLockAtomId) (pl.atomAddr gccAtexitHeadAtomId)
        (pl.atomAddr gccAtexitSlotAtomId) (pl.atomAddr gccAtexitBuiltinAtomId)
        entries func arg) :=
  gcc_cxa_atexit_canon_ok hcode hven_lock hven_unlock hlock hunlock

/-- Symbol-address ProofLib V5 proof for GCC musl 1.2.5 `__cxa_atexit`. -/
theorem gcc_cxa_atexit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)} {func arg : BitVec 64}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__cxa_atexit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_lock : pl.veneerAt atom.id 0x28 = none)
    (hven_unlock : pl.veneerAt atom.id 0x60 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hMatch : matchesCodeAtomTemplate idMap gccCxaAtexitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__cxa_atexit") ctx
      (cxaAtexitSpec 64 (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        entries func arg) := by
  rw [hsym]
  exact gcc_cxa_atexit_codeAtom_ok hcode hven_lock hven_unlock hlock hunlock hMatch

/-- Persistent-`ctx` symbol-address proof for GCC musl 1.2.5 `__cxa_atexit`. -/
theorem gcc_cxa_atexit_ctx_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {entries : List (BitVec 64 × BitVec 64)} {func arg : BitVec 64}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__cxa_atexit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnl : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hven_lock : pl.veneerAt atom.id 0x28 = none)
    (hven_unlock : pl.veneerAt atom.id 0x60 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hMatch : matchesCodeAtomTemplate idMap gccCxaAtexitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__cxa_atexit") ctx
      (cxaAtexitCtxSpec 64
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        entries func arg) := by
  have hBase := gcc_cxa_atexit_sym_ok (entries := entries) (func := func) (arg := arg)
    hsym hcode hven_lock hven_unlock hlock hunlock hMatch
  have hPerm : AbiCallOk onExit (pl.symAddr "__cxa_atexit") ctx
      { stackNeed := 64
        pre := fun rb => ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          (cxaAtexitCtxSpec 64
            (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
            (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
            entries func arg).pre rb
        post := fun rb rb' => ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          (cxaAtexitCtxSpec 64
            (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
            (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
            entries func arg).post rb rb' } :=
    hBase.conseq (Nat.le_refl 64)
      (fun _ => by dsimp only [cxaAtexitCtxSpec, cxaAtexitSpec]; sep_perm)
      (fun _ _ => by dsimp only [cxaAtexitCtxSpec, cxaAtexitSpec]; sep_perm)
  exact abiCallOk_absorb_pers_pre hnl hPerm

end

/-! ## 4. GCC `atexit` (`5` insns) -/

private theorem gcc_atexit_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fn : BitVec 64} {cxaStack : Nat} {P Q : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded gccAtexitCanonAtom pl)
    (hven_cxa : pl.veneerAt gccAtexitCanonAtom.id 0x10 = none)
    (hcxa : AbiCallOk onExit (pl.symAddr "__cxa_atexit") ctx
      { stackNeed := cxaStack
        pre := fun rb => ⌜rb.x0 = pl.atomAddr gccCallAtomId ∧ rb.x1 = fn⌝ ∗ P
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr gccAtexitCanonAtom.id) ctx
      { stackNeed := cxaStack
        pre := fun rb => ⌜rb.x0 = fn⌝ ∗ P
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q } := by
  let callAddr := pl.atomAddr gccCallAtomId
  let cxaV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 3 1
      (fun xs => match xs with
        | [x0, x1, _] => ⌜x0 = callAddr ∧ x1 = fn⌝ ∗ P
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ Q | _ => ⌜False⌝)
  let atxV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 1 1
      (fun xs => match xs with | [x0] => ⌜x0 = fn⌝ ∗ P | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ Q | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then callAddr
    else if s == 1 then pl.symAddr "__cxa_atexit"
    else if s == 10 then pl.atomAddr gccAtexitCanonAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s == 1 then cxaStack else if s == 10 then 0 + cxaStack else 0
  let baseEnv : Arm64EnvCtx := Arm64EnvCtx.empty symAddr gccAtexit_ccTable
  let ext : Arm64EnvCtx := baseEnv.withCall 1 1 cxaV4
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 3) (nRets := 1)
      (arm64ExtSound_empty symAddr gccAtexit_ccTable stackOf)
      rfl (Nat.le_refl cxaStack)
      (fun _ => Entails.refl _)
      (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) hcxa
  have hVen : ctx ⊢ AtomVeneersLoaded gccAtexitCanonAtom pl := by
    refine Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ gccAtexitCanonAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x10 := by decide
    rw [hall r hr hk]; exact hven_cxa
  let prog : MidProg :=
    MidProg.add MidProg.empty 10
      { fn := gccAtexit_l2, cc := 0,
        abPred := FrameChunksAbLayout gccAtexit_hints.frameSize gccAtexit_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl
      (fun envCtx hSym _ _ hCalls =>
        gccAtexit_lowerSoundWith onExit pl ctx envCtx cxaStack (fun _ => cxaStack)
          hcode hVen (fun _ _ => Nat.le_refl cxaStack)
          (fun desc calleeCc sig spec hMem hCc' hSig hCall => by
            simp only [gccAtexit_hints, List.mem_singleton] at hMem
            subst hMem
            refine ⟨rfl, ?_⟩
            have hRes := hCalls 1 1 calleeCc sig spec hCc' hSig hCall
            have hSym1 : ext.symAddr 1 = pl.symAddr "__cxa_atexit" := rfl
            rw [hSym1] at hRes
            simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
              BitVec.add_zero] using hRes)
          (fun desc hMem => by
            simp only [gccAtexit_hints, List.mem_singleton] at hMem
            subst hMem
            rw [hSym]
            dsimp only [ext, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
              Arm64EnvCtx.empty, symAddr, callAddr,
              LinkPlacement.resolveTarget, LinkPlacement.targetBase]
            simp))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 10) (ccId := 0) (tp := 0#64) (spec := atxV4)
    hLinked rfl rfl (fun args => by
      dsimp only [atxV4, mkV4GprSpec]
      refine matchGpr1_elim fun x0 hargs => ?_
      subst hargs
      dsimp only []
      refine pure_sepConj_elim_left fun hx0 => ?_
      subst hx0
      prog_inline
      intro ab _
      prog_steps
      prog_ext_call! => r0
      dsimp only [matchGprList]
      sep_perm)
  exact hAbi.conseq (by change 0 + cxaStack ≤ cxaStack; omega)
    (fun _ => by dsimp only [atxV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)
    (fun _ _ => by dsimp only [atxV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for GCC musl 1.2.5 `atexit(fn)` over any
    `__cxa_atexit` contract. -/
theorem gcc_atexit_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {fn : BitVec 64} {cxaStack : Nat} {P Q : SepProp}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_cxa : pl.veneerAt atom.id 0x10 = none)
    (hcxa : AbiCallOk onExit (pl.symAddr "__cxa_atexit") ctx
      { stackNeed := cxaStack
        pre := fun rb => ⌜rb.x0 = pl.atomAddr (idMap gccCallAtomId) ∧ rb.x1 = fn⌝ ∗ P
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q })
    (hMatch : matchesCodeAtomTemplate idMap gccAtexitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := cxaStack
        pre := fun rb => ⌜rb.x0 = fn⌝ ∗ P
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q } := by
  have hId : idMap gccAtexitCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded gccAtexitCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hRes := gcc_atexit_canon_ok (pl := remapAtomPlacement idMap pl)
    (fn := fn) (cxaStack := cxaStack) (P := P) (Q := Q) hRemapCode
    (by simp [remapAtomPlacement, hId, hven_cxa]) hcxa
  simpa only [remapAtomPlacement, hId] using hRes

/-- Turnkey symbol-address proof for GCC musl 1.2.5 `atexit(fn)` on an initially empty
    `atexit` list (`atexitFirstSpec 64`). -/
theorem gcc_atexit_first_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {fn : BitVec 64}
    {idMap : AtomId → AtomId} {atxAtom cxaAtom : CodeAtom}
    (hsym : pl.symAddr "atexit" = pl.atomAddr atxAtom.id)
    (hcxa_sym : pl.symAddr "__cxa_atexit" = pl.atomAddr cxaAtom.id)
    (hcode_atx : ctx ⊢ CodeAtomLoaded atxAtom pl)
    (hcode_cxa : ctx ⊢ CodeAtomLoaded cxaAtom pl)
    (hven_cxa : pl.veneerAt atxAtom.id 0x10 = none)
    (hven_lock : pl.veneerAt cxaAtom.id 0x28 = none)
    (hven_unlock : pl.veneerAt cxaAtom.id 0x60 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hMatchAtx : matchesCodeAtomTemplate idMap gccAtexitCanon atxAtom = true := by decide)
    (hMatchCxa : matchesCodeAtomTemplate idMap gccCxaAtexitCanon cxaAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "atexit") ctx
      (atexitFirstSpec 64 (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        (pl.atomAddr (idMap gccCallAtomId)) fn) := by
  have hCxaId : idMap gccCxaAtexitCanonAtom.id = cxaAtom.id := by
    unfold matchesCodeAtomTemplate at hMatchCxa
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatchCxa
    exact hMatchCxa.1.1.1.1
  have hRemapCxa : ctx ⊢ CodeAtomLoaded gccCxaAtexitCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode_cxa (codeAtomLoaded_of_matchesCodeAtomTemplate hMatchCxa)
  have hConc := gcc_cxa_atexit_concrete_canon_ok (pl := remapAtomPlacement idMap pl)
    (dqLibc := dqLibc) (headVal := 0#64) (func := pl.atomAddr (idMap gccCallAtomId))
    (arg := fn) (slot := 0) (builtinBs := List.replicate 520 0#8)
    hRemapCxa
    (by simp [remapAtomPlacement, hCxaId, hven_lock])
    (by simp [remapAtomPlacement, hCxaId, hven_unlock]) hlock hunlock
  simp only [remapAtomPlacement, hCxaId] at hConc
  have hCxaWrap : AbiCallOk onExit (pl.symAddr "__cxa_atexit") ctx
      { stackNeed := 64
        pre := fun rb => ⌜rb.x0 = pl.atomAddr (idMap gccCallAtomId) ∧ rb.x1 = fn⌝ ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          AtexitEmptyStateAt (pl.atomAddr (idMap gccAtexitLockAtomId))
            (pl.atomAddr (idMap gccAtexitHeadAtomId))
            (pl.atomAddr (idMap gccAtexitSlotAtomId))
            (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          AtexitOneStateAt (pl.atomAddr (idMap gccAtexitLockAtomId))
            (pl.atomAddr (idMap gccAtexitHeadAtomId))
            (pl.atomAddr (idMap gccAtexitSlotAtomId))
            (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
            (pl.atomAddr (idMap gccCallAtomId)) fn } := by
    rw [hcxa_sym]
    refine hConc.conseq (Nat.le_refl 64) (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only [AtexitEmptyStateAt]
      refine pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_
      have hP : rb.x0 = pl.atomAddr (idMap gccCallAtomId) ∧ rb.x1 = fn ∧ 0 < 32 ∧
          (List.replicate 520 (0#8)).length = 520 ∧
          ((0#64 : BitVec 64) = pl.atomAddr (idMap gccAtexitBuiltinAtomId) ∨ True) :=
        ⟨h0, h1, by omega, List.length_replicate, Or.inr trivial⟩
      exact pure_sepConj_intro_left hP (by sep_perm)
    · dsimp only [AtexitOneStateAt]
      refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left hr0 (by sep_perm)
  rw [hsym]
  have hAtx := gcc_atexit_codeAtom_ok hcode_atx hven_cxa hCxaWrap hMatchAtx
  exact hAtx.conseq (Nat.le_refl 64)
    (fun _ => by dsimp only [atexitFirstSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [atexitFirstSpec]; exact Entails.refl _)

end

/-! ## 5. GCC `__funcs_on_exit` (`39` insns, `stackNeed = 64 + cbStackNeed`) -/

private theorem gccFuncsOnExit_lowerSound_max {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded gccFuncsOnExitCanonAtom gccFuncsOnExit_hints pl)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ gccFuncsOnExit_hints.callees →
      gccFuncsOnExit_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc 0 desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ (desc : Arm64AtomSymDesc),
      desc ∈ gccFuncsOnExit_hints.syms →
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc),
      desc ∈ gccFuncsOnExit_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ gccFuncsOnExit_hints.indCalls →
      gccFuncsOnExit_ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then gccFuncsOnExit_hints.frameSize + maxCalleeStack
                    else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr gccFuncsOnExitCanonAtom.id) ctx envCtx
      gccFuncsOnExit_cc (gccFuncsOnExit_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout gccFuncsOnExit_hints.frameSize gccFuncsOnExit_hints.chunks)
      gccFuncsOnExit_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit gccFuncsOnExitCanonAtom
    pl ctx gccFuncsOnExit_ccTable gccFuncsOnExit_cc gccFuncsOnExit_hints gccFuncsOnExit_l1 envCtx
    maxCalleeStack (fun _ => 0) rfl (fun _ hl => hl) (by decide) hCode hVen
    gccFuncsOnExit_atom_ok
    (fun _ _ => Nat.zero_le maxCalleeStack)
    (fun desc calleeCc sig spec hMem hCc hSig hCall =>
      hCalls desc calleeCc sig spec hMem hCc hSig hCall)
    (hSyms := hSyms)
    (hDataRefs := hDataRefs)
    (hIndStackLe := fun _ hd => by simp [gccFuncsOnExit_hints] at hd)
    (hCallsInd := fun _ _ _ _ _ hd => by simp [gccFuncsOnExit_hints] at hd)
    (hIndCalls := hIndCalls)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers gccFuncsOnExit_l2 gccFuncsOnExit_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers
      gccFuncsOnExit_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
  have hAllocEq : gccFuncsOnExit_l2.allocas = gccFuncsOnExit_l1.allocas := by
    rw [gccFuncsOnExit_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines hAllocEq (Entails.refl _) hRef hL1

private theorem gcc_funcs_on_exit_empty_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {dqLibc : Dfrac}
    (hcode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanonAtom pl)
    (hven_lock : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x24 = none)
    (hven_unlock : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc)) :
    AbiCallOk onExit (pl.atomAddr gccFuncsOnExitCanonAtom.id) ctx
      (funcsOnExitEmptySpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr gccAtexitHeadAtomId)) := by
  let lockAddr := pl.atomAddr gccAtexitLockAtomId
  let headAddr := pl.atomAddr gccAtexitHeadAtomId
  let slotAddr := pl.atomAddr gccAtexitSlotAtomId
  let lockV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 0
      (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
      (fun _ _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
  let foeV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 0 0
      (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗ ptsToU64 headAddr .full 0#64)
      (fun _ _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗ ptsToU64 headAddr .full 0#64)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then lockAddr
    else if s == 1 then headAddr
    else if s == 2 then pl.symAddr "__lock"
    else if s == 3 then slotAddr
    else if s == 4 then pl.symAddr "__unlock"
    else if s == 10 then pl.atomAddr gccFuncsOnExitCanonAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s => if s == 10 then 64 else 0
  let baseEnv : Arm64EnvCtx := Arm64EnvCtx.empty symAddr gccFuncsOnExit_ccTable
  let ext : Arm64EnvCtx := baseEnv.withCall 2 1 lockV4
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0)
      (arm64ExtSound_empty symAddr gccFuncsOnExit_ccTable stackOf)
      rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hlock
  have hVen : ctx ⊢ AtomLiveVeneersLoaded gccFuncsOnExitCanonAtom gccFuncsOnExit_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk _ => ?_)
    have hall : ∀ r ∈ gccFuncsOnExitCanonAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        r.offset = 0x24 ∨ r.offset = 0x44 ∨ r.offset = 0x54 := by decide
    rcases hall r hr hk with h | h | h <;> rw [h]
    · exact hven_lock
    · exact hven_unlock
    · exact hven_lock2
  let prog : MidProg :=
    MidProg.add MidProg.empty 10
      { fn := gccFuncsOnExit_l2, cc := 0,
        abPred := FrameChunksAbLayout gccFuncsOnExit_hints.frameSize gccFuncsOnExit_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl
      (fun envCtx hSym hInd _ hCalls =>
        gccFuncsOnExit_lowerSound_max pl ctx envCtx 0 hcode hVen
          (fun desc calleeCc sig spec hMem hCc' hSig hCall => by
            simp only [gccFuncsOnExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 2 1 calleeCc sig spec hCc' hSig hCall
              have hSym2 : ext.symAddr 2 = pl.symAddr "__lock" := rfl
              rw [hSym2] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 4 1 calleeCc sig spec hCc' hSig hCall
              have hSym4 : ext.symAddr 4 = pl.symAddr "__unlock" := rfl
              rw [hSym4] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes)
          (fun desc hMem => by
            simp only [gccFuncsOnExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, lockAddr, headAddr, slotAddr,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp))
          (fun desc hMem => by
            simp only [gccFuncsOnExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, lockAddr, headAddr, slotAddr,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp))
          (fun _ _ _ _ _ _ hci => by
            rw [hInd] at hci
            simp [ext, baseEnv, Arm64EnvCtx.empty] at hci))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 10) (ccId := 0) (tp := 0#64) (spec := foeV4)
    hLinked rfl rfl (fun args => by
      dsimp only [foeV4, mkV4GprSpec]
      refine matchGpr0_elim fun hargs => ?_
      subst hargs
      prog_inline
      intro ab _
      prog_steps
      prog_ext_call! => _
      prog_steps
      dsimp only [matchGprList]
      sep_perm)
  exact hAbi.conseq (Nat.le_refl 64)
    (fun _ => by dsimp only [funcsOnExitEmptySpec, AtexitHeadNullAt, foeV4, mkV4GprSpec,
      matchGprList]; exact Entails.refl _)
    (fun _ _ => by dsimp only [funcsOnExitEmptySpec, AtexitHeadNullAt, foeV4, mkV4GprSpec,
      matchGprList]; exact Entails.refl _)

private theorem gcc_funcs_on_exit_nonempty_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)}
    {builtinBs : List (BitVec 8)} {cbStackNeed : Nat} {R : Nat → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanonAtom pl)
    (hbuiltin_ne0 : pl.atomAddr gccAtexitBuiltinAtomId ≠ 0#64)
    (hven_lock : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x24 = none)
    (hven_unlock : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hcb : ∀ (i : Nat) (hi : i < entries.length),
      AbiCallOk onExit entries[i].1 ctx
        (atexitCallbackSpec entries[i].2 cbStackNeed (R (i + 1)) (R i))) :
    AbiCallOk onExit (pl.atomAddr gccFuncsOnExitCanonAtom.id) ctx
      { stackNeed := 64 + cbStackNeed
        pre := fun _ =>
          ⌜entries.length ≤ 32 ∧ AtexitBuiltinMatches builtinBs entries⌝ ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
          ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full (pl.atomAddr gccAtexitBuiltinAtomId) ∗
          ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full (BitVec.ofNat 32 entries.length) ∗
          ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs ∗
          R entries.length
        post := fun _ _ =>
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
          ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full 0#64 ∗
          ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full 32#32 ∗
          ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs ∗
          R 0 } := by
  let lockAddr := pl.atomAddr gccAtexitLockAtomId
  let headAddr := pl.atomAddr gccAtexitHeadAtomId
  let slotAddr := pl.atomAddr gccAtexitSlotAtomId
  let builtinAddr := pl.atomAddr gccAtexitBuiltinAtomId
  let lockV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 0
      (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
      (fun _ _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8])
  let unlockV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 0
      (fun xs => match xs with
        | [x0] => ⌜x0 = lockAddr⌝ ∗ ptsToU32 lockAddr .full 0#32
        | _ => ⌜False⌝)
      (fun _ _ => ptsToU32 lockAddr .full 0#32)
  let cbV4 (i : Fin entries.length) : V4CallSpec SepProp :=
    mkV4GprSpec 2 1 0
      (fun xs => match xs with
        | [x0] => ⌜x0 = entries[i.val].2⌝ ∗ R (i.val + 1)
        | _ => ⌜False⌝)
      (fun _ _ => R i.val)
  let foeV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 0 0
      (fun _ =>
        ⌜entries.length ≤ 32 ∧ AtexitBuiltinMatches builtinBs entries⌝ ∗
        ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
        ptsToU32 lockAddr .full 0#32 ∗
        ptsToU64 headAddr .full builtinAddr ∗
        ptsToU32 slotAddr .full (BitVec.ofNat 32 entries.length) ∗
        ptsTo builtinAddr .full builtinBs ∗
        R entries.length)
      (fun _ _ =>
        ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
        ptsToU32 lockAddr .full 0#32 ∗
        ptsToU64 headAddr .full 0#64 ∗
        ptsToU32 slotAddr .full 32#32 ∗
        ptsTo builtinAddr .full builtinBs ∗
        R 0)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then lockAddr
    else if s == 1 then headAddr
    else if s == 2 then pl.symAddr "__lock"
    else if s == 3 then slotAddr
    else if s == 4 then pl.symAddr "__unlock"
    else if s == 10 then pl.atomAddr gccFuncsOnExitCanonAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s => if s == 10 then 64 + cbStackNeed else 0
  let baseEnv : Arm64EnvCtx := Arm64EnvCtx.empty symAddr gccFuncsOnExit_ccTable
  let callEnv : Arm64EnvCtx := (baseEnv.withCall 2 1 lockV4).withCall 4 1 unlockV4
  let ext : Arm64EnvCtx :=
    { callEnv with
      callsInd := fun tgt cc sp =>
        ∃ i : Fin entries.length, tgt = entries[i.val].1 ∧ cc = 2 ∧ sp = cbV4 i }
  have hExt0 : Arm64ExtSound onExit ctx (baseEnv.withCall 2 1 lockV4) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0)
      (arm64ExtSound_empty symAddr gccFuncsOnExit_ccTable stackOf)
      rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hlock
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0)
      hExt0 rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (unlockNoopSpec_at_addr (lockAddr := lockAddr) hunlock)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded gccFuncsOnExitCanonAtom gccFuncsOnExit_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk _ => ?_)
    have hall : ∀ r ∈ gccFuncsOnExitCanonAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        r.offset = 0x24 ∨ r.offset = 0x44 ∨ r.offset = 0x54 := by decide
    rcases hall r hr hk with h | h | h <;> rw [h]
    · exact hven_lock
    · exact hven_unlock
    · exact hven_lock2
  let prog : MidProg :=
    MidProg.add MidProg.empty 10
      { fn := gccFuncsOnExit_l2, cc := 0,
        abPred := FrameChunksAbLayout gccFuncsOnExit_hints.frameSize gccFuncsOnExit_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl
      (fun envCtx hSym hInd _ hCalls =>
        gccFuncsOnExit_lowerSound_max pl ctx envCtx cbStackNeed hcode hVen
          (fun desc calleeCc sig spec hMem hCc' hSig hCall => by
            simp only [gccFuncsOnExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 2 1 calleeCc sig spec hCc' hSig hCall
              have hSym2 : ext.symAddr 2 = pl.symAddr "__lock" := rfl
              rw [hSym2] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes
            · refine ⟨rfl, ?_⟩
              have hRes := hCalls 4 1 calleeCc sig spec hCc' hSig hCall
              have hSym4 : ext.symAddr 4 = pl.symAddr "__unlock" := rfl
              rw [hSym4] at hRes
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hRes)
          (fun desc hMem => by
            simp only [gccFuncsOnExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, callEnv, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, lockAddr, headAddr, slotAddr,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp))
          (fun desc hMem => by
            simp only [gccFuncsOnExit_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl <;>
              (rw [hSym]; dsimp only [ext, callEnv, baseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
                Arm64EnvCtx.empty, symAddr, lockAddr, headAddr, slotAddr,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase];
               simp))
          (fun desc calleeCc targetPc spec hMem hCc' hci => by
            simp only [gccFuncsOnExit_hints, List.mem_singleton] at hMem
            subst hMem
            rw [hInd] at hci
            rcases hci with ⟨i, rfl, _, rfl⟩
            change some (aapcs64CallConv 1 0 0 0 false) = some calleeCc at hCc'
            cases hCc'
            refine ⟨cbStackNeed, CallSig.c 1 0 cbStackNeed .sysv, Nat.le_refl cbStackNeed, rfl, ?_⟩
            exact FnSpecAt.ofAbiCallOk (ccId := 2) (nArgs := 1) (nRets := 0)
              (abiSpec := atexitCallbackSpec entries[i.val].2 cbStackNeed (R (i.val + 1)) (R i.val))
              (preFn := fun xs => match xs with
                | [x0] => ⌜x0 = entries[i.val].2⌝ ∗ R (i.val + 1)
                | _ => ⌜False⌝)
              (postFn := fun _ _ => R i.val)
              (Nat.le_refl cbStackNeed)
              (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
              (hcb i.val i.isLt)))
  have hAbi := abiCallOk_of_wpProgCall_noTpidr (sym := 10) (ccId := 0) (tp := 0#64) (spec := foeV4)
    hLinked rfl rfl (fun args => by
      dsimp only [foeV4, mkV4GprSpec]
      refine matchGpr0_elim fun hargs => ?_
      subst hargs
      refine pure_sepConj_elim_left fun ⟨hlen, hmatch⟩ => ?_
      have hCallLock : ext.calls 2 1 lockV4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      have hCallUnlock : ext.calls 4 1 unlockV4 := Or.inl ⟨rfl, rfl, rfl⟩
      prog_inline
      intro ab _
      prog_steps
      prog_ext_call! hCallLock => _
      prog_steps
      rw [bne_iff_ne.mpr hbuiltin_ne0]; simp only [↓reduceIte]
      have hLoop : ∀ (k : Nat) (hk : k ≤ entries.length),
          (ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
            ptsToU32 lockAddr .full 0#32 ∗
            ptsToU64 headAddr .full builtinAddr ∗
            ptsToU32 slotAddr .full (BitVec.ofNat 32 k) ∗
            ptsTo builtinAddr .full builtinBs ∗
            R k) ⊢
          wpBlockTerm (progArch arm64V4Arch LeakModel.erased prog ext {} fun o _ => onExit o)
            LeakModel.erased ext {} gccFuncsOnExit_l2 ab
            (fun rets => matchGprList 0 [] fun _ => matchGprList 0 rets fun _ =>
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗
              ptsToU64 headAddr .full 0#64 ∗
              ptsToU32 slotAddr .full 32#32 ∗
              ptsTo builtinAddr .full builtinBs ∗ R 0)
            (fun rets => matchGprList 0 [] fun _ => matchGprList 0 rets fun _ =>
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
              ptsToU32 lockAddr .full 0#32 ∗
              ptsToU64 headAddr .full 0#64 ∗
              ptsToU32 slotAddr .full 32#32 ∗
              ptsTo builtinAddr .full builtinBs ∗ R 0)
            (fun o _ => onExit o) 2
            [Val.int .w64 builtinAddr,
              Val.int .w64
                ((progArch arm64V4Arch LeakModel.erased prog ext {} fun o _ => onExit o).symAddr ext 3),
              Val.int .w64
                ((progArch arm64V4Arch LeakModel.erased prog ext {} fun o _ => onExit o).symAddr ext 0),
              Val.int .w64
                ((progArch arm64V4Arch LeakModel.erased prog ext {} fun o _ => onExit o).symAddr ext 1 &&&
                  18446744073709547520#64),
              Val.int .w64 32#64] := by
        intro k
        induction k with
        | zero =>
          intro _
          rcases hmatch with ⟨hblen, hnext, _⟩
          prog_steps
          have hdec0 : Val.decodeLE .w64 (List.take 8 builtinBs) = .int .w64 0#64 := by
            change Val.decodeLE .w64 (AtomSep.Pure.readSlice builtinBs 0 8) = .int .w64 0#64
            rw [hnext]; rfl
          simp only [List.drop_zero, hdec0, dite_true, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte]
          prog_steps
          dsimp only [matchGprList, Val.encodeLE]
          sep_perm
        | succ k ih =>
          intro hkle
          have hklt : k < entries.length := by omega
          have hk32 : k < 32 := by omega
          have ⟨hblen, _, hget⟩ := hmatch
          have ⟨hf_slice, ha_slice⟩ := hget k hklt
          have hbf : 8 + 8 * k + 8 ≤ builtinBs.length := by omega
          have hba : 264 + 8 * k + 8 ≤ builtinBs.length := by omega
          have hFocF : ptsTo builtinAddr .full builtinBs =
              (ptsTo (builtinAddr + BitVec.ofNat 64 (8 + 8 * k)) .full (leBytes64 entries[k].1) ∗
                PtsToFocusedRest builtinAddr .full builtinBs (8 + 8 * k) 8) := by
            rw [ptsTo_focus_eq (base := builtinAddr)
              (addr := builtinAddr + BitVec.ofNat 64 (8 + 8 * k))
              (off := 8 + 8 * k) (len := 8) rfl hbf, hf_slice]
          have hFocA : ptsTo builtinAddr .full builtinBs =
              (ptsTo (builtinAddr + BitVec.ofNat 64 (264 + 8 * k)) .full (leBytes64 entries[k].2) ∗
                PtsToFocusedRest builtinAddr .full builtinBs (264 + 8 * k) 8) := by
            rw [ptsTo_focus_eq (base := builtinAddr)
              (addr := builtinAddr + BitVec.ofNat 64 (264 + 8 * k))
              (off := 264 + 8 * k) (len := 8) rfl hba, ha_slice]
          prog_steps
          rw [ofNat32_sub_one_succ k hk32, slt_zero_ofNat32_succ k hk32]
          simp only [↓reduceIte]
          prog_steps
          rw [sxtw_shl3_ofNat_le32 (by omega), addr_add_succ_shl builtinAddr k]
          refine Entails.trans
            (Q := ptsTo builtinAddr .full builtinBs ∗
              (ptsToU32 slotAddr .full (BitVec.ofNat 32 k) ∗
                ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
                ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr ∗
                R (k + 1)))
            (by sep_perm)
            (Entails.trans (sepConj_mono_left _ (Entails.of_eq hFocF)) ?_)
          prog_steps
          refine Entails.trans
            (Q := (ptsTo (builtinAddr + BitVec.ofNat 64 (8 + 8 * k)) .full (leBytes64 entries[k].1) ∗
                PtsToFocusedRest builtinAddr .full builtinBs (8 + 8 * k) 8) ∗
              (ptsToU32 slotAddr .full (BitVec.ofNat 32 k) ∗
                ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
                ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr ∗
                R (k + 1)))
            (by sep_perm)
            (Entails.trans (sepConj_mono_left _ (ptsTo_unfocus_ro
              (base := builtinAddr) (addr := builtinAddr + BitVec.ofNat 64 (8 + 8 * k))
              (fullBs := builtinBs) (sliceBs := leBytes64 entries[k].1)
              (off := 8 + 8 * k) (len := 8) rfl hf_slice.symm)) ?_)
          have hAdd256 : (builtinAddr + BitVec.ofNat 64 (8 + 8 * k)) + 256#64 =
              builtinAddr + BitVec.ofNat 64 (264 + 8 * k) := by bv_omega
          rw [hAdd256]
          refine Entails.trans (sepConj_mono_left _ (Entails.of_eq hFocA)) ?_
          prog_steps
          refine Entails.trans
            (Q := (ptsTo (builtinAddr + BitVec.ofNat 64 (264 + 8 * k)) .full (leBytes64 entries[k].2) ∗
                PtsToFocusedRest builtinAddr .full builtinBs (264 + 8 * k) 8) ∗
              (ptsToU32 slotAddr .full (BitVec.ofNat 32 k) ∗
                ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
                ptsToU32 lockAddr .full 0#32 ∗ ptsToU64 headAddr .full builtinAddr ∗
                R (k + 1)))
            (by sep_perm)
            (Entails.trans (sepConj_mono_left _ (ptsTo_unfocus_ro
              (base := builtinAddr) (addr := builtinAddr + BitVec.ofNat 64 (264 + 8 * k))
              (fullBs := builtinBs) (sliceBs := leBytes64 entries[k].2)
              (off := 264 + 8 * k) (len := 8) rfl ha_slice.symm)) ?_)
          prog_ext_call! hCallUnlock => _
          prog_steps
          have hIndCb : ext.callsInd entries[k].1 2 (cbV4 ⟨k, hklt⟩) :=
            ⟨⟨k, hklt⟩, rfl, rfl, rfl⟩
          prog_ind_call! hIndCb => _
          prog_steps
          prog_ext_call! hCallLock => _
          prog_steps_block
          exact Entails.trans (by sep_perm) (ih (by omega))
      exact hLoop entries.length (Nat.le_refl _))
  exact hAbi.conseq (Nat.le_refl (64 + cbStackNeed))
    (fun _ => by dsimp only [foeV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)
    (fun _ _ => by dsimp only [foeV4, mkV4GprSpec, matchGprList]; exact Entails.refl _)

private theorem gcc_funcs_on_exit_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)}
    {cbStackNeed : Nat} {R : Nat → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanonAtom pl)
    (hbuiltin_ne0 : pl.atomAddr gccAtexitBuiltinAtomId ≠ 0#64)
    (hven_lock : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x24 = none)
    (hven_unlock : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt gccFuncsOnExitCanonAtom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hcb : ∀ (i : Nat) (hi : i < entries.length),
      AbiCallOk onExit entries[i].1 ctx
        (atexitCallbackSpec entries[i].2 cbStackNeed (R (i + 1)) (R i))) :
    AbiCallOk onExit (pl.atomAddr gccFuncsOnExitCanonAtom.id) ctx
      (funcsOnExitSpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr gccAtexitLockAtomId) (pl.atomAddr gccAtexitHeadAtomId)
        (pl.atomAddr gccAtexitSlotAtomId) (pl.atomAddr gccAtexitBuiltinAtomId)
        entries cbStackNeed (R entries.length) (R 0)) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [funcsOnExitSpec, AtexitState, AtexitDone]
  refine Reaches.mono_pre (P' :=
    (∃ₛ headVal, ∃ₛ builtinBs,
      ⌜entries.length ≤ 32 ∧
        (headVal = pl.atomAddr gccAtexitBuiltinAtomId ∨ (headVal = 0#64 ∧ entries = [])) ∧
        AtexitBuiltinMatches builtinBs entries⌝ ∗
      ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
      ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full headVal ∗
      ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full (BitVec.ofNat 32 entries.length) ∗
      ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs) ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗ R entries.length))
    (by sep_perm) ?_
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine Reaches.exists_left fun headVal => ?_
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine Reaches.exists_left fun builtinBs => ?_
  refine Reaches.assert_pure
    (φ := entries.length ≤ 32 ∧
      (headVal = pl.atomAddr gccAtexitBuiltinAtomId ∨ (headVal = 0#64 ∧ entries = [])) ∧
      AtexitBuiltinMatches builtinBs entries)
    (by sep_cancel) fun ⟨hlen, hhead, hmatch⟩ => ?_
  rcases hhead with rfl | ⟨rfl, hnil⟩
  · have hNe := gcc_funcs_on_exit_nonempty_canon_ok (onExit := onExit)
      (dqLibc := dqLibc) (entries := entries) (builtinBs := builtinBs)
      (cbStackNeed := cbStackNeed) (R := R)
      hcode hbuiltin_ne0 hven_lock hven_unlock hven_lock2 hlock hunlock hcb
    rw [AbiCallOk.def_iff] at hNe
    refine Reaches.conseq ?_ (fun pc' => ?_) (hNe rb cap hsp hcap)
    · dsimp only []
      have hP : entries.length ≤ 32 ∧ AtexitBuiltinMatches builtinBs entries := ⟨hlen, hmatch⟩
      sep_cancel
    · refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only []
      refine Entails.trans
        (Q := ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          (ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
            ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full 0#64 ∗
            ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full 32#32 ∗
            ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs) ∗ R 0)
        (by sep_perm)
        (sepConj_mono_right _ (sepConj_mono_left _ ?_))
      refine Entails.trans ?_ (sepExists_intro _ 32#32)
      refine Entails.trans ?_ (sepExists_intro _ builtinBs)
      exact pure_sepConj_intro_left hmatch.1 (by sep_perm)
  · subst hnil
    have hEmp := gcc_funcs_on_exit_empty_canon_ok (onExit := onExit)
      (dqLibc := dqLibc) hcode hven_lock hven_unlock hven_lock2 hlock
    rw [AbiCallOk.def_iff] at hEmp
    have hcap64 : 64 ≤ cap := by dsimp only [funcsOnExitSpec] at hcap; omega
    have hFr := Reaches.frame
      (R := ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
        ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full (BitVec.ofNat 32 0) ∗
        ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs ∗ R 0)
      (hEmp rb cap hsp hcap64)
    refine Reaches.conseq ?_ (fun pc' => ?_) hFr
    · dsimp only [funcsOnExitEmptySpec, AtexitHeadNullAt, List.length_nil]
      sep_cancel
    · dsimp only [funcsOnExitEmptySpec, AtexitHeadNullAt]
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
        (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_)
      refine Entails.trans
        (Q := regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
          (ptsToU32 (pl.atomAddr gccAtexitLockAtomId) .full 0#32 ∗
            ptsToU64 (pl.atomAddr gccAtexitHeadAtomId) .full 0#64 ∗
            ptsToU32 (pl.atomAddr gccAtexitSlotAtomId) .full (BitVec.ofNat 32 0) ∗
            ptsTo (pl.atomAddr gccAtexitBuiltinAtomId) .full builtinBs) ∗ R 0)
        (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 32 0))
      refine Entails.trans ?_ (sepExists_intro _ builtinBs)
      exact pure_sepConj_intro_left hmatch.1 (by sep_perm)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for GCC musl 1.2.5 `__funcs_on_exit` when `head = 0`
    (`funcsOnExitEmptySpec`, `stackNeed = 64`). -/
theorem gcc_funcs_on_exit_empty_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_lock : pl.veneerAt atom.id 0x24 = none)
    (hven_unlock : pl.veneerAt atom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt atom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hMatch : matchesCodeAtomTemplate idMap gccFuncsOnExitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (funcsOnExitEmptySpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitHeadAtomId))) := by
  have hId : idMap gccFuncsOnExitCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hRes := gcc_funcs_on_exit_empty_canon_ok (pl := remapAtomPlacement idMap pl) hRemapCode
    (by simp [remapAtomPlacement, hId, hven_lock])
    (by simp [remapAtomPlacement, hId, hven_unlock])
    (by simp [remapAtomPlacement, hId, hven_lock2]) hlock
  simpa only [remapAtomPlacement, hId] using hRes

/-- Turnkey symbol-address ProofLib V5 proof for GCC musl 1.2.5 `__funcs_on_exit` when `head = 0`
    (`funcsOnExitEmptySpec`, `stackNeed = 64`). -/
theorem gcc_funcs_on_exit_empty_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_lock : pl.veneerAt atom.id 0x24 = none)
    (hven_unlock : pl.veneerAt atom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt atom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hMatch : matchesCodeAtomTemplate idMap gccFuncsOnExitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit") ctx
      (funcsOnExitEmptySpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitHeadAtomId))) := by
  rw [hsym]
  exact gcc_funcs_on_exit_empty_codeAtom_ok hcode hven_lock hven_unlock hven_lock2 hlock hMatch

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for GCC musl 1.2.5 `__funcs_on_exit` draining
    `entries` (`entries.length ≤ 32`) in LIFO order (`R entries.length → R 0`). -/
theorem gcc_funcs_on_exit_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)}
    {cbStackNeed : Nat} {R : Nat → SepProp}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hbuiltin_ne0 : pl.atomAddr (idMap gccAtexitBuiltinAtomId) ≠ 0#64)
    (hven_lock : pl.veneerAt atom.id 0x24 = none)
    (hven_unlock : pl.veneerAt atom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt atom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hcb : ∀ (i : Nat) (hi : i < entries.length),
      AbiCallOk onExit entries[i].1 ctx
        (atexitCallbackSpec entries[i].2 cbStackNeed (R (i + 1)) (R i)))
    (hMatch : matchesCodeAtomTemplate idMap gccFuncsOnExitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (funcsOnExitSpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        entries cbStackNeed (R entries.length) (R 0)) := by
  have hId : idMap gccFuncsOnExitCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hRes := gcc_funcs_on_exit_canon_ok (pl := remapAtomPlacement idMap pl)
    (entries := entries) (cbStackNeed := cbStackNeed) (R := R) hRemapCode
    (by simpa [remapAtomPlacement] using hbuiltin_ne0)
    (by simp [remapAtomPlacement, hId, hven_lock])
    (by simp [remapAtomPlacement, hId, hven_unlock])
    (by simp [remapAtomPlacement, hId, hven_lock2]) hlock hunlock hcb
  simpa only [remapAtomPlacement, hId] using hRes

/-- Canonical-atom ProofLib V5 proof for GCC musl 1.2.5 `__funcs_on_exit`. -/
theorem gcc_funcs_on_exit_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)}
    {cbStackNeed : Nat} {R : Nat → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanon pl)
    (hbuiltin_ne0 : pl.atomAddr gccAtexitBuiltinAtomId ≠ 0#64)
    (hven_lock : pl.veneerAt gccFuncsOnExitCanon.id 0x24 = none)
    (hven_unlock : pl.veneerAt gccFuncsOnExitCanon.id 0x44 = none)
    (hven_lock2 : pl.veneerAt gccFuncsOnExitCanon.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hcb : ∀ (i : Nat) (hi : i < entries.length),
      AbiCallOk onExit entries[i].1 ctx
        (atexitCallbackSpec entries[i].2 cbStackNeed (R (i + 1)) (R i))) :
    AbiCallOk onExit (pl.atomAddr gccFuncsOnExitCanon.id) ctx
      (funcsOnExitSpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr gccAtexitLockAtomId) (pl.atomAddr gccAtexitHeadAtomId)
        (pl.atomAddr gccAtexitSlotAtomId) (pl.atomAddr gccAtexitBuiltinAtomId)
        entries cbStackNeed (R entries.length) (R 0)) :=
  gcc_funcs_on_exit_canon_ok hcode hbuiltin_ne0 hven_lock hven_unlock hven_lock2 hlock hunlock hcb

/-- Symbol-address ProofLib V5 proof for GCC musl 1.2.5 `__funcs_on_exit`. -/
theorem gcc_funcs_on_exit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {entries : List (BitVec 64 × BitVec 64)}
    {cbStackNeed : Nat} {R : Nat → SepProp}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hbuiltin_ne0 : pl.atomAddr (idMap gccAtexitBuiltinAtomId) ≠ 0#64)
    (hven_lock : pl.veneerAt atom.id 0x24 = none)
    (hven_unlock : pl.veneerAt atom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt atom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hcb : ∀ (i : Nat) (hi : i < entries.length),
      AbiCallOk onExit entries[i].1 ctx
        (atexitCallbackSpec entries[i].2 cbStackNeed (R (i + 1)) (R i)))
    (hMatch : matchesCodeAtomTemplate idMap gccFuncsOnExitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit") ctx
      (funcsOnExitSpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        entries cbStackNeed (R entries.length) (R 0)) := by
  rw [hsym]
  exact gcc_funcs_on_exit_codeAtom_ok hcode hbuiltin_ne0 hven_lock hven_unlock hven_lock2
    hlock hunlock hcb hMatch

/-- Persistent-`ctx` symbol-address proof for GCC musl 1.2.5 `__funcs_on_exit`. -/
theorem gcc_funcs_on_exit_ctx_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {entries : List (BitVec 64 × BitVec 64)}
    {cbStackNeed : Nat} {R : Nat → SepProp}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnl : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hbuiltin_ne0 : pl.atomAddr (idMap gccAtexitBuiltinAtomId) ≠ 0#64)
    (hven_lock : pl.veneerAt atom.id 0x24 = none)
    (hven_unlock : pl.veneerAt atom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt atom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") .discarded))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hcb : ∀ (i : Nat) (hi : i < entries.length),
      AbiCallOk onExit entries[i].1 ctx
        (atexitCallbackSpec entries[i].2 cbStackNeed (R (i + 1)) (R i)))
    (hMatch : matchesCodeAtomTemplate idMap gccFuncsOnExitCanon atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit") ctx
      (funcsOnExitCtxSpec
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        entries cbStackNeed (R entries.length) (R 0)) := by
  have hBase := gcc_funcs_on_exit_sym_ok (entries := entries) (cbStackNeed := cbStackNeed) (R := R)
    hsym hcode hbuiltin_ne0 hven_lock hven_unlock hven_lock2 hlock hunlock hcb hMatch
  exact abiCallOk_absorb_pers_pre hnl hBase

/-- Turnkey symbol-address proof for GCC musl 1.2.5 `__funcs_on_exit` with 1 registered
    `atexit(fn)` handler (`funcsOnExitOneSpec`, `stackNeed = 64 + sHandler`). -/
theorem gcc_funcs_on_exit_one_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqLibc : Dfrac} {fn : BitVec 64} {sHandler : Nat} {P0 P1 : SepProp}
    {idMap : AtomId → AtomId} {atom callAtom : CodeAtom}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcode_call : ctx ⊢ CodeAtomLoaded callAtom pl)
    (hbuiltin_ne0 : pl.atomAddr (idMap gccAtexitBuiltinAtomId) ≠ 0#64)
    (hven_lock : pl.veneerAt atom.id 0x24 = none)
    (hven_unlock : pl.veneerAt atom.id 0x44 = none)
    (hven_lock2 : pl.veneerAt atom.id 0x54 = none)
    (hlock : AbiCallOk onExit (pl.symAddr "__lock") ctx
      (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hunlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (hfn : AbiCallOk onExit fn ctx
      { stackNeed := sHandler, pre := fun _ => P0, post := fun _ _ => P1 })
    (hMatch : matchesCodeAtomTemplate idMap gccFuncsOnExitCanon atom = true := by decide)
    (hCallMatch : matchesNoRelocAtom gccCallCanon callAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit") ctx
      (funcsOnExitOneSpec (pl.symAddr "__libc") dqLibc
        (pl.atomAddr (idMap gccAtexitLockAtomId)) (pl.atomAddr (idMap gccAtexitHeadAtomId))
        (pl.atomAddr (idMap gccAtexitSlotAtomId)) (pl.atomAddr (idMap gccAtexitBuiltinAtomId))
        (pl.atomAddr callAtom.id) fn sHandler P0 P1) := by
  have hId : idMap gccFuncsOnExitCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded gccFuncsOnExitCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  let bs1 := AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice (List.replicate 520 0#8) 8 (leBytes64 (pl.atomAddr callAtom.id)))
    0x108 (leBytes64 fn)
  have hm : AtexitBuiltinMatches bs1 [(pl.atomAddr callAtom.id, fn)] :=
    atexitBuiltinMatches_append (bs := List.replicate 520 0#8) (entries := [])
      atexitBuiltinMatches_empty (by decide)
  have hCallOk := gcc_call_codeAtom_ok hcode_call hfn (fun _ _ => rfl) (fun _ _ _ => rfl) hCallMatch
  let R : Nat → SepProp := fun k => match k with | 0 => P1 | _ => P0
  have hNe := gcc_funcs_on_exit_nonempty_canon_ok (pl := remapAtomPlacement idMap pl)
    (dqLibc := dqLibc) (entries := [(pl.atomAddr callAtom.id, fn)]) (builtinBs := bs1)
    (cbStackNeed := sHandler) (R := R) hRemapCode
    (by simpa [remapAtomPlacement] using hbuiltin_ne0)
    (by simp [remapAtomPlacement, hId, hven_lock])
    (by simp [remapAtomPlacement, hId, hven_unlock])
    (by simp [remapAtomPlacement, hId, hven_lock2]) hlock hunlock
    (fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact hCallOk.conseq (Nat.le_refl sHandler)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _))
  simp only [remapAtomPlacement, hId] at hNe
  rw [hsym]
  refine hNe.conseq (Nat.le_refl (64 + sHandler)) (fun _ => ?_) (fun _ _ => ?_)
  · dsimp only [funcsOnExitOneSpec, AtexitOneStateAt, R, bs1, List.length_singleton]
    have hP : (1 : Nat) ≤ 32 ∧ AtexitBuiltinMatches bs1 [(pl.atomAddr callAtom.id, fn)] :=
      ⟨by omega, hm⟩
    exact pure_sepConj_intro_left hP (by change _ ⊢ _; simp only []; sep_perm)
  · dsimp only [funcsOnExitOneSpec, AtexitDoneStateAt, R]
    simp only []
    refine Entails.trans
      (Q := ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8] ∗
        (ptsToU64 (pl.atomAddr (idMap gccAtexitHeadAtomId)) .full 0#64 ∗
          ptsToU32 (pl.atomAddr (idMap gccAtexitSlotAtomId)) .full 32#32 ∗
          ptsTo (pl.atomAddr (idMap gccAtexitBuiltinAtomId)) .full bs1 ∗
          ptsToU32 (pl.atomAddr (idMap gccAtexitLockAtomId)) .full 0#32) ∗ P1)
      (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ bs1)
    exact pure_sepConj_intro_left hm.1 (by sep_perm)

end

/-! ## 6. GCC `__do_fini` (`29` insns with GOT relocs, `doFiniCxaNoopSpec`) -/

private theorem gcc_do_fini_cxa_noop_canon_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqDso : Dfrac} {dsoVal : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded gccDoFiniCanonAtom pl)
    (hgot_cxa : ctx ⊢ GotSlotFrozen pl (.sym "__cxa_finalize" true))
    (hgot_dereg : ctx ⊢ GotSlotFrozen pl (.sym "__deregister_frame_info" true))
    (hcxa_ne : pl.symAddr "__cxa_finalize" ≠ 0#64)
    (hcxa_ndef : pl.undefWeak "__cxa_finalize" = false)
    (hven_cxa : pl.veneerAt gccDoFiniCanonAtom.id 0x30 = none)
    (hdereg_zero : pl.symAddr "__deregister_frame_info" = 0#64)
    (hcxa_ok : AbiCallOk onExit (pl.symAddr "__cxa_finalize") ctx dummyNoopSpec) :
    AbiCallOk onExit (pl.atomAddr gccDoFiniCanonAtom.id) ctx
      (doFiniCxaNoopSpec (pl.atomAddr gccFinalizedAtomId) (pl.atomAddr gccDsoHandleAtomId)
        dqDso dsoVal) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [doFiniCxaNoopSpec]
  sep_rw [Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hcode)]
  sep_rw [Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hgot_cxa)]
  sep_rw [Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hgot_dereg)]
  sym_steps to 0x08
  sym_branch hfin
  sym_steps to 0x1c
  sym_branch hcxa
  · exfalso; exact hcxa_ne (beq_iff_eq.mp hcxa)
  · sym_stack_alloc 16
    sym_steps to 0x30
    sym_call hcxa_ok
    sym_steps to 0x3c
    norm_regs; rw [hdereg_zero]
    sym_branch hdereg
    sym_steps to 0x6c
    sym_stack_free
    sym_ret

public section

/-- Arbitrary-`CodeAtom` proof for GCC `__do_fini` (`doFiniCxaNoopSpec`, `stackNeed = 16`)
    when `__cxa_finalize` is non-zero noop (`dummyNoopSpec`) and `__deregister_frame_info = 0`. -/
theorem gcc_do_fini_cxa_noop_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqDso : Dfrac} {dsoVal : BitVec 64}
    {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot_cxa : ctx ⊢ GotSlotFrozen pl (.sym "__cxa_finalize" true))
    (hgot_dereg : ctx ⊢ GotSlotFrozen pl (.sym "__deregister_frame_info" true))
    (hcxa_ne : pl.symAddr "__cxa_finalize" ≠ 0#64)
    (hcxa_ndef : pl.undefWeak "__cxa_finalize" = false)
    (hven_cxa : pl.veneerAt atom.id 0x30 = none)
    (hdereg_zero : pl.symAddr "__deregister_frame_info" = 0#64)
    (hcxa_ok : AbiCallOk onExit (pl.symAddr "__cxa_finalize") ctx dummyNoopSpec)
    (hMatch : matchesCodeAtomTemplate idMap gccDoFiniCanon atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (doFiniCxaNoopSpec (pl.atomAddr (idMap gccFinalizedAtomId))
        (pl.atomAddr (idMap gccDsoHandleAtomId)) dqDso dsoVal) := by
  have hId : idMap gccDoFiniCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  have hRemapCode : ctx ⊢ CodeAtomLoaded gccDoFiniCanonAtom (remapAtomPlacement idMap pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hRes := gcc_do_fini_cxa_noop_canon_ok (pl := remapAtomPlacement idMap pl)
    (dqDso := dqDso) (dsoVal := dsoVal) hRemapCode
    hgot_cxa hgot_dereg
    hcxa_ne hcxa_ndef
    (by simp [remapAtomPlacement, hId, hven_cxa])
    hdereg_zero hcxa_ok
  simpa only [remapAtomPlacement, hId] using hRes

/-- Canonical-atom proof for GCC `__do_fini` (`doFiniCxaNoopSpec`, `stackNeed = 16`). -/
theorem gcc_do_fini_cxa_noop_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {dqDso : Dfrac} {dsoVal : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded gccDoFiniCanon pl)
    (hgot_cxa : ctx ⊢ GotSlotFrozen pl (.sym "__cxa_finalize" true))
    (hgot_dereg : ctx ⊢ GotSlotFrozen pl (.sym "__deregister_frame_info" true))
    (hcxa_ne : pl.symAddr "__cxa_finalize" ≠ 0#64)
    (hcxa_ndef : pl.undefWeak "__cxa_finalize" = false)
    (hven_cxa : pl.veneerAt gccDoFiniCanon.id 0x30 = none)
    (hdereg_zero : pl.symAddr "__deregister_frame_info" = 0#64)
    (hcxa_ok : AbiCallOk onExit (pl.symAddr "__cxa_finalize") ctx dummyNoopSpec) :
    AbiCallOk onExit (pl.atomAddr gccDoFiniCanon.id) ctx
      (doFiniCxaNoopSpec (pl.atomAddr gccFinalizedAtomId) (pl.atomAddr gccDsoHandleAtomId)
        dqDso dsoVal) :=
  gcc_do_fini_cxa_noop_canon_ok hcode hgot_cxa hgot_dereg hcxa_ne hcxa_ndef
    hven_cxa hdereg_zero hcxa_ok

end

end VerifiedLibraries.Musl.StdioExit
