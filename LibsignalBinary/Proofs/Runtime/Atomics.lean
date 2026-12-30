/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.CasSwp
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.Ldadd

/-!
# Out-of-Line `compiler_builtins` Atomics (`LibsignalBinary.Proofs.Runtime.Atomics`)

Delegates `__aarch64_cas8_acq_rel`, `__aarch64_ldadd8_rel`, and `__aarch64_ldadd8_relax`
in `RuntimeAtoms` to `VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.{CasSwp,Ldadd}`
via `CodeAtomLoaded.retag0`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Runtime.Atomics

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk CodeAtomLoaded Entails)
open AtomSep.ObjLink (AtomId LinkPlacement pullPlacement0)
open LibsignalBinary.Generated.Runtime (
  aarch64_cas8_acq_relAtom aarch64_ldadd8_relAtom aarch64_ldadd8_relaxAtom)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Cas8AcqRelSpec aarch64Ldadd8Spec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

private abbrev retagId (canonId realId : AtomId) : AtomId → AtomId :=
  fun id => if id = canonId then realId else id

private theorem aarch64Cas8AcqRelSpec_eq (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) :
    aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag old0 =
      VerifiedLibraries.RustStd.aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag old0 :=
  rfl

private theorem aarch64Ldadd8Spec_eq (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) :
    aarch64Ldadd8Spec lseAddr dqLse lseFlag old0 =
      VerifiedLibraries.RustStd.aarch64Ldadd8Spec lseAddr dqLse lseFlag old0 :=
  rfl

public section

/-! ## 1. `__aarch64_cas8_acq_rel` -/

/-- `aarch64_cas8_acq_relAtom` satisfies `aarch64Cas8AcqRelSpec`. -/
theorem aarch64_cas8_acq_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_cas8_acq_relAtom.id)
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  let idMap := retagId VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom.id
    aarch64_cas8_acq_relAtom.id
  let pl' := pullPlacement0 pl idMap id
  have hcode : CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag ⊢
      CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom pl' ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag :=
    AtomSep.sepConj_mono_left _ CodeAtomLoaded.retag0
  rw [aarch64Cas8AcqRelSpec_eq]
  have h := AbiCallOk.mono_ctx hcode
    (VerifiedLibraries.RustStd.aarch64_cas8_acq_rel_atom_ok onExit pl' dqLse lseFlag old0)
  simpa [pl', idMap, retagId, pullPlacement0] using h

/-- Symbol-addressed `__aarch64_cas8_acq_rel` contract. -/
theorem aarch64_cas8_acq_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_cas8_acq_rel" = pl.atomAddr aarch64_cas8_acq_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel")
      (CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_cas8_acq_rel_atom_ok onExit pl dqLse lseFlag old0

/-- `__aarch64_cas8_acq_rel` in `RuntimeLoadedCtx`. -/
theorem cas8_acq_rel_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hlse : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel") ctx
      (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx
    (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (AtomSep.sepConj_mono
        (Entails.trans hctx (show RuntimeLoadedCtx pl ⊢ CodeAtomLoaded aarch64_cas8_acq_relAtom pl by
          unfold RuntimeLoadedCtx; sep_cancel))
        hlse))
    (aarch64_cas8_acq_rel_sym_ok dqLse lseFlag old0 hpl.sym_cas8_acq_rel)

/-! ## 2. `__aarch64_ldadd8_rel` -/

/-- `aarch64_ldadd8_relAtom` satisfies `aarch64Ldadd8Spec`. -/
theorem aarch64_ldadd8_rel_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_ldadd8_relAtom.id)
      (CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  let idMap := retagId VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom.id
    aarch64_ldadd8_relAtom.id
  let pl' := pullPlacement0 pl idMap id
  have hcode : CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag ⊢
      CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom pl' ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag :=
    AtomSep.sepConj_mono_left _ CodeAtomLoaded.retag0
  rw [aarch64Ldadd8Spec_eq]
  have h := AbiCallOk.mono_ctx hcode
    (VerifiedLibraries.RustStd.aarch64_ldadd8_rel_atom_ok onExit pl' dqLse lseFlag old0)
  simpa [pl', idMap, retagId, pullPlacement0] using h

/-- Symbol-addressed `__aarch64_ldadd8_rel` contract. -/
theorem aarch64_ldadd8_rel_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_ldadd8_rel" = pl.atomAddr aarch64_ldadd8_relAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_rel")
      (CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_ldadd8_rel_atom_ok onExit pl dqLse lseFlag old0

/-- `__aarch64_ldadd8_rel` in `RuntimeLoadedCtx`. -/
theorem ldadd8_rel_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hlse : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_rel") ctx
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx
    (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (AtomSep.sepConj_mono
        (Entails.trans hctx (show RuntimeLoadedCtx pl ⊢ CodeAtomLoaded aarch64_ldadd8_relAtom pl by
          unfold RuntimeLoadedCtx; sep_cancel))
        hlse))
    (aarch64_ldadd8_rel_sym_ok dqLse lseFlag old0 hpl.sym_ldadd8_rel)

/-! ## 3. `__aarch64_ldadd8_relax` -/

/-- `aarch64_ldadd8_relaxAtom` satisfies `aarch64Ldadd8Spec`. -/
theorem aarch64_ldadd8_relax_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr aarch64_ldadd8_relaxAtom.id)
      (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  let idMap := retagId VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom.id
    aarch64_ldadd8_relaxAtom.id
  let pl' := pullPlacement0 pl idMap id
  have hcode : CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag ⊢
      CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom pl' ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag :=
    AtomSep.sepConj_mono_left _ CodeAtomLoaded.retag0
  rw [aarch64Ldadd8Spec_eq]
  have h := AbiCallOk.mono_ctx hcode
    (VerifiedLibraries.RustStd.aarch64_ldadd8_relax_atom_ok onExit pl' dqLse lseFlag old0)
  simpa [pl', idMap, retagId, pullPlacement0] using h

/-- Symbol-addressed `__aarch64_ldadd8_relax` contract. -/
theorem aarch64_ldadd8_relax_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hsym : pl.symAddr "__aarch64_ldadd8_relax" = pl.atomAddr aarch64_ldadd8_relaxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_relax")
      (CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) := by
  rw [hsym]
  exact aarch64_ldadd8_relax_atom_ok onExit pl dqLse lseFlag old0

/-- `__aarch64_ldadd8_relax` in `RuntimeLoadedCtx`. -/
theorem ldadd8_relax_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hlse : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_relax") ctx
      (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0) :=
  AbiCallOk.mono_ctx
    (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (AtomSep.sepConj_mono
        (Entails.trans hctx (show RuntimeLoadedCtx pl ⊢ CodeAtomLoaded aarch64_ldadd8_relaxAtom pl by
          unfold RuntimeLoadedCtx; sep_cancel))
        hlse))
    (aarch64_ldadd8_relax_sym_ok dqLse lseFlag old0 hpl.sym_ldadd8_relax)

end -- public section

end LibsignalBinary.Proofs.Runtime.Atomics
