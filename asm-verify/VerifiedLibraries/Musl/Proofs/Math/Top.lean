/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.Math
public import VerifiedLibraries.Musl.Proofs.Math.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.Math.Atoms
public import VerifiedLibraries.Musl.Proofs.Math.Basic
public import VerifiedLibraries.Musl.Proofs.Math.Fmod
public import VerifiedLibraries.Musl.Proofs.Math.Specialcase
public import VerifiedLibraries.Musl.Proofs.Math.Pow
public import VerifiedLibraries.Musl.Proofs.Math.Scalbnl
public import VerifiedLibraries.Musl.Proofs.F128.Extend
public import VerifiedLibraries.Musl.Proofs.F128.Mul

/-!
# Verified `libm` Floating-Point Math Umbrella (`VerifiedLibraries.Musl.Proofs.Math.Top`)

Public umbrella re-exporting all verified `libm` math leaves (`Pure.Math`, `Math.RodataAtoms`,
`Math.Atoms`, `Math.Basic`, `Math.Fmod`, `Math.Specialcase`, `Math.Pow`, `Math.Scalbnl`),
together with turnkey bundled verification theorems (`pow_bundle_sym_ok`, `scalbnl_bundle_sym_ok`)
and callee-spec bridge lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Math

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.F128

public section

/-- Adapt `F128.multf3Spec` (total `f128MulZig017` model, stack `256`) to `scalbnlMulSpec 256`
    via `multf3CarryOk_of_pow2_right` and `f128MulZig017_eq_f128Mul`. -/
theorem abiCallOk_scalbnlMulSpec_of_multf3Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx multf3Spec flavor) :
    AbiCallOk onExit entry ctx (scalbnlMulSpec 256) flavor := by
  refine AbiCallOk.conseq (spec := multf3Spec) (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb rb' => ?_) hok
  exact pure_elim fun hRes => pure_intro fun hLo => by
    have hCarry : Multf3CarryOk rb.simd.v0 rb.simd.v1 :=
      multf3CarryOk_of_pow2_right _ _ hLo
    rwa [f128MulZig017_eq_f128Mul _ _ hCarry] at hRes

/-- Adapt `F128.extenddftf2Spec` (stack `32`) to `scalbnlExtenddftf2Spec 32`. -/
theorem abiCallOk_scalbnlExtenddftf2Spec_of_extenddftf2Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx extenddftf2Spec flavor) :
    AbiCallOk onExit entry ctx (scalbnlExtenddftf2Spec 32) flavor := by
  refine AbiCallOk.conseq (spec := extenddftf2Spec) (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb rb' => ?_) hok
  exact pure_elim fun hEq => pure_intro (by
    simpa [BitVec.truncate, BitVec.extractLsb'] using hEq)

/-- Turnkey bundled verification of `pow` wiring `specialcase` (+ `fabs`), `__math_oflow`,
    `__math_uflow` (+ `__math_xflow`), and `__math_invalid` directly into
    `pow_of_callees_sym_ok` (total stack `64`). -/
theorem pow_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {powAtom scAtom fabsAtom oflowAtom uflowAtom xflowAtom invalidAtom : CodeAtom}
    (rodata : PowRodataBundle)
    (hsymPow : pl.symAddr "pow" = pl.atomAddr powAtom.id)
    (hsymPowLog : pl.symAddr "__pow_log_data" = pl.atomAddr rodata.powLogData.id)
    (hsymExp : pl.symAddr "__exp_data" = pl.atomAddr rodata.expData.id)
    (hsymFabs : pl.symAddr "fabs" = pl.atomAddr fabsAtom.id)
    (hsymOflow : pl.symAddr "__math_oflow" = pl.atomAddr oflowAtom.id)
    (hsymUflow : pl.symAddr "__math_uflow" = pl.atomAddr uflowAtom.id)
    (hsymXflow : pl.symAddr "__math_xflow" = pl.atomAddr xflowAtom.id)
    (hsymInvalid : pl.symAddr "__math_invalid" = pl.atomAddr invalidAtom.id)
    (hPowCode : ctx ⊢ CodeAtomLoaded powAtom pl)
    (hRodata : ctx ⊢ rodata.loaded pl)
    (hScCode : ctx ⊢ CodeAtomLoaded scAtom pl)
    (hFabsCode : ctx ⊢ CodeAtomLoaded fabsAtom pl)
    (hOflowCode : ctx ⊢ CodeAtomLoaded oflowAtom pl)
    (hUflowCode : ctx ⊢ CodeAtomLoaded uflowAtom pl)
    (hXflowCode : ctx ⊢ CodeAtomLoaded xflowAtom pl)
    (hInvalidCode : ctx ⊢ CodeAtomLoaded invalidAtom pl)
    (hPowVen : ∀ off, pl.veneerAt powAtom.id off = none)
    (hScVen : pl.veneerAt scAtom.id 0x58 = none)
    (hOflowVen : pl.veneerAt oflowAtom.id 0x8 = none)
    (hUflowVen : pl.veneerAt uflowAtom.id 0x8 = none)
    (hMatchPow : rodata.matchesPow scAtom.id powAtom = true := by decide)
    (hMatchSc : matchesCodeAtomTemplate (fun _ => scAtom.id) specialcaseCanonAtom scAtom = true := by decide)
    (hMatchFabs : matchesNoRelocAtom fabsCanonAtom fabsAtom = true := by decide)
    (hMatchOflow : matchesCodeAtomTemplate (fun _ => oflowAtom.id) mathOflowCanonAtom oflowAtom = true := by decide)
    (hMatchUflow : matchesCodeAtomTemplate (fun _ => uflowAtom.id) mathUflowCanonAtom uflowAtom = true := by decide)
    (hMatchXflow : matchesNoRelocAtom mathXflowCanonAtom xflowAtom = true := by decide)
    (hMatchInvalid : matchesNoRelocAtom mathInvalidCanonAtom invalidAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pow") ctx (powSpec 64) .sysv :=
  pow_of_callees_sym_ok scAtom.id rodata hsymPow hPowCode hRodata hPowVen hsymPowLog hsymExp
    64 0 0 0
    (specialcase_codeAtom_ok scAtom hScCode hScVen 16
      (fabs_codeAtom_sym_ok hsymFabs hFabsCode hMatchFabs) hMatchSc)
    (mathOflow_codeAtom_sym_ok hsymOflow hsymXflow hOflowCode hXflowCode hOflowVen
      hMatchOflow hMatchXflow)
    (mathUflow_codeAtom_sym_ok hsymUflow hsymXflow hUflowCode hXflowCode hUflowVen
      hMatchUflow hMatchXflow)
    (mathInvalid_isNaN_codeAtom_sym_ok hsymInvalid hInvalidCode hMatchInvalid)
    hMatchPow

/-- Turnkey bundled verification of `scalbnl` wiring `__multf3` and `__extenddftf2` directly
    into `scalbnl_of_callees_sym_ok` (total stack `336`). -/
theorem scalbnl_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {scalbnlAtom mulAtom extAtom : CodeAtom}
    {mulQnanAtom : ObjDataAtom}
    (rodata : ScalbnlRodataBundle)
    (hsymScalbnl : pl.symAddr "scalbnl" = pl.atomAddr scalbnlAtom.id)
    (hsymMul : pl.symAddr "__multf3" = pl.atomAddr mulAtom.id)
    (hsymExt : pl.symAddr "__extenddftf2" = pl.atomAddr extAtom.id)
    (hScalbnlCode : ctx ⊢ CodeAtomLoaded scalbnlAtom pl)
    (hRodata : ctx ⊢ rodata.loaded pl)
    (hMulCode : ctx ⊢ CodeAtomLoaded mulAtom pl)
    (hMulQnan : ctx ⊢ RODataAtomLoaded mulQnanAtom pl)
    (hExtCode : ctx ⊢ CodeAtomLoaded extAtom pl)
    (hScalbnlVen : ∀ off, pl.veneerAt scalbnlAtom.id off = none)
    (hMatchScalbnl : rodata.matchesScalbnl scalbnlAtom = true := by decide)
    (hMatchMulCode : matchesCodeAtomTemplate (multf3IdMap mulAtom.id mulQnanAtom.id) multf3CanonAtom mulAtom = true := by decide)
    (hMatchMulQnan : matchesRODataAtomTemplate (multf3IdMap mulAtom.id mulQnanAtom.id) cst16QnanCanonAtom mulQnanAtom = true := by decide)
    (hMatchExt : matchesNoRelocAtom extenddftf2CanonAtom extAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "scalbnl") ctx (scalbnlSpec 336) .sysv :=
  scalbnl_of_callees_sym_ok rodata hsymScalbnl hScalbnlCode hRodata hScalbnlVen 256 32
    (abiCallOk_scalbnlMulSpec_of_multf3Spec
      (multf3_codeAtom_sym_ok hsymMul hMulCode hMulQnan hMatchMulCode hMatchMulQnan))
    (abiCallOk_scalbnlExtenddftf2Spec_of_extenddftf2Spec
      (extenddftf2_codeAtom_sym_ok hsymExt hExtCode hMatchExt))
    hMatchScalbnl

end

end VerifiedLibraries.Musl.Math
