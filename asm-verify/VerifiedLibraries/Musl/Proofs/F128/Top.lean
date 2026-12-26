/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.F128.Basic
public import VerifiedLibraries.Musl.Proofs.F128.Cmp
public import VerifiedLibraries.Musl.Proofs.F128.ConvInt
public import VerifiedLibraries.Musl.Proofs.F128.Extend
public import VerifiedLibraries.Musl.Proofs.F128.Trunc
public import VerifiedLibraries.Musl.Proofs.F128.AddSub
public import VerifiedLibraries.Musl.Proofs.F128.Mul
public import VerifiedLibraries.Musl.Proofs.F128.Div
public import VerifiedLibraries.Musl.Proofs.F128.Fmod

/-!
# Verified IEEE-754 `binary128` Umbrella (`VerifiedLibraries.Musl.Proofs.F128.Top`)

Public umbrella re-exporting all verified IEEE-754 `binary128` (`long double`) runtime modules
(`Pure.F128`, `F128.Atoms`, `F128.Basic`, `F128.Cmp`, `F128.ConvInt`, `F128.Extend`, `F128.Trunc`,
`F128.AddSub`, `F128.Mul`, `F128.Div`, `F128.Fmod`), together with turnkey bundled verification
theorems (`frexpl_bundle_sym_ok`, `fmodf128_bundle_sym_ok`) and callee-spec bridge lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

public section

/-- Adapt `cmptf2Spec` (`x0 = (f128CmpLe v0 v1).zeroExtend 64`) to `fmodCmpLeSpec 48`. -/
theorem abiCallOk_fmodCmpLeSpec_of_cmptf2Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx cmptf2Spec flavor) :
    AbiCallOk onExit entry ctx (fmodCmpLeSpec 48) flavor := by
  refine AbiCallOk.conseq (spec := cmptf2Spec) (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb rb' => ?_) hok
  exact pure_elim fun hEq => pure_intro (by
    rw [hEq]
    apply BitVec.eq_of_toNat_eq
    simp)

/-- Adapt `multf3Spec` (total `f128MulZig017` model, stack `256`) to `fmodMulSpec 256` via
    `Multf3CarryOk` closure on `FmodMulDomain`. -/
theorem abiCallOk_fmodMulSpec_of_multf3Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx multf3Spec flavor) :
    AbiCallOk onExit entry ctx (fmodMulSpec 256) flavor := by
  refine AbiCallOk.conseq (spec := multf3Spec) (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb rb' => ?_) hok
  exact pure_elim fun hRes => pure_intro fun hDom => by
    have hCarry : Multf3CarryOk rb.simd.v0 rb.simd.v1 := by
      rcases hDom with hLoA | hLoB | hSp
      · refine multf3CarryOk_of_lo32_zero_left _ _ ?_
        apply BitVec.eq_of_toNat_eq
        have h64 := congrArg BitVec.toNat hLoA
        simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
          Nat.zero_mod] at h64 ⊢
        omega
      · exact multf3CarryOk_of_pow2_right _ _ hLoB
      · exact multf3CarryOk_of_special _ _ hSp
    rwa [f128MulZig017_eq_f128Mul _ _ hCarry] at hRes

/-- Adapt `divtf3Spec` (`F128DivNoUnderflow`-guarded `f128Div` model, stack `320`) to
    `fmodDivSpec 320` via `f128DivNoUnderflow_of_special` on `FmodDivDomain`. -/
theorem abiCallOk_fmodDivSpec_of_divtf3Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx divtf3Spec flavor) :
    AbiCallOk onExit entry ctx (fmodDivSpec 320) flavor := by
  refine AbiCallOk.conseq (spec := divtf3Spec) (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb rb' => ?_) hok
  exact pure_elim fun hRes => pure_intro fun hDom =>
    hRes (f128DivNoUnderflow_of_special hDom)

/-- Turnkey bundled verification of `frexpl` wiring `unordtf2_codeAtom_sym_ok` directly into
    `frexpl_codeAtom_sym_ok`. -/
theorem frexpl_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {frexplAtom unordAtom : CodeAtom}
    (hsymFrexpl : pl.symAddr "frexpl" = pl.atomAddr frexplAtom.id)
    (hsymUnord : pl.symAddr "__unordtf2" = pl.atomAddr unordAtom.id)
    (hFrexplCode : ctx ⊢ CodeAtomLoaded frexplAtom pl)
    (hUnordCode : ctx ⊢ CodeAtomLoaded unordAtom pl)
    (hven : pl.veneerAt frexplAtom.id 0x1c = none)
    (ePtr : BitVec 64) (oldE : BitVec 32)
    (hMatchFrexpl : matchesCodeAtomTemplate (fun _ => frexplAtom.id) frexplCanonAtom frexplAtom = true := by decide)
    (hMatchUnord : matchesNoRelocAtom unordtf2CanonAtom unordAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "frexpl") ctx (frexplSpec ePtr oldE 48) :=
  frexpl_codeAtom_sym_ok hsymFrexpl hFrexplCode hven 48
    (unordtf2_codeAtom_sym_ok hsymUnord hUnordCode hMatchUnord)
    ePtr oldE hMatchFrexpl

/-- Turnkey bundled verification of `fmodf128` wiring `__eqtf2`, `__letf2`, `__unordtf2`,
    `__multf3`, and `__divtf3` directly into `fmodf128_of_callees_sym_ok` (total stack `624`). -/
theorem fmodf128_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom implAtom eqAtom leAtom unordAtom mulAtom divAtom : CodeAtom}
    {mulQnanAtom divQnanAtom : ObjDataAtom}
    (rodata : F128FmodRodataBundle)
    (eqRodata leRodata : F128CmpRodataBundle)
    (hsymFmod : pl.symAddr "fmodf128" = pl.atomAddr wrapAtom.id)
    (hsymEq : pl.symAddr "__eqtf2" = pl.atomAddr eqAtom.id)
    (hsymLe : pl.symAddr "__letf2" = pl.atomAddr leAtom.id)
    (hsymUnord : pl.symAddr "__unordtf2" = pl.atomAddr unordAtom.id)
    (hsymMul : pl.symAddr "__multf3" = pl.atomAddr mulAtom.id)
    (hsymDiv : pl.symAddr "__divtf3" = pl.atomAddr divAtom.id)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hEqCode : ctx ⊢ CodeAtomLoaded eqAtom pl)
    (hEqRo : ctx ⊢ eqRodata.loaded pl)
    (hLeCode : ctx ⊢ CodeAtomLoaded leAtom pl)
    (hLeRo : ctx ⊢ leRodata.loaded pl)
    (hUnordCode : ctx ⊢ CodeAtomLoaded unordAtom pl)
    (hMulCode : ctx ⊢ CodeAtomLoaded mulAtom pl)
    (hMulQnan : ctx ⊢ RODataAtomLoaded mulQnanAtom pl)
    (hDivCode : ctx ⊢ CodeAtomLoaded divAtom pl)
    (hDivQnan : ctx ⊢ RODataAtomLoaded divQnanAtom pl)
    (hWrapVen : ∀ off, pl.veneerAt wrapAtom.id off = none)
    (hImplVen : ∀ off, pl.veneerAt implAtom.id off = none)
    (hDefEq : pl.undefWeak "__eqtf2" = false)
    (hDefLe : pl.undefWeak "__letf2" = false)
    (hDefUnord : pl.undefWeak "__unordtf2" = false)
    (hDefMul : pl.undefWeak "__multf3" = false)
    (hDefDiv : pl.undefWeak "__divtf3" = false)
    (hMatchFmod : rodata.matchesFmodf128Bundle wrapAtom implAtom = true := by decide)
    (hMatchEq : eqRodata.matchesCmptf2 eqAtom = true := by decide)
    (hMatchLe : leRodata.matchesCmptf2 leAtom = true := by decide)
    (hMatchUnord : matchesNoRelocAtom unordtf2CanonAtom unordAtom = true := by decide)
    (hMatchMulCode : matchesCodeAtomTemplate (multf3IdMap mulAtom.id mulQnanAtom.id) multf3CanonAtom mulAtom = true := by decide)
    (hMatchMulQnan : matchesRODataAtomTemplate (multf3IdMap mulAtom.id mulQnanAtom.id) cst16QnanCanonAtom mulQnanAtom = true := by decide)
    (hMatchDivCode : matchesCodeAtomTemplate (divtf3IdMap divAtom.id divQnanAtom.id) divtf3CanonAtom divAtom = true := by decide)
    (hMatchDivQnan : matchesRODataAtomTemplate (divtf3IdMap divAtom.id divQnanAtom.id) cst16QnanCanonAtom divQnanAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "fmodf128") ctx (fmodf128Spec 624) .sysv :=
  fmodf128_of_callees_sym_ok rodata hsymFmod hWrapCode hImplCode hrodata hWrapVen hImplVen
    48 48 48 256 320 hDefEq hDefLe hDefUnord hDefMul hDefDiv
    (abiCallOk_fmodCmpLeSpec_of_cmptf2Spec (cmptf2_codeAtom_sym_ok hsymEq hEqCode hEqRo hMatchEq))
    (abiCallOk_fmodCmpLeSpec_of_cmptf2Spec (cmptf2_codeAtom_sym_ok hsymLe hLeCode hLeRo hMatchLe))
    (unordtf2_codeAtom_sym_ok hsymUnord hUnordCode hMatchUnord)
    (abiCallOk_fmodMulSpec_of_multf3Spec
      (multf3_codeAtom_sym_ok hsymMul hMulCode hMulQnan hMatchMulCode hMatchMulQnan))
    (abiCallOk_fmodDivSpec_of_divtf3Spec
      (divtf3_codeAtom_sym_ok hsymDiv hDivCode hDivQnan hMatchDivCode hMatchDivQnan))
    hMatchFmod

end

end VerifiedLibraries.Musl.F128
