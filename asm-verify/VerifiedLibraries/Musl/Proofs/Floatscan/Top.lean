/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.Decfloat
public import VerifiedLibraries.Musl.Proofs.Pure.Floatscan
public import VerifiedLibraries.Musl.Proofs.Floatscan.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.Floatscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Floatscan.Shlim
public import VerifiedLibraries.Musl.Proofs.Floatscan.Scanexp
public import VerifiedLibraries.Musl.Proofs.Floatscan.Hexfloat
public import VerifiedLibraries.Musl.Proofs.Floatscan.Floatscan
public import VerifiedLibraries.Musl.Proofs.Floatscan.Strtod
public import VerifiedLibraries.Musl.Proofs.F128.Top
public import VerifiedLibraries.Musl.Proofs.Math.Top
public import VerifiedLibraries.Musl.Proofs.ErrnoLocation

import ProofLib.Arm64.Sep.Tactics

/-!
# Verified `strtod` / `strtold` / `__floatscan` Umbrella (`VerifiedLibraries.Musl.Proofs.Floatscan.Top`)

Public umbrella re-exporting the verified musl 1.2.5 / Zig 0.17.1 floating-point parsing modules
(`Pure.Decfloat`, `Pure.Floatscan`, `Floatscan.{RodataAtoms,Atoms,Defs,Shlim,Scanexp,Hexfloat,Floatscan,Strtod}`),
together with:

1. **Callee-spec bridges**: adapting `F128`, `Math`, and `ErrnoLocation` `AbiSpec`s to the
   parameterized `fs*Spec` contracts consumed by `hexfloat`, `__floatscan`, and `strtod`.
2. **Placement-generic `___errno_location` & `fmodl` wrappers**: `errno_location_codeAtom_sym_ok`
   (zero-reloc template transport onto any matching `CodeAtom`) and `fmodl_bundle_sym_ok`.
3. **Turnkey atom bundles & end-to-end theorems**: `FloatscanF128MathBundle`,
   `FloatscanCoreBundle`, `hexfloat_bundle_{codeAtom,sym}_ok`, `floatscan_bundle_{codeAtom,sym}_ok`,
   `strtox_bundle_{codeAtom,sym}_ok`, `strtod_bundle_sym_ok`, and `strtold_bundle_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.F128 VerifiedLibraries.Musl.Math

public section

/-! ## 1. Callee-Spec Bridge Lemmas -/

/-- Adapt `F128.multf3Spec` (`f128MulZig017`, stack `256`) to `fsMulSpec 256` (`FsMulDomain` →
    `f128Mul`) via `Multf3CarryOk` closure on `FsMulDomain` and decidable check on
    `±LDBL_MAX * LDBL_MAX`. -/
theorem abiCallOk_fsMulSpec_of_multf3Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx multf3Spec flavor) :
    AbiCallOk onExit entry ctx (fsMulSpec 256) flavor := by
  refine AbiCallOk.conseq (spec := multf3Spec) (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb rb' => ?_) hok
  exact pure_elim fun hRes => pure_intro fun hDom => by
    rcases hDom with hLoA | hLoB | ⟨hMaxA, hMaxB⟩
    · have hCarry : Multf3CarryOk rb.simd.v0 rb.simd.v1 := by
        refine multf3CarryOk_of_lo32_zero_left _ _ ?_
        apply BitVec.eq_of_toNat_eq
        have h64 := congrArg BitVec.toNat hLoA
        simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
          Nat.zero_mod] at h64 ⊢
        omega
      rwa [f128MulZig017_eq_f128Mul _ _ hCarry] at hRes
    · have hCarry : Multf3CarryOk rb.simd.v0 rb.simd.v1 :=
        multf3CarryOk_of_pow2_right _ _ hLoB
      rwa [f128MulZig017_eq_f128Mul _ _ hCarry] at hRes
    · rw [hMaxB] at hRes ⊢
      rcases hMaxA with hPos | hNeg
      · rw [hPos] at hRes ⊢
        have hEq : f128MulZig017 f128LdblMax f128LdblMax =
            f128Mul f128LdblMax f128LdblMax := by decide
        rwa [hEq] at hRes
      · rw [hNeg] at hRes ⊢
        have hEq : f128MulZig017 (f128Neg f128LdblMax) f128LdblMax =
            f128Mul (f128Neg f128LdblMax) f128LdblMax := by decide
        rwa [hEq] at hRes

/-- Adapt `F128.divtf3Spec` (stack `320`) to `fsDivSpec 320`. -/
theorem abiCallOk_fsDivSpec_of_divtf3Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx divtf3Spec flavor) :
    AbiCallOk onExit entry ctx (fsDivSpec 320) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.addtf3Spec` (stack `160`) to `fsAddSpec 160`. -/
theorem abiCallOk_fsAddSpec_of_addtf3Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx addtf3Spec flavor) :
    AbiCallOk onExit entry ctx (fsAddSpec 160) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.subtf3Spec` (stack `144`) to `fsSubSpec 144`. -/
theorem abiCallOk_fsSubSpec_of_subtf3Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx subtf3Spec flavor) :
    AbiCallOk onExit entry ctx (fsSubSpec 144) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.fmodf128Spec stackNeed` to `fsFmodSpec stackNeed`. -/
theorem abiCallOk_fsFmodSpec_of_fmodf128Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    {stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (fmodf128Spec stackNeed) flavor) :
    AbiCallOk onExit entry ctx (fsFmodSpec stackNeed) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `Math.scalbnlSpec stackNeed` to `fsScalbnlSpec stackNeed`. -/
theorem abiCallOk_fsScalbnlSpec_of_scalbnlSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    {stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (scalbnlSpec stackNeed) flavor) :
    AbiCallOk onExit entry ctx (fsScalbnlSpec stackNeed) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.cmptf2Spec` (stack `48`) to `fsCmpLeSpec 48`. -/
theorem abiCallOk_fsCmpLeSpec_of_cmptf2Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx cmptf2Spec flavor) :
    AbiCallOk onExit entry ctx (fsCmpLeSpec 48) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.getf2Spec` (stack `48`) to `fsCmpGeSpec 48`. -/
theorem abiCallOk_fsCmpGeSpec_of_getf2Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx getf2Spec flavor) :
    AbiCallOk onExit entry ctx (fsCmpGeSpec 48) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.floatsitfSpec` (stack `32`) to `fsFloatsitfSpec 32`. -/
theorem abiCallOk_fsFloatsitfSpec_of_floatsitfSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx floatsitfSpec flavor) :
    AbiCallOk onExit entry ctx (fsFloatsitfSpec 32) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.floatunsitfSpec` (stack `32`) to `fsFloatunsitfSpec 32`. -/
theorem abiCallOk_fsFloatunsitfSpec_of_floatunsitfSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx floatunsitfSpec flavor) :
    AbiCallOk onExit entry ctx (fsFloatunsitfSpec 32) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.extenddftf2Spec` (stack `32`) to `fsExtenddftf2Spec 32`. -/
theorem abiCallOk_fsExtenddftf2Spec_of_extenddftf2Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx extenddftf2Spec flavor) :
    AbiCallOk onExit entry ctx (fsExtenddftf2Spec 32) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun _ _ => pure_elim fun hEq => pure_intro (by
      simpa [BitVec.truncate, BitVec.extractLsb'] using hEq)) hok

/-- Adapt `F128.extendsftf2Spec` (stack `32`) to `fsExtendsftf2Spec 32`. -/
theorem abiCallOk_fsExtendsftf2Spec_of_extendsftf2Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx extendsftf2Spec flavor) :
    AbiCallOk onExit entry ctx (fsExtendsftf2Spec 32) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun _ _ => pure_elim fun hEq => pure_intro (by
      simpa [BitVec.truncate, BitVec.extractLsb'] using hEq)) hok

/-- Adapt `F128.trunctfdf2Spec` (stack `32`) to `fsTrunctfdf2Spec 32`. -/
theorem abiCallOk_fsTrunctfdf2Spec_of_trunctfdf2Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx trunctfdf2Spec flavor) :
    AbiCallOk onExit entry ctx (fsTrunctfdf2Spec 32) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun _ _ => pure_elim fun hEq => pure_intro (by
      simpa [BitVec.truncate, BitVec.extractLsb'] using hEq)) hok

/-- Adapt `F128.fabsf128Spec` (stack `32`) to `fsFabslSpec 32`. -/
theorem abiCallOk_fsFabslSpec_of_fabsf128Spec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx fabsf128Spec flavor) :
    AbiCallOk onExit entry ctx (fsFabslSpec 32) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `F128.copysignlSpec` (stack `48`) to `fsCopysignlSpec 48`. -/
theorem abiCallOk_fsCopysignlSpec_of_copysignlSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx copysignlSpec flavor) :
    AbiCallOk onExit entry ctx (fsCopysignlSpec 48) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `Math.scalbnSpec` (stack `0`) to `fsScalbnSpec 0`. -/
theorem abiCallOk_fsScalbnSpec_of_scalbnSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx scalbnSpec flavor) :
    AbiCallOk onExit entry ctx (fsScalbnSpec 0) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-- Adapt `errnoLocationSpec tp` (stack `0`) to `fsErrnoLocationSpec tp 0`. -/
theorem abiCallOk_fsErrnoLocationSpec_of_errnoLocationSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor}
    {tp : BitVec 64}
    (hok : AbiCallOk onExit entry ctx (errnoLocationSpec tp) flavor) :
    AbiCallOk onExit entry ctx (fsErrnoLocationSpec tp 0) flavor :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hok

/-! ## 2. Template-Matched `___errno_location` & `fmodl` Wrappers -/

/-- Lift `errno_location_atom_ok` via `NoRelocTemplate` onto any byte-identical zero-relocation
    `CodeAtom` bound to `"___errno_location"` (or any symbol `sym`). -/
theorem errno_location_codeAtom_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {errnoAtom : CodeAtom} {sym : String} (tp : BitVec 64)
    (hsym : pl.symAddr sym = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hMatch : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx (errnoLocationSpec tp) .sysv := by
  rw [hsym]
  have hCode' : ctx ⊢ CodeAtomLoaded errno_locationAtom (constAtomAddrPlacement errnoAtom.id pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
  exact AbiCallOk.mono_ctx hCode'
    (errno_location_atom_ok onExit (constAtomAddrPlacement errnoAtom.id pl) tp)

/-- Turnkey bundled verification of `fmodl` wiring `__eqtf2`, `__letf2`, `__unordtf2`,
    `__multf3`, and `__divtf3` directly into `fmodf128_of_callees_codeAtom_ok` (total stack `624`). -/
theorem fmodl_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom implAtom eqAtom leAtom unordAtom mulAtom divAtom : CodeAtom}
    {mulQnanAtom divQnanAtom : ObjDataAtom}
    (rodata : F128FmodRodataBundle)
    (eqRodata leRodata : F128CmpRodataBundle)
    (hsymFmodl : pl.symAddr "fmodl" = pl.atomAddr wrapAtom.id)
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
    AbiCallOk onExit (pl.symAddr "fmodl") ctx (fmodf128Spec 624) .sysv := by
  rw [hsymFmodl]
  exact fmodf128_of_callees_codeAtom_ok wrapAtom implAtom rodata
    hWrapCode hImplCode hrodata hWrapVen hImplVen
    48 48 48 256 320 hDefEq hDefLe hDefUnord hDefMul hDefDiv
    (abiCallOk_fmodCmpLeSpec_of_cmptf2Spec (cmptf2_codeAtom_sym_ok hsymEq hEqCode hEqRo hMatchEq))
    (abiCallOk_fmodCmpLeSpec_of_cmptf2Spec (cmptf2_codeAtom_sym_ok hsymLe hLeCode hLeRo hMatchLe))
    (unordtf2_codeAtom_sym_ok hsymUnord hUnordCode hMatchUnord)
    (abiCallOk_fmodMulSpec_of_multf3Spec
      (multf3_codeAtom_sym_ok hsymMul hMulCode hMulQnan hMatchMulCode hMatchMulQnan))
    (abiCallOk_fmodDivSpec_of_divtf3Spec
      (divtf3_codeAtom_sym_ok hsymDiv hDivCode hDivQnan hMatchDivCode hMatchDivQnan))
    hMatchFmod

/-! ## 3. Turnkey Atom Bundles (`FloatscanF128MathBundle`, `FloatscanCoreBundle`) -/

/-- Bundle of all F128, `libm` math, and `___errno_location` code and `.rodata` atoms needed by
    `hexfloat` and `__floatscan` (excluding `__trunctfdf2`, which is only required by `strtod`).
    Shared internal atoms (e.g. `add_f128`, `__eqtf2`/`__netf2`/`__letf2`, or `.rodata` constants)
    may be supplied identically across fields because `loaded` is `SepPersistent`. -/
structure FloatscanF128MathBundle where
  errnoAtom : CodeAtom
  floatsitfAtom : CodeAtom
  floatsitfZeroAtom : ObjDataAtom
  floatunsitfAtom : CodeAtom
  floatunsitfZeroAtom : ObjDataAtom
  extenddftf2Atom : CodeAtom
  extendsftf2Atom : CodeAtom
  addtf3Atom : CodeAtom
  addf128Atom : CodeAtom
  addRodata : F128AddRodataBundle
  subtf3Atom : CodeAtom
  subAddf128Atom : CodeAtom
  subRodata : F128AddRodataBundle
  multf3Atom : CodeAtom
  mulQnanAtom : ObjDataAtom
  divtf3Atom : CodeAtom
  divQnanAtom : ObjDataAtom
  eqtf2Atom : CodeAtom
  eqtf2Rodata : F128CmpRodataBundle
  netf2Atom : CodeAtom
  netf2Rodata : F128CmpRodataBundle
  letf2Atom : CodeAtom
  letf2Rodata : F128CmpRodataBundle
  getf2Atom : CodeAtom
  getf2Rodata : F128CmpRodataBundle
  unordtf2Atom : CodeAtom
  fabslAtom : CodeAtom
  copysignlAtom : CodeAtom
  fmodlWrapAtom : CodeAtom
  fmodlImplAtom : CodeAtom
  fmodlRodata : F128FmodRodataBundle
  scalbnAtom : CodeAtom
  scalbnlAtom : CodeAtom
  scalbnlRodata : ScalbnlRodataBundle

/-- Persistent loaded-code and `.rodata` predicate for `FloatscanF128MathBundle`. -/
@[expose] def FloatscanF128MathBundle.loaded (b : FloatscanF128MathBundle)
    (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded b.errnoAtom pl ∗
  CodeAtomLoaded b.floatsitfAtom pl ∗
  RODataAtomLoaded b.floatsitfZeroAtom pl ∗
  CodeAtomLoaded b.floatunsitfAtom pl ∗
  RODataAtomLoaded b.floatunsitfZeroAtom pl ∗
  CodeAtomLoaded b.extenddftf2Atom pl ∗
  CodeAtomLoaded b.extendsftf2Atom pl ∗
  CodeAtomLoaded b.addtf3Atom pl ∗
  CodeAtomLoaded b.addf128Atom pl ∗
  b.addRodata.loaded pl ∗
  CodeAtomLoaded b.subtf3Atom pl ∗
  CodeAtomLoaded b.subAddf128Atom pl ∗
  b.subRodata.loaded pl ∗
  CodeAtomLoaded b.multf3Atom pl ∗
  RODataAtomLoaded b.mulQnanAtom pl ∗
  CodeAtomLoaded b.divtf3Atom pl ∗
  RODataAtomLoaded b.divQnanAtom pl ∗
  CodeAtomLoaded b.eqtf2Atom pl ∗
  b.eqtf2Rodata.loaded pl ∗
  CodeAtomLoaded b.netf2Atom pl ∗
  b.netf2Rodata.loaded pl ∗
  CodeAtomLoaded b.letf2Atom pl ∗
  b.letf2Rodata.loaded pl ∗
  CodeAtomLoaded b.getf2Atom pl ∗
  b.getf2Rodata.loaded pl ∗
  CodeAtomLoaded b.unordtf2Atom pl ∗
  CodeAtomLoaded b.fabslAtom pl ∗
  CodeAtomLoaded b.copysignlAtom pl ∗
  CodeAtomLoaded b.fmodlWrapAtom pl ∗
  CodeAtomLoaded b.fmodlImplAtom pl ∗
  b.fmodlRodata.loaded pl ∗
  CodeAtomLoaded b.scalbnAtom pl ∗
  CodeAtomLoaded b.scalbnlAtom pl ∗
  b.scalbnlRodata.loaded pl

instance instSepPersistentFloatscanF128MathBundleLoaded (b : FloatscanF128MathBundle)
    (pl : LinkPlacement) : SepPersistent (b.loaded pl) := by
  unfold FloatscanF128MathBundle.loaded
  infer_instance

/-- Pure symbol-resolution and non-weak-definition side conditions for `FloatscanF128MathBundle`. -/
@[expose] def FloatscanF128MathBundle.symsOk (b : FloatscanF128MathBundle)
    (pl : LinkPlacement) : Prop :=
  pl.symAddr "___errno_location" = pl.atomAddr b.errnoAtom.id ∧
  pl.symAddr "__floatsitf" = pl.atomAddr b.floatsitfAtom.id ∧
  pl.symAddr "__floatunsitf" = pl.atomAddr b.floatunsitfAtom.id ∧
  pl.symAddr "__extenddftf2" = pl.atomAddr b.extenddftf2Atom.id ∧
  pl.symAddr "__extendsftf2" = pl.atomAddr b.extendsftf2Atom.id ∧
  pl.symAddr "__addtf3" = pl.atomAddr b.addtf3Atom.id ∧
  pl.symAddr "__subtf3" = pl.atomAddr b.subtf3Atom.id ∧
  pl.symAddr "__multf3" = pl.atomAddr b.multf3Atom.id ∧
  pl.symAddr "__divtf3" = pl.atomAddr b.divtf3Atom.id ∧
  pl.symAddr "__eqtf2" = pl.atomAddr b.eqtf2Atom.id ∧
  pl.symAddr "__netf2" = pl.atomAddr b.netf2Atom.id ∧
  pl.symAddr "__letf2" = pl.atomAddr b.letf2Atom.id ∧
  pl.symAddr "__getf2" = pl.atomAddr b.getf2Atom.id ∧
  pl.symAddr "__unordtf2" = pl.atomAddr b.unordtf2Atom.id ∧
  pl.symAddr "fabsl" = pl.atomAddr b.fabslAtom.id ∧
  pl.symAddr "copysignl" = pl.atomAddr b.copysignlAtom.id ∧
  pl.symAddr "fmodl" = pl.atomAddr b.fmodlWrapAtom.id ∧
  pl.symAddr "scalbn" = pl.atomAddr b.scalbnAtom.id ∧
  pl.symAddr "scalbnl" = pl.atomAddr b.scalbnlAtom.id ∧
  pl.undefWeak "__eqtf2" = false ∧
  pl.undefWeak "__letf2" = false ∧
  pl.undefWeak "__unordtf2" = false ∧
  pl.undefWeak "__multf3" = false ∧
  pl.undefWeak "__divtf3" = false

/-- Veneer-absence side conditions for all call-bearing atoms in `FloatscanF128MathBundle`. -/
@[expose] def FloatscanF128MathBundle.veneersNone (b : FloatscanF128MathBundle)
    (pl : LinkPlacement) : Prop :=
  (∀ off, pl.veneerAt b.addtf3Atom.id off = none) ∧
  (∀ off, pl.veneerAt b.subtf3Atom.id off = none) ∧
  (∀ off, pl.veneerAt b.fmodlWrapAtom.id off = none) ∧
  (∀ off, pl.veneerAt b.fmodlImplAtom.id off = none) ∧
  (∀ off, pl.veneerAt b.scalbnlAtom.id off = none)

/-- Decidable check that every code and `.rodata` atom in `FloatscanF128MathBundle` matches its
    canonical verified template. -/
@[expose] def FloatscanF128MathBundle.matchesAll (b : FloatscanF128MathBundle) : Bool :=
  matchesNoRelocAtom errno_locationAtom b.errnoAtom &&
  matchesCodeAtomTemplate (floatsitfIdMap b.floatsitfAtom.id b.floatsitfZeroAtom.id)
    floatsitfCanonAtom b.floatsitfAtom &&
  matchesRODataAtomTemplate (floatsitfIdMap b.floatsitfAtom.id b.floatsitfZeroAtom.id)
    F128.cst16ZeroCanonAtom b.floatsitfZeroAtom &&
  matchesCodeAtomTemplate (floatunsitfIdMap b.floatunsitfAtom.id b.floatunsitfZeroAtom.id)
    floatunsitfCanonAtom b.floatunsitfAtom &&
  matchesRODataAtomTemplate (floatunsitfIdMap b.floatunsitfAtom.id b.floatunsitfZeroAtom.id)
    F128.cst16ZeroCanonAtom b.floatunsitfZeroAtom &&
  matchesNoRelocAtom extenddftf2CanonAtom b.extenddftf2Atom &&
  matchesNoRelocAtom extendsftf2CanonAtom b.extendsftf2Atom &&
  b.addRodata.matchesAddtf3Bundle b.addtf3Atom b.addf128Atom &&
  b.subRodata.matchesSubtf3Bundle b.subtf3Atom b.subAddf128Atom &&
  matchesCodeAtomTemplate (multf3IdMap b.multf3Atom.id b.mulQnanAtom.id)
    multf3CanonAtom b.multf3Atom &&
  matchesRODataAtomTemplate (multf3IdMap b.multf3Atom.id b.mulQnanAtom.id)
    cst16QnanCanonAtom b.mulQnanAtom &&
  matchesCodeAtomTemplate (divtf3IdMap b.divtf3Atom.id b.divQnanAtom.id)
    divtf3CanonAtom b.divtf3Atom &&
  matchesRODataAtomTemplate (divtf3IdMap b.divtf3Atom.id b.divQnanAtom.id)
    cst16QnanCanonAtom b.divQnanAtom &&
  b.eqtf2Rodata.matchesCmptf2 b.eqtf2Atom &&
  b.netf2Rodata.matchesCmptf2 b.netf2Atom &&
  b.letf2Rodata.matchesCmptf2 b.letf2Atom &&
  b.getf2Rodata.matchesGetf2 b.getf2Atom &&
  matchesNoRelocAtom unordtf2CanonAtom b.unordtf2Atom &&
  matchesNoRelocAtom fabsf128CanonAtom b.fabslAtom &&
  matchesNoRelocAtom copysignlCanonAtom b.copysignlAtom &&
  b.fmodlRodata.matchesFmodf128Bundle b.fmodlWrapAtom b.fmodlImplAtom &&
  matchesNoRelocAtom scalbnCanonAtom b.scalbnAtom &&
  b.scalbnlRodata.matchesScalbnl b.scalbnlAtom

/-- Bundle of the 4 core musl floating-point scanning code atoms (`__shlim`, `scanexp`, `hexfloat`,
    `__floatscan`) and their 10 `.rodata` constant atoms. -/
structure FloatscanCoreBundle where
  shlimAtom : CodeAtom
  scanexpAtom : CodeAtom
  hexfloatAtom : CodeAtom
  floatscanAtom : CodeAtom
  hexRodata : HexfloatRodataBundle
  fsRodata : FloatscanRodataBundle

/-- Canonical `FloatscanCoreBundle` built from the canonical templates. -/
@[expose] def FloatscanCoreBundle.canon : FloatscanCoreBundle where
  shlimAtom := shlimCanonAtom
  scanexpAtom := scanexpCanonAtom
  hexfloatAtom := hexfloatCanonAtom
  floatscanAtom := floatscanCanonAtom
  hexRodata := HexfloatRodataBundle.canon
  fsRodata := FloatscanRodataBundle.canon

/-- Persistent loaded-code and `.rodata` predicate for `FloatscanCoreBundle`. -/
@[expose] def FloatscanCoreBundle.loaded (b : FloatscanCoreBundle) (pl : LinkPlacement) :
    SepProp :=
  CodeAtomLoaded b.shlimAtom pl ∗
  CodeAtomLoaded b.scanexpAtom pl ∗
  CodeAtomLoaded b.hexfloatAtom pl ∗
  CodeAtomLoaded b.floatscanAtom pl ∗
  b.hexRodata.loaded pl ∗
  b.fsRodata.loaded pl

instance instSepPersistentFloatscanCoreBundleLoaded (b : FloatscanCoreBundle)
    (pl : LinkPlacement) : SepPersistent (b.loaded pl) := by
  unfold FloatscanCoreBundle.loaded
  infer_instance

/-- Pure symbol-resolution side conditions for the global symbols in `FloatscanCoreBundle`
    (`__shlim` and `__floatscan`; `scanexp` and `hexfloat` are resolved by `AtomId`). -/
@[expose] def FloatscanCoreBundle.symsOk (b : FloatscanCoreBundle) (pl : LinkPlacement) : Prop :=
  pl.symAddr "__shlim" = pl.atomAddr b.shlimAtom.id ∧
  pl.symAddr "__floatscan" = pl.atomAddr b.floatscanAtom.id

/-- Veneer-absence side conditions for all call-bearing atoms in `FloatscanCoreBundle`. -/
@[expose] def FloatscanCoreBundle.veneersNone (b : FloatscanCoreBundle)
    (pl : LinkPlacement) : Prop :=
  (∀ off, pl.veneerAt b.scanexpAtom.id off = none) ∧
  (∀ off, pl.veneerAt b.hexfloatAtom.id off = none) ∧
  (∀ off, pl.veneerAt b.floatscanAtom.id off = none)

/-- Decidable check that all 4 code atoms and 10 `.rodata` atoms in `FloatscanCoreBundle` match
    their canonical verified templates. -/
@[expose] def FloatscanCoreBundle.matchesAll (b : FloatscanCoreBundle) : Bool :=
  matchesNoRelocAtom shlimCanonAtom b.shlimAtom &&
  matchesScanexp b.scanexpAtom &&
  matchesHexfloat b.hexfloatAtom b.scanexpAtom.id b.hexRodata &&
  matchesFloatscan b.floatscanAtom b.hexfloatAtom.id b.scanexpAtom.id b.fsRodata

end

/-! ## 4. Internal Bundle Projection Helpers -/

section Internal

private theorem ctx_atomVeneersLoaded_of_noVeneers {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement}
    (hven : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hven)

private theorem mathBundle_loaded_split {ctx : SepProp} [SepPersistent ctx]
    {b : FloatscanF128MathBundle} {pl : LinkPlacement}
    (h : ctx ⊢ b.loaded pl) :
    (ctx ⊢ CodeAtomLoaded b.errnoAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.floatsitfAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded b.floatsitfZeroAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.floatunsitfAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded b.floatunsitfZeroAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.extenddftf2Atom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.extendsftf2Atom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.addtf3Atom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.addf128Atom pl) ∧
    (ctx ⊢ b.addRodata.loaded pl) ∧
    (ctx ⊢ CodeAtomLoaded b.subtf3Atom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.subAddf128Atom pl) ∧
    (ctx ⊢ b.subRodata.loaded pl) ∧
    (ctx ⊢ CodeAtomLoaded b.multf3Atom pl) ∧
    (ctx ⊢ RODataAtomLoaded b.mulQnanAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.divtf3Atom pl) ∧
    (ctx ⊢ RODataAtomLoaded b.divQnanAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.eqtf2Atom pl) ∧
    (ctx ⊢ b.eqtf2Rodata.loaded pl) ∧
    (ctx ⊢ CodeAtomLoaded b.netf2Atom pl) ∧
    (ctx ⊢ b.netf2Rodata.loaded pl) ∧
    (ctx ⊢ CodeAtomLoaded b.letf2Atom pl) ∧
    (ctx ⊢ b.letf2Rodata.loaded pl) ∧
    (ctx ⊢ CodeAtomLoaded b.getf2Atom pl) ∧
    (ctx ⊢ b.getf2Rodata.loaded pl) ∧
    (ctx ⊢ CodeAtomLoaded b.unordtf2Atom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.fabslAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.copysignlAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.fmodlWrapAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.fmodlImplAtom pl) ∧
    (ctx ⊢ b.fmodlRodata.loaded pl) ∧
    (ctx ⊢ CodeAtomLoaded b.scalbnAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.scalbnlAtom pl) ∧
    (ctx ⊢ b.scalbnlRodata.loaded pl) := by
  unfold FloatscanF128MathBundle.loaded at h
  have h1 : ∀ {A B : SepProp}, (ctx ⊢ A ∗ B) → (ctx ⊢ A) ∧ (ctx ⊢ B) := fun hab =>
    ⟨Entails.trans hab (sepConj_elim_left _ _), Entails.trans hab (sepConj_elim_right _ _)⟩
  have ⟨c1, r⟩ := h1 h;     have ⟨c2, r⟩ := h1 r;     have ⟨c3, r⟩ := h1 r
  have ⟨c4, r⟩ := h1 r;     have ⟨c5, r⟩ := h1 r;     have ⟨c6, r⟩ := h1 r
  have ⟨c7, r⟩ := h1 r;     have ⟨c8, r⟩ := h1 r;     have ⟨c9, r⟩ := h1 r
  have ⟨c10, r⟩ := h1 r;    have ⟨c11, r⟩ := h1 r;    have ⟨c12, r⟩ := h1 r
  have ⟨c13, r⟩ := h1 r;    have ⟨c14, r⟩ := h1 r;    have ⟨c15, r⟩ := h1 r
  have ⟨c16, r⟩ := h1 r;    have ⟨c17, r⟩ := h1 r;    have ⟨c18, r⟩ := h1 r
  have ⟨c19, r⟩ := h1 r;    have ⟨c20, r⟩ := h1 r;    have ⟨c21, r⟩ := h1 r
  have ⟨c22, r⟩ := h1 r;    have ⟨c23, r⟩ := h1 r;    have ⟨c24, r⟩ := h1 r
  have ⟨c25, r⟩ := h1 r;    have ⟨c26, r⟩ := h1 r;    have ⟨c27, r⟩ := h1 r
  have ⟨c28, r⟩ := h1 r;    have ⟨c29, r⟩ := h1 r;    have ⟨c30, r⟩ := h1 r
  have ⟨c31, r⟩ := h1 r;    have ⟨c32, r⟩ := h1 r;    have ⟨c33, c34⟩ := h1 r
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34⟩

private theorem coreBundle_loaded_split {ctx : SepProp} [SepPersistent ctx]
    {b : FloatscanCoreBundle} {pl : LinkPlacement}
    (h : ctx ⊢ b.loaded pl) :
    (ctx ⊢ CodeAtomLoaded b.shlimAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.scanexpAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.hexfloatAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded b.floatscanAtom pl) ∧
    (ctx ⊢ b.hexRodata.loaded pl) ∧
    (ctx ⊢ b.fsRodata.loaded pl) := by
  unfold FloatscanCoreBundle.loaded at h
  have h1 : ∀ {A B : SepProp}, (ctx ⊢ A ∗ B) → (ctx ⊢ A) ∧ (ctx ⊢ B) := fun hab =>
    ⟨Entails.trans hab (sepConj_elim_left _ _), Entails.trans hab (sepConj_elim_right _ _)⟩
  have ⟨c1, r⟩ := h1 h; have ⟨c2, r⟩ := h1 r; have ⟨c3, r⟩ := h1 r
  have ⟨c4, r⟩ := h1 r; have ⟨c5, c6⟩ := h1 r
  exact ⟨c1, c2, c3, c4, c5, c6⟩

private theorem mathBundle_callees_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (b : FloatscanF128MathBundle) (tp : BitVec 64)
    (hLoaded : ctx ⊢ b.loaded pl)
    (hSyms : b.symsOk pl)
    (hVens : b.veneersNone pl)
    (hMatch : b.matchesAll = true) :
    AbiCallOk onExit (pl.symAddr "___errno_location") ctx (fsErrnoLocationSpec tp 0) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__floatsitf") ctx (fsFloatsitfSpec 32) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx (fsFloatunsitfSpec 32) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (fsExtenddftf2Spec 32) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__extendsftf2") ctx (fsExtendsftf2Spec 32) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__addtf3") ctx (fsAddSpec 160) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__subtf3") ctx (fsSubSpec 144) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__multf3") ctx (fsMulSpec 256) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fsDivSpec 320) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fsCmpLeSpec 48) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__netf2") ctx (fsCmpLeSpec 48) .sysv ∧
    AbiCallOk onExit (pl.symAddr "__getf2") ctx (fsCmpGeSpec 48) .sysv ∧
    AbiCallOk onExit (pl.symAddr "fabsl") ctx (fsFabslSpec 32) .sysv ∧
    AbiCallOk onExit (pl.symAddr "copysignl") ctx (fsCopysignlSpec 48) .sysv ∧
    AbiCallOk onExit (pl.symAddr "fmodl") ctx (fsFmodSpec 624) .sysv ∧
    AbiCallOk onExit (pl.symAddr "scalbn") ctx (fsScalbnSpec 0) .sysv ∧
    AbiCallOk onExit (pl.symAddr "scalbnl") ctx (fsScalbnlSpec 336) .sysv := by
  obtain ⟨hErrnoC, hFsitfC, hFsitfZ, hFusitfC, hFusitfZ, hExtDC, hExtSC,
    hAddC, hAddImplC, hAddRo, hSubC, hSubImplC, hSubRo,
    hMulC, hMulQ, hDivC, hDivQ,
    hEqC, hEqRo, hNeC, hNeRo, hLeC, hLeRo, hGeC, hGeRo,
    hUnordC, hFabsC, hCopyC, hFmodWC, hFmodIC, hFmodRo,
    hScalbnC, hScalbnlC, hScalbnlRo⟩ := mathBundle_loaded_split hLoaded
  obtain ⟨sErrno, sFsitf, sFusitf, sExtD, sExtS, sAdd, sSub, sMul, sDiv,
    sEq, sNe, sLe, sGe, sUnord, sFabs, sCopy, sFmod, sScalbn, sScalbnl,
    dEq, dLe, dUnord, dMul, dDiv⟩ := hSyms
  obtain ⟨vAdd, vSub, vFmodW, vFmodI, vScalbnl⟩ := hVens
  unfold FloatscanF128MathBundle.matchesAll at hMatch
  simp only [Bool.and_eq_true] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mErrno, mFsitfC⟩, mFsitfZ⟩, mFusitfC⟩, mFusitfZ⟩,
    mExtD⟩, mExtS⟩, mAdd⟩, mSub⟩, mMulC⟩, mMulQ⟩, mDivC⟩, mDivQ⟩,
    mEq⟩, mNe⟩, mLe⟩, mGe⟩, mUnord⟩, mFabs⟩, mCopy⟩, mFmod⟩, mScalbn⟩, mScalbnl⟩ := hMatch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abiCallOk_fsErrnoLocationSpec_of_errnoLocationSpec
      (errno_location_codeAtom_sym_ok tp sErrno hErrnoC mErrno)
  · exact abiCallOk_fsFloatsitfSpec_of_floatsitfSpec
      (floatsitf_codeAtom_sym_ok sFsitf hFsitfC hFsitfZ mFsitfC mFsitfZ)
  · exact abiCallOk_fsFloatunsitfSpec_of_floatunsitfSpec
      (floatunsitf_codeAtom_sym_ok sFusitf hFusitfC hFusitfZ mFusitfC mFusitfZ)
  · exact abiCallOk_fsExtenddftf2Spec_of_extenddftf2Spec
      (extenddftf2_codeAtom_sym_ok sExtD hExtDC mExtD)
  · exact abiCallOk_fsExtendsftf2Spec_of_extendsftf2Spec
      (extendsftf2_codeAtom_sym_ok sExtS hExtSC mExtS)
  · exact abiCallOk_fsAddSpec_of_addtf3Spec
      (addtf3_codeAtom_sym_ok sAdd hAddC (ctx_atomVeneersLoaded_of_noVeneers vAdd)
        hAddImplC hAddRo mAdd)
  · exact abiCallOk_fsSubSpec_of_subtf3Spec
      (subtf3_codeAtom_sym_ok sSub hSubC (ctx_atomVeneersLoaded_of_noVeneers vSub)
        hSubImplC hSubRo mSub)
  · exact abiCallOk_fsMulSpec_of_multf3Spec
      (multf3_codeAtom_sym_ok sMul hMulC hMulQ mMulC mMulQ)
  · exact abiCallOk_fsDivSpec_of_divtf3Spec
      (divtf3_codeAtom_sym_ok sDiv hDivC hDivQ mDivC mDivQ)
  · exact abiCallOk_fsCmpLeSpec_of_cmptf2Spec
      (cmptf2_codeAtom_sym_ok sEq hEqC hEqRo mEq)
  · exact abiCallOk_fsCmpLeSpec_of_cmptf2Spec
      (cmptf2_codeAtom_sym_ok sNe hNeC hNeRo mNe)
  · exact abiCallOk_fsCmpGeSpec_of_getf2Spec
      (getf2_codeAtom_sym_ok sGe hGeC hGeRo mGe)
  · exact abiCallOk_fsFabslSpec_of_fabsf128Spec
      (fabsf128_codeAtom_sym_ok sFabs hFabsC mFabs)
  · exact abiCallOk_fsCopysignlSpec_of_copysignlSpec
      (copysignl_codeAtom_sym_ok sCopy hCopyC mCopy)
  · exact abiCallOk_fsFmodSpec_of_fmodf128Spec
      (fmodl_bundle_sym_ok b.fmodlRodata b.eqtf2Rodata b.letf2Rodata
        sFmod sEq sLe sUnord sMul sDiv
        hFmodWC hFmodIC hFmodRo hEqC hEqRo hLeC hLeRo hUnordC hMulC hMulQ hDivC hDivQ
        vFmodW vFmodI dEq dLe dUnord dMul dDiv
        mFmod mEq mLe mUnord mMulC mMulQ mDivC mDivQ)
  · exact abiCallOk_fsScalbnSpec_of_scalbnSpec
      (scalbn_codeAtom_sym_ok sScalbn hScalbnC mScalbn)
  · exact abiCallOk_fsScalbnlSpec_of_scalbnlSpec
      (scalbnl_bundle_sym_ok b.scalbnlRodata sScalbnl sMul sExtD
        hScalbnlC hScalbnlRo hMulC hMulQ hExtDC vScalbnl
        mScalbnl mMulC mMulQ mExtD)

end Internal

/-! ## 5. Turnkey Bundled Theorems (`hexfloat`, `__floatscan`, `strtox`, `strtod`, `strtold`) -/

public section

/-- Turnkey bundled verification of `hexfloat` at `pl.atomAddr core.hexfloatAtom.id`
    (does not require `hexfloat` to have an exported global symbol; stack `512`). -/
theorem hexfloat_bundle_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.atomAddr core.hexfloatAtom.id) ctx
      (hexfloatSpec fPtr bufPtr tp bs pos shcnt oldErrno hexfloatStackNeed dq) .sysv := by
  obtain ⟨hShlimC, hScanexpC, hHexC, _, hHexRo, _⟩ := coreBundle_loaded_split hCoreLoaded
  obtain ⟨sShlim, _⟩ := hCoreSyms
  obtain ⟨vScanexp, vHex, _⟩ := hCoreVens
  unfold FloatscanCoreBundle.matchesAll at hCoreMatch
  simp only [Bool.and_eq_true] at hCoreMatch
  obtain ⟨⟨⟨mShlim, mScanexp⟩, mHex⟩, _⟩ := hCoreMatch
  obtain ⟨hErrno, hFsitf, hFusitf, hExtD, _, hAdd, hSub, hMul, hDiv,
    _, hNe, hGe, _, hCopy, _, hScalbn, hScalbnl⟩ :=
    mathBundle_callees_ok math tp hMathLoaded hMathSyms hMathVens hMathMatch
  exact hexfloat_of_callees_codeAtom_ok core.hexfloatAtom core.scanexpAtom.id core.hexRodata
    hHexC hHexRo vHex fPtr bufPtr tp bs pos shcnt oldErrno scanexpStackNeed 336
    hFsitf hDiv hMul hAdd hExtD
    (fun p => scanexp_codeAtom_ok core.scanexpAtom hScanexpC vScanexp fPtr bufPtr bs p shcnt mScanexp dq)
    hErrno
    (fun rpos' => shlim_codeAtom_sym_ok sShlim hShlimC fPtr rpos' 0xffffffffffffffff#64 bufPtr mShlim)
    hGe hSub hScalbn hCopy hNe hFusitf hScalbnl mHex

/-- Turnkey bundled verification of `hexfloat` at `pl.symAddr "hexfloat"` (stack `512`). -/
theorem hexfloat_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hsymHex : pl.symAddr "hexfloat" = pl.atomAddr core.hexfloatAtom.id)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "hexfloat") ctx
      (hexfloatSpec fPtr bufPtr tp bs pos shcnt oldErrno hexfloatStackNeed dq) .sysv := by
  rw [hsymHex]
  exact hexfloat_bundle_codeAtom_ok core math hCoreLoaded hMathLoaded hCoreSyms hMathSyms
    hCoreVens hMathVens fPtr bufPtr tp bs pos shcnt oldErrno hCoreMatch hMathMatch dq

/-- Turnkey bundled verification of `__floatscan` at `pl.atomAddr core.floatscanAtom.id`
    (stack `8992`; does not require `__trunctfdf2`). -/
theorem floatscan_bundle_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.atomAddr core.floatscanAtom.id) ctx
      (floatscanSpec fPtr bufPtr tp bs pos shcnt oldErrno floatscanStackNeed dq) .sysv := by
  obtain ⟨hShlimC, hScanexpC, _, hFsC, _, hFsRo⟩ := coreBundle_loaded_split hCoreLoaded
  have hCoreMatch' := hCoreMatch
  unfold FloatscanCoreBundle.matchesAll at hCoreMatch'
  simp only [Bool.and_eq_true] at hCoreMatch'
  obtain ⟨⟨⟨mShlim, mScanexp⟩, _⟩, mFs⟩ := hCoreMatch'
  obtain ⟨hErrno, hFsitf, hFusitf, hExtD, hExtS, hAdd, hSub, hMul, hDiv,
    hEq, hNe, hGe, hFabs, hCopy, hFmod, hScalbn, hScalbnl⟩ :=
    mathBundle_callees_ok math tp hMathLoaded hMathSyms hMathVens hMathMatch
  exact floatscan_of_callees_codeAtom_ok core.floatscanAtom core.hexfloatAtom.id
    core.scanexpAtom.id core.fsRodata hFsC hFsRo hCoreVens.2.2
    fPtr bufPtr tp bs pos shcnt oldErrno hexfloatStackNeed scanexpStackNeed 624 336
    (fun p sh err => hexfloat_bundle_codeAtom_ok core math hCoreLoaded hMathLoaded
      hCoreSyms hMathSyms hCoreVens hMathVens fPtr bufPtr tp bs p sh err hCoreMatch hMathMatch dq)
    hFsitf hExtS hErrno
    (fun rpos rend buf => shlim_codeAtom_sym_ok hCoreSyms.1 hShlimC fPtr rpos rend buf mShlim)
    (fun p sh => scanexp_codeAtom_ok core.scanexpAtom hScanexpC hCoreVens.1 fPtr bufPtr bs p sh mScanexp dq)
    hFusitf hMul hExtD hDiv hAdd hScalbn hCopy hFmod hSub hNe hFabs hGe hEq hScalbnl
    (by decide) mFs

/-- Turnkey bundled verification of `__floatscan` at `pl.symAddr "__floatscan"`
    (stack `8992`; does not require `__trunctfdf2`). -/
theorem floatscan_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "__floatscan") ctx
      (floatscanSpec fPtr bufPtr tp bs pos shcnt oldErrno floatscanStackNeed dq) .sysv := by
  rw [hCoreSyms.2]
  exact floatscan_bundle_codeAtom_ok core math hCoreLoaded hMathLoaded hCoreSyms hMathSyms
    hCoreVens hMathVens fPtr bufPtr tp bs pos shcnt oldErrno hCoreMatch hMathMatch dq

/-- Turnkey bundled verification of `strtox` at `pl.atomAddr strtoxAtom.id`
    (does not require `strtox` to have an exported global symbol; stack `9280`). -/
theorem strtox_bundle_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (strtoxAtom : CodeAtom) (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hStrtoxCode : ctx ⊢ CodeAtomLoaded strtoxAtom pl)
    (hStrtoxVen : ∀ off, pl.veneerAt strtoxAtom.id off = none)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (hMatchStrtox : matchesStrtox strtoxAtom = true := by decide)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.atomAddr strtoxAtom.id) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStackNeed dq) .sysv := by
  obtain ⟨hShlimC, _, _, _, _, _⟩ := coreBundle_loaded_split hCoreLoaded
  have hCoreMatch' := hCoreMatch
  unfold FloatscanCoreBundle.matchesAll at hCoreMatch'
  simp only [Bool.and_eq_true] at hCoreMatch'
  obtain ⟨⟨⟨mShlim, _⟩, _⟩, _⟩ := hCoreMatch'
  exact strtox_of_callees_codeAtom_ok strtoxAtom hStrtoxCode hStrtoxVen
    sPtr endPtr tp bs oldErrno floatscanStackNeed
    (fun fPtr => shlim_codeAtom_sym_ok hCoreSyms.1 hShlimC fPtr sPtr 0xffffffffffffffff#64 sPtr mShlim)
    (fun fPtr => floatscan_bundle_sym_ok core math hCoreLoaded hMathLoaded
      hCoreSyms hMathSyms hCoreVens hMathVens fPtr sPtr tp bs 0 0#64 oldErrno hCoreMatch hMathMatch dq)
    hMatchStrtox

/-- Turnkey bundled verification of `strtox` at `pl.symAddr "strtox"` (stack `9280`). -/
theorem strtox_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {strtoxAtom : CodeAtom} (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hsymStrtox : pl.symAddr "strtox" = pl.atomAddr strtoxAtom.id)
    (hStrtoxCode : ctx ⊢ CodeAtomLoaded strtoxAtom pl)
    (hStrtoxVen : ∀ off, pl.veneerAt strtoxAtom.id off = none)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (hMatchStrtox : matchesStrtox strtoxAtom = true := by decide)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "strtox") ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStackNeed dq) .sysv := by
  rw [hsymStrtox]
  exact strtox_bundle_codeAtom_ok strtoxAtom core math hStrtoxCode hStrtoxVen
    hCoreLoaded hMathLoaded hCoreSyms hMathSyms hCoreVens hMathVens
    sPtr endPtr tp bs oldErrno hMatchStrtox hCoreMatch hMathMatch dq

/-- Turnkey bundled verification of `strtod` at `pl.symAddr "strtod"` (stack `9296`).
    Does not require `strtold` to be linked into the binary. -/
theorem strtod_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {strtoxAtom strtodAtom trunctfdf2Atom : CodeAtom}
    (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hsymStrtod : pl.symAddr "strtod" = pl.atomAddr strtodAtom.id)
    (hsymTrunctf : pl.symAddr "__trunctfdf2" = pl.atomAddr trunctfdf2Atom.id)
    (hStrtoxCode : ctx ⊢ CodeAtomLoaded strtoxAtom pl)
    (hStrtodCode : ctx ⊢ CodeAtomLoaded strtodAtom pl)
    (hTrunctfCode : ctx ⊢ CodeAtomLoaded trunctfdf2Atom pl)
    (hStrtoxVen : ∀ off, pl.veneerAt strtoxAtom.id off = none)
    (hStrtodVen : ∀ off, pl.veneerAt strtodAtom.id off = none)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (hMatchStrtox : matchesStrtox strtoxAtom = true := by decide)
    (hMatchStrtod : matchesStrtod strtodAtom strtoxAtom.id = true := by decide)
    (hMatchTrunctf : matchesNoRelocAtom trunctfdf2CanonAtom trunctfdf2Atom = true := by decide)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "strtod") ctx
      (strtodSpec sPtr endPtr tp bs oldErrno strtodStackNeed dq) .sysv :=
  strtod_of_callees_sym_ok strtoxAtom.id hsymStrtod hStrtodCode hStrtodVen
    sPtr endPtr tp bs oldErrno strtoxStackNeed
    (strtox_bundle_codeAtom_ok strtoxAtom core math hStrtoxCode hStrtoxVen
      hCoreLoaded hMathLoaded hCoreSyms hMathSyms hCoreVens hMathVens
      sPtr endPtr tp bs oldErrno hMatchStrtox hCoreMatch hMathMatch dq)
    (abiCallOk_fsTrunctfdf2Spec_of_trunctfdf2Spec
      (trunctfdf2_codeAtom_sym_ok hsymTrunctf hTrunctfCode hMatchTrunctf))
    hMatchStrtod

/-- Turnkey bundled verification of `strtold` at `pl.symAddr "strtold"` (stack `9280`).
    Does not require `strtod` or `__trunctfdf2` to be linked into the binary. -/
theorem strtold_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {strtoxAtom strtoldAtom : CodeAtom}
    (core : FloatscanCoreBundle) (math : FloatscanF128MathBundle)
    (hsymStrtold : pl.symAddr "strtold" = pl.atomAddr strtoldAtom.id)
    (hStrtoxCode : ctx ⊢ CodeAtomLoaded strtoxAtom pl)
    (hStrtoldCode : ctx ⊢ CodeAtomLoaded strtoldAtom pl)
    (hStrtoxVen : ∀ off, pl.veneerAt strtoxAtom.id off = none)
    (hStrtoldVen : ∀ off, pl.veneerAt strtoldAtom.id off = none)
    (hCoreLoaded : ctx ⊢ core.loaded pl)
    (hMathLoaded : ctx ⊢ math.loaded pl)
    (hCoreSyms : core.symsOk pl)
    (hMathSyms : math.symsOk pl)
    (hCoreVens : core.veneersNone pl)
    (hMathVens : math.veneersNone pl)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (hMatchStrtox : matchesStrtox strtoxAtom = true := by decide)
    (hMatchStrtold : matchesStrtold strtoldAtom strtoxAtom.id = true := by decide)
    (hCoreMatch : core.matchesAll = true := by decide)
    (hMathMatch : math.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "strtold") ctx
      (strtoldSpec sPtr endPtr tp bs oldErrno strtoldStackNeed dq) .sysv :=
  strtold_of_callees_sym_ok strtoxAtom.id hsymStrtold hStrtoldCode hStrtoldVen
    sPtr endPtr tp bs oldErrno strtoxStackNeed
    (strtox_bundle_codeAtom_ok strtoxAtom core math hStrtoxCode hStrtoxVen
      hCoreLoaded hMathLoaded hCoreSyms hMathSyms hCoreVens hMathVens
      sPtr endPtr tp bs oldErrno hMatchStrtox hCoreMatch hMathMatch dq)
    hMatchStrtold

end

end VerifiedLibraries.Musl.Floatscan
