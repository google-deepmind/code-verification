/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.StrtoInt
public import VerifiedLibraries.Musl.Proofs.Pure.Intscan
public import VerifiedLibraries.Musl.Proofs.Intscan.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.Intscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Intscan.Strtoimax
public import VerifiedLibraries.Musl.Proofs.Intscan.Strtoul
public import VerifiedLibraries.Musl.Proofs.Intscan.Intscan
public import VerifiedLibraries.Musl.Proofs.Floatscan.Shlim
public import VerifiedLibraries.Musl.Proofs.ErrnoLocation

import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.NoRelocTemplate

/-!
# Verified Integer-Parsing Umbrella (`VerifiedLibraries.Musl.Proofs.Intscan.Top`)

Public umbrella re-exporting the verified Zig 0.17.1 / musl 1.2.5 integer-parsing modules:
- `Pure.StrtoInt`, `Pure.Intscan`: ISA-free pure models for Zig 0.17.1 `c.stdlib.strtoimax`
  (`strtol`/`strtoll`/`strtoimax`), `c.stdlib.strtoul` (`strtoul`/`strtoull`/`strtoumax`), and
  musl 1.2.5 `__intscan`.
- `Intscan.RodataAtoms`, `Intscan.Atoms`: canonical `CodeAtom` and `.rodata` templates with
  decidable `matchesStrtoimax`, `matchesStrtoul`, and `matchesIntscan` matchers (`by decide`).
- `Intscan.Strtoimax`, `Intscan.Strtoul`, `Intscan.Intscan`: callee-parametric ProofLib V5
  Tier 0 (`MidProg`) machine-code proofs.

Provides turnkey bundles and alias wrappers:
1. `strtoimax{Padded,}_{codeAtom,sym}_ok` and concrete alias wrappers
   (`strtol_{padded_,}sym_ok`, `strtoll_{padded_,}sym_ok`, `strtoimax_alias_{padded_,}sym_ok`).
2. `strtoul{Padded,}_{codeAtom,sym}_ok` and concrete alias wrappers
   (`strtoul_alias_{padded_,}sym_ok`, `strtoull_{padded_,}sym_ok`, `strtoumax_{padded_,}sym_ok`).
3. `IntscanBundle` and `intscan_bundle_{codeAtom,sym}_ok`, wiring `Floatscan.shlim_codeAtom_sym_ok`
   and `__errno_location` (`___errno_location`) automatically.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

private theorem errno_location_codeAtom_sym_ok_local
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {errnoAtom : CodeAtom} {sym : String} (tp : BitVec 64)
    (hsym : pl.symAddr sym = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hMatch : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx (errnoLocationSpec tp) .sysv := by
  have hLoaded :
      CodeAtomLoaded errnoAtom pl ⊢
        CodeAtomLoaded errno_locationAtom (constAtomAddrPlacement errnoAtom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom (by decide) (by decide) hMatch
  have hAtom :=
    errno_location_atom_ok onExit (constAtomAddrPlacement errnoAtom.id pl) tp
  dsimp only [constAtomAddrPlacement] at hAtom
  rw [hsym]
  exact hAtom.mono_ctx (Entails.trans hcode hLoaded)

public section

/-! ## 1. Turnkey `strtoimax` / `strtol` / `strtoll` Wrappers -/

/-- Turnkey placement-generic proof for Zig 0.17.1 `c.stdlib.strtoimax` (`strtoimaxPaddedSpec`),
    supplying `__errno_location` via zero-reloc template matching against `errno_locationAtom`. -/
theorem strtoimaxPadded_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoimax atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoimaxPaddedSpec dq sPtr endPtr tp s tail base oldErrno) .sysv :=
  strtoimaxPadded_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s tail base oldErrno
    (errno_location_codeAtom_sym_ok_local tp hsymErrno hErrnoCode hMatchErrno) hMatch

/-- Turnkey placement-generic proof for Zig 0.17.1 `c.stdlib.strtoimax` (`strtoimaxSpec`),
    supplying `__errno_location` via zero-reloc template matching against `errno_locationAtom`. -/
theorem strtoimax_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoimax atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoimaxSpec dq sPtr endPtr tp s base oldErrno) .sysv :=
  strtoimax_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s base oldErrno
    (errno_location_codeAtom_sym_ok_local tp hsymErrno hErrnoCode hMatchErrno) hMatch

/-- Turnkey symbol-addressed proof for any Zig 0.17.1 signed alias (`"strtol"`, `"strtoll"`,
    `"strtoimax"`, `"__strtol_internal"`, `"__strtoll_internal"`, `"__strtoimax_internal"`),
    padded string variant. -/
theorem strtoimaxPadded_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom} (symName : String)
    (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoimax atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoimaxPaddedSpec dq sPtr endPtr tp s tail base oldErrno) .sysv := by
  rw [hSym]
  exact strtoimaxPadded_codeAtom_ok hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s tail
    base oldErrno hMatch hMatchErrno

/-- Turnkey symbol-addressed proof for any Zig 0.17.1 signed alias (`"strtol"`, `"strtoll"`,
    `"strtoimax"`, `"__strtol_internal"`, `"__strtoll_internal"`, `"__strtoimax_internal"`). -/
theorem strtoimax_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom} (symName : String)
    (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoimax atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoimaxSpec dq sPtr endPtr tp s base oldErrno) .sysv := by
  rw [hSym]
  exact strtoimax_codeAtom_ok hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s base oldErrno
    hMatch hMatchErrno

/-- Turnkey symbol wrapper for `"strtol"` (`c.stdlib.strtoimax` alias). -/
theorem strtol_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hSym : pl.symAddr "strtol" = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoimax atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strtol") ctx
      (strtoimaxSpec dq sPtr endPtr tp s base oldErrno) .sysv :=
  strtoimax_sym_ok "strtol" hSym hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s base
    oldErrno hMatch hMatchErrno

/-- Turnkey symbol wrapper for `"strtoll"` (`c.stdlib.strtoimax` alias). -/
theorem strtoll_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hSym : pl.symAddr "strtoll" = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoimax atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strtoll") ctx
      (strtoimaxSpec dq sPtr endPtr tp s base oldErrno) .sysv :=
  strtoimax_sym_ok "strtoll" hSym hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s base
    oldErrno hMatch hMatchErrno

/-! ## 2. Turnkey `strtoul` / `strtoull` / `strtoumax` Wrappers -/

/-- Turnkey placement-generic proof for Zig 0.17.1 `c.stdlib.strtoul` (`strtoulPaddedSpec`),
    supplying `__errno_location` via zero-reloc template matching against `errno_locationAtom`. -/
theorem strtoulPadded_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoul atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoulPaddedSpec dq sPtr endPtr tp s tail base oldErrno) .sysv :=
  strtoulPadded_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s tail base oldErrno
    (errno_location_codeAtom_sym_ok_local tp hsymErrno hErrnoCode hMatchErrno) hMatch

/-- Turnkey placement-generic proof for Zig 0.17.1 `c.stdlib.strtoul` (`strtoulSpec`),
    supplying `__errno_location` via zero-reloc template matching against `errno_locationAtom`. -/
theorem strtoul_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoul atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoulSpec dq sPtr endPtr tp s base oldErrno) .sysv :=
  strtoul_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s base oldErrno
    (errno_location_codeAtom_sym_ok_local tp hsymErrno hErrnoCode hMatchErrno) hMatch

/-- Turnkey symbol-addressed proof for any Zig 0.17.1 unsigned alias (`"strtoul"`, `"strtoull"`,
    `"strtoumax"`, `"__strtoul_internal"`, `"__strtoull_internal"`, `"__strtoumax_internal"`),
    padded string variant. -/
theorem strtoulPadded_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom} (symName : String)
    (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoul atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoulPaddedSpec dq sPtr endPtr tp s tail base oldErrno) .sysv := by
  rw [hSym]
  exact strtoulPadded_codeAtom_ok hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s tail
    base oldErrno hMatch hMatchErrno

/-- Turnkey symbol-addressed proof for any Zig 0.17.1 unsigned alias (`"strtoul"`, `"strtoull"`,
    `"strtoumax"`, `"__strtoul_internal"`, `"__strtoull_internal"`, `"__strtoumax_internal"`). -/
theorem strtoul_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom} (symName : String)
    (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoul atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoulSpec dq sPtr endPtr tp s base oldErrno) .sysv := by
  rw [hSym]
  exact strtoul_codeAtom_ok hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s base oldErrno
    hMatch hMatchErrno

/-- Turnkey symbol wrapper for `"strtoull"` (`c.stdlib.strtoul` alias). -/
theorem strtoull_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hSym : pl.symAddr "strtoull" = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoul atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strtoull") ctx
      (strtoulSpec dq sPtr endPtr tp s base oldErrno) .sysv :=
  strtoul_sym_ok "strtoull" hSym hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s base
    oldErrno hMatch hMatchErrno

/-- Turnkey symbol wrapper for `"strtoumax"` (`c.stdlib.strtoul` alias). -/
theorem strtoumax_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom errnoAtom : CodeAtom}
    (hSym : pl.symAddr "strtoumax" = pl.atomAddr atom.id)
    (hsymErrno : pl.symAddr "__errno_location" = pl.atomAddr errnoAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hErrnoCode : ctx ⊢ CodeAtomLoaded errnoAtom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32)
    (hMatch : matchesStrtoul atom = true := by decide)
    (hMatchErrno : matchesNoRelocAtom errno_locationAtom errnoAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strtoumax") ctx
      (strtoulSpec dq sPtr endPtr tp s base oldErrno) .sysv :=
  strtoul_sym_ok "strtoumax" hSym hsymErrno hcode hErrnoCode hven dq sPtr endPtr tp s base
    oldErrno hMatch hMatchErrno

/-! ## 3. Turnkey Musl `__intscan` Bundle -/

/-- Bundle of the three code atoms (`__intscan`, `__shlim`, `___errno_location`) and two `.rodata`
    tables (`table`, `shift`) needed to instantiate musl 1.2.5 `__intscan`. -/
structure IntscanBundle where
  intscanAtom : CodeAtom
  shlimAtom : CodeAtom
  errnoAtom : CodeAtom
  rodata : IntscanRodataBundle

/-- Canonical `__intscan` atom bundle. -/
@[expose] def IntscanBundle.canon : IntscanBundle where
  intscanAtom := intscanCanonAtom
  shlimAtom := Floatscan.shlimCanonAtom
  errnoAtom := errno_locationAtom
  rodata := IntscanRodataBundle.canon

/-- Loaded separation-logic context for an `IntscanBundle`. -/
@[expose] def IntscanBundle.loaded (b : IntscanBundle) (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded b.intscanAtom pl ∗
  CodeAtomLoaded b.shlimAtom pl ∗
  CodeAtomLoaded b.errnoAtom pl ∗
  b.rodata.loaded pl

instance instSepPersistentIntscanBundleLoaded (b : IntscanBundle) (pl : LinkPlacement) :
    SepPersistent (b.loaded pl) := by
  unfold IntscanBundle.loaded
  infer_instance

/-- Symbol bindings required for an `IntscanBundle`. -/
@[expose] def IntscanBundle.symsOk (b : IntscanBundle) (pl : LinkPlacement) : Prop :=
  pl.symAddr "__intscan" = pl.atomAddr b.intscanAtom.id ∧
  pl.symAddr "__shlim" = pl.atomAddr b.shlimAtom.id ∧
  pl.symAddr "___errno_location" = pl.atomAddr b.errnoAtom.id

/-- Veneer-absence obligation for `__intscan`. -/
@[expose] def IntscanBundle.veneersNone (b : IntscanBundle) (pl : LinkPlacement) : Prop :=
  ∀ off, pl.veneerAt b.intscanAtom.id off = none

/-- Decidable check that all code and `.rodata` atoms in `b` match their canonical templates. -/
@[expose] def IntscanBundle.matchesAll (b : IntscanBundle) : Bool :=
  matchesIntscan b.intscanAtom b.rodata &&
  matchesNoRelocAtom Floatscan.shlimCanonAtom b.shlimAtom &&
  matchesNoRelocAtom errno_locationAtom b.errnoAtom

/-- Turnkey atom-addressed proof for musl 1.2.5 `__intscan` over an `IntscanBundle`. -/
theorem intscan_bundle_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (b : IntscanBundle)
    (hLoaded : ctx ⊢ b.loaded pl)
    (hSyms : b.symsOk pl)
    (hVens : b.veneersNone pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (base pok : BitVec 32) (lim : BitVec 64) (oldErrno : BitVec 32)
    (hMatch : b.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.atomAddr b.intscanAtom.id) ctx
      (intscanSpec fPtr bufPtr tp bs pos shcnt base pok lim oldErrno (dq := dq)) .sysv := by
  have hM : matchesIntscan b.intscanAtom b.rodata = true ∧
      matchesNoRelocAtom Floatscan.shlimCanonAtom b.shlimAtom = true ∧
      matchesNoRelocAtom errno_locationAtom b.errnoAtom = true := by
    unfold IntscanBundle.matchesAll at hMatch
    simp only [Bool.and_eq_true] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  have hIntscanCode : ctx ⊢ CodeAtomLoaded b.intscanAtom pl :=
    Entails.trans hLoaded (by unfold IntscanBundle.loaded; exact sepConj_elim_left _ _)
  have hShlimCode : ctx ⊢ CodeAtomLoaded b.shlimAtom pl :=
    Entails.trans hLoaded (by
      unfold IntscanBundle.loaded
      exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hErrnoCode : ctx ⊢ CodeAtomLoaded b.errnoAtom pl :=
    Entails.trans hLoaded (by
      unfold IntscanBundle.loaded
      exact Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hRoLoaded : ctx ⊢ b.rodata.loaded pl :=
    Entails.trans hLoaded (by
      unfold IntscanBundle.loaded
      exact Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
  exact intscan_of_callees_codeAtom_ok b.intscanAtom b.rodata hIntscanCode hRoLoaded hVens
    fPtr bufPtr tp bs pos shcnt base pok lim oldErrno
    (fun rpos rend buf => Floatscan.shlim_codeAtom_sym_ok hSyms.2.1 hShlimCode fPtr rpos rend buf hM.2.1)
    (errno_location_codeAtom_sym_ok_local tp hSyms.2.2 hErrnoCode hM.2.2)
    hM.1 dq

/-- Turnkey symbol-addressed proof for musl 1.2.5 `"__intscan"` over an `IntscanBundle`. -/
theorem intscan_bundle_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (b : IntscanBundle)
    (hLoaded : ctx ⊢ b.loaded pl)
    (hSyms : b.symsOk pl)
    (hVens : b.veneersNone pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (base pok : BitVec 32) (lim : BitVec 64) (oldErrno : BitVec 32)
    (hMatch : b.matchesAll = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "__intscan") ctx
      (intscanSpec fPtr bufPtr tp bs pos shcnt base pok lim oldErrno (dq := dq)) .sysv := by
  rw [hSyms.1]
  exact intscan_bundle_codeAtom_ok b hLoaded hSyms hVens
    fPtr bufPtr tp bs pos shcnt base pok lim oldErrno hMatch dq

end

end VerifiedLibraries.Musl.Intscan
