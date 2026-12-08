/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Precomputed `.rodata` Basepoint Table Certification (`EdwardsTablesData`)

Certifies `ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN` (`30,720` bytes, `32 × 8` `AffineNiels51`
entries), `ED25519_BASEPOINT_TABLE` (`8`-byte `.abs64` relocation pointer), and `lanon_..._36`
(`7,680` bytes, `64` odd multiples of `edBasepoint` for width-8 NAF) with zero `fpInv` evaluations
(`0` `bv_decide`, `0` `native_decide`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesData

open AtomSep (ptsToU64)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_extract_sym_abs64)
open VerifiedLibraries.Common (edBasepoint)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (edOnCurve_edBasepoint)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (AffineNiels51)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  affineNielsTableBytes basepointRadix16TableBytes
  AffineNielsNafTable64 BasepointRadix16Table32
  ed25519BasepointTableInnerSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore (
  decodeRadix16Tables32 parseAndCheckBasepoint32 parseAndCheckBasepoint32_sound
  decodeOddTable64 parseAndCheckOdd64 parseAndCheckOdd64_sound
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore (
  roDataAtomLoaded_ptsTo_bounds
)

/-- Decoded `32 × 8` `EdwardsBasepointTable` (`ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN`). -/
@[expose] def ed25519BasepointTableVal : List (List AffineNiels51) :=
  decodeRadix16Tables32
    rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes

private theorem checkEd25519BasepointTableAll_ok :
    parseAndCheckBasepoint32
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes =
      true := by
  exact_refl_true

theorem ed25519BasepointTable_bytes :
    basepointRadix16TableBytes ed25519BasepointTableVal =
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes :=
  (parseAndCheckBasepoint32_sound checkEd25519BasepointTableAll_ok).1

theorem ed25519BasepointTable_valid : BasepointRadix16Table32 ed25519BasepointTableVal :=
  (parseAndCheckBasepoint32_sound checkEd25519BasepointTableAll_ok).2

/-- Decoded `64`-entry odd-multiples table (`lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom`). -/
@[expose] def ed25519OddBasepointTableVal : List AffineNiels51 :=
  decodeOddTable64 lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes

private theorem checkEd25519OddBasepointTableAll_ok :
    parseAndCheckOdd64 lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes edBasepoint = true := by
  exact_refl_true

theorem ed25519OddBasepointTable_bytes :
    affineNielsTableBytes ed25519OddBasepointTableVal =
      lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes :=
  (parseAndCheckOdd64_sound edOnCurve_edBasepoint checkEd25519OddBasepointTableAll_ok).1

theorem ed25519OddBasepointTable_valid :
    AffineNielsNafTable64 ed25519OddBasepointTableVal edBasepoint :=
  (parseAndCheckOdd64_sound edOnCurve_edBasepoint checkEd25519OddBasepointTableAll_ok).2

/-- Extract the relocated 8-byte pointer from `ED25519_BASEPOINT_TABLEAtom` to
    `pl.symAddr ed25519BasepointTableInnerSym`. -/
theorem ed25519_basepoint_table_ptr_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
      pl ⊢
      ptsToU64
        (pl.atomAddr
          rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom.id)
        .discarded
        (pl.symAddr ed25519BasepointTableInnerSym) := by
  have hex := roDataAtomLoaded_extract_sym_abs64
    rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
    pl 0 ed25519BasepointTableInnerSym false (by decide) (by decide)
  simpa [BitVec.add_zero] using hex

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesData
