/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesData -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromLookup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf -- proof-setup: allow-public-import

/-!
# Verification Barrel for Curve25519 Window Tables & `.rodata` Constants (`EdwardsTables`)

Re-exports all `0-sorry` window-table `AbiCallOk` contracts (`affine_lookup_select_atom_ok`,
`proj_lookup_select_atom_ok`, `proj_lookup_from_atom_ok`, `naf_lookup5_from_atom_ok`) and `.rodata`
basepoint table certifications (`ed25519BasepointTable_valid`, `ed25519OddBasepointTable_valid`) for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTables

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesData (
  ed25519BasepointTableVal
  ed25519BasepointTable_bytes
  ed25519BasepointTable_valid
  ed25519OddBasepointTableVal
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesData (
  ed25519OddBasepointTable_bytes
  ed25519OddBasepointTable_valid
  ed25519_basepoint_table_ptr_ptsTo
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect (
  affineSelectCallOffsets
  affine_lookup_select_atom_ok_of_bb
  affine_lookup_select_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect (
  projSelectCallOffsets
  proj_lookup_select_atom_ok_of_bb
  proj_lookup_select_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromLookup (
  projLookupFromCallOffsets
  proj_lookup_from_atom_ok_ctx
  proj_lookup_from_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf (
  nafLookup5FromCallOffsets
  naf_lookup5_from_atom_ok_ctx
  naf_lookup5_from_atom_ok
)

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTables
