/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMinEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire  -- proof-setup: allow-public-import

/-!
# Expression-hole window bound for `pqEMin` (`PqT1DynResid`)

Untrusted. Provides `pqEMin_extR` and re-exports `PqHeadlineT1Wire` for downstream callers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqT1DynResid

open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.PqMinEq (pqEMin)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (pqE_extR)

/-- Expression-hole windows of `pqEMin` add at most `7` (blob equality: `max 2 (ra + 1)`). -/
theorem pqEMin_extR {w : Nat} (hw : 64 ≤ w) : ExtR 7 (pqEMin w hw) where
  findB K ra rb := (pqE_extR hw).findB K ra rb
  anyB K ra rb := (pqE_extR hw).anyB K ra rb
  mapB K ra rb := (pqE_extR hw).mapB K ra rb
  foldrB K ra rb rc := (pqE_extR hw).foldrB K ra rb rc
  op o ra := by
    unfold pqEMin Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.withBlobEqE
    dsimp only
    split
    · simp only [Computational.Proofs.WordRAM.Compile.MacroExt.opReq]; omega
    · exact (pqE_extR hw).op o ra

end Computational.Proofs.WordRAM.Form1.PqT1DynResid
