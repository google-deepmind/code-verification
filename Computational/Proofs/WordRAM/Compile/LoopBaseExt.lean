/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListSearch  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListMap  -- proof-setup: allow-public-import

/-!
# Concrete loop base `ExtCode` and `ExtOK` of its macro extension (`LoopBaseExt`)

Untrusted. Port of the loop half of bf4 `ExtAssemble` (`mkExtCode` / `concreteListMap`):

* `loopBase O`: `findB` / `anyB` from `Templates.ListSearch`, `mapB` / `foldrB` from
  `Templates.ListMap`; its `.op` hole is a placeholder (every consumer goes through
  `macroExtCode`, which overrides it).
* `macroLoopExtOK`: `ExtOK w M enc B (macroExtCode (loopBase O) I)` for any macro table
  `I : (o : O.Op) → MacroSpec w M enc o` and `28 ≤ B` (`findB` needs `25`, `anyB` `27`, `mapB`
  `28`, `foldrB` `22`, `.op` `1`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.LoopBaseExt

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (Sig Ty Ops)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.MacroExt (MacroSpec macroExtCode gen_op)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (codeFindB findBLen findBReq
  codeAnyB anyBLen anyBReq gen_findB gen_anyB)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (codeMapB mapBLen mapBReq gen_mapB
  codeFoldrB foldrBLen foldrBReq gen_foldrB)

variable {S : Sig}

/-- Loop base `ExtCode O` (`ListSearch` + `ListMap`; placeholder `.op`). -/
@[expose] def loopBase (O : Ops S) : ExtCode O where
  findB := codeFindB
  findBLen := findBLen
  findBReq := findBReq
  anyB := codeAnyB
  anyBLen := anyBLen
  anyBReq := anyBReq
  mapB := codeMapB
  mapBLen := mapBLen
  mapBReq := mapBReq
  foldrB := codeFoldrB
  foldrBLen := foldrBLen
  foldrBReq := foldrBReq
  op := fun _ ga _ => ga
  opLen := fun _ la => la
  opReq := fun _ ra => ra
  opX := fun _ _ => 0

/-- **`ExtOK` of the macro extension of `loopBase`** at any `28 ≤ B`. -/
theorem macroLoopExtOK {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (I : (o : O.Op) → MacroSpec w M enc o)
    (hB : 28 ≤ B) : ExtOK w M enc B (macroExtCode (loopBase O) I) where
  findB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_findB K l q hl hq (by omega)
  anyB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_anyB K l q hl hq (by omega)
  mapB_ok K l f _ _ _ _ _ _ _ _ hl hf := gen_mapB K l f hl hf hB
  foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf := gen_foldrB K l z f hl hz hf (by omega)
  op_ok o a ga la ra Xa hA := gen_op o (I o) (by omega) a ga la ra Xa hA

end Computational.Proofs.WordRAM.Compile.LoopBaseExt
