/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import

/-!
# `withKindFuels` / `withKindFuels2` description-bit invariance (`TargetRAMBudget`)

Untrusted, proofs only. Provides `withKindFuels_descBits` and `withKindFuels2_descBits`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.TargetRAMBudget

open _root_.MainSecurity (OracleRAMTransducer TwoStageRAMTransducer)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)

theorem withKindFuels_descBits (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).descBits = P.descBits := rfl

theorem withKindFuels2_descBits (P : TwoStageRAMTransducer) (ksPre ksPost : List Nat) :
    (withKindFuels2 P ksPre ksPost).descBits = P.descBits := rfl

end Computational.Proofs.WordRAM.Form1.TargetRAMBudget
