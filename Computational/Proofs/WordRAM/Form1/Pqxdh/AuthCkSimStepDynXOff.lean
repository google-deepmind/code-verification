/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps  -- proof-setup: allow-public-import

/-!
# Loop-cap invariance for `canonAuthPrimC` (`AuthCkSimStepDynXOff`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Provides `compLoopCaps_canonAuthPrimC` (the `pqAuthPrimIface` canonicalizer leaves loop caps
unchanged). Retired pre-M5 `canonAuCkR.handle` RO-arm bounds have been removed.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff

open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPrimC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps (compLoopCaps_mapQueryComp
  compLoopCaps_canonAuthPTagQuery)

theorem compLoopCaps_canonAuthPrimC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compLoopCaps (canonAuthPrimC W c) = compLoopCaps c :=
  compLoopCaps_mapQueryComp _ (fun g e => compLoopCaps_canonAuthPTagQuery W
    (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g e) c

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff
