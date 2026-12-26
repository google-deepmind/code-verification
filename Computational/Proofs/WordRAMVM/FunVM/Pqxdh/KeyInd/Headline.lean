/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShallowCombiner
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitness
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitness
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitness

/-!
# Closed `FunVM` PQXDH Key-Indistinguishability Headline (`PqxdhKeyIndAbstractδAt (2 ^ 27) S`)

**Checked by Lean (0-TCB).** Assembles the three unconditional `FunVM` Word-RAM reduction
witnesses (`SigWitness.sig_ram_witness_27`, `ShcrWitness.shcr_ram_witness_27`, and
`GdhWitness.gdh_ram_witness_27`) via `ShallowCombiner.pqxdhKeyIndAbstractδAt_of_ram_witnesses`
into a closed proof of `PqxdhKeyIndAbstractδAt (2 ^ 27) S` with zero `WordRAM.Form1` imports.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.Headline

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.Abstract (PqxdhKeyIndAbstractδAt)

public theorem pqxdhKeyIndAbstractδAt_27_closed (S : Setup) :
    PqxdhKeyIndAbstractδAt (2 ^ 27) S :=
  ShallowCombiner.pqxdhKeyIndAbstractδAt_of_ram_witnesses (2 ^ 27) S
    (SigWitness.sig_ram_witness_27 S)
    (ShcrWitness.shcr_ram_witness_27 S)
    (GdhWitness.gdh_ram_witness_27 S)

public theorem pqxdhKeyIndAbstractδAt_35_closed (S : Setup) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  ShallowCombiner.pqxdhKeyIndAbstractδAt_mono (Nat.pow_le_pow_right (by decide) (by decide))
    (pqxdhKeyIndAbstractδAt_27_closed S)

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.Headline
