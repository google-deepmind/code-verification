/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.LeafSpec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.BitsRdAux  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.BitsRdBase  -- proof-setup: allow-public-import

/-!
# Native bit codecs: proofs of the reader leaf contracts (NativeDes)

**Not trusted.** Proves `RdNatOK`, `RdFixOK`, `RdBaseOK` of `Native/LeafSpec.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Native.BitsRd

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor packBits
  writeWords)
open OracleComp OracleSpec
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdBaseOK RdFixOK RdNatOK)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem rdNatOK : RdNatOK spec w M p :=
  fun o n hb => BitsRdAux.rdNat_det n o hb

theorem rdFixOK : RdFixOK spec w M p :=
  fun k n o hk hn hb => BitsRdAux.rdFix_det k n o hk hn hb

theorem rdBaseOK : RdBaseOK spec w M p :=
  fun fr bs o hok hb => BitsRdBase.rdBase_det fr bs o hok hb

end Computational.Proofs.WordRAM.Native.BitsRd
