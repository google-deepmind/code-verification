/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RecvTailShp` in the exported statement)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`DrReceiveSemNF` as a hypothesis of the exported theorem)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpIj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed

/-!
# Receive-tail shape (`RecvTailShp`, #66 Track B)

Untrusted, proofs only. Assembles `HaltedKindStepShp.RecvTailShp` (the `hTail` input of
`HaltedKindStepShpPre.stepShp_hTail`) from the three receive-arm shape statements via
`recvTailShp_of_arms`: `dlArmShp` (`HaltedKindStepShpDl`), `ijArmShp` (`HaltedKindStepShpIj`,
given `DrReceiveSemNF`), and `crArmShp` (`HaltedKindStepShpCr`). `recvTailShp_full` discharges
`DrReceiveSemNF` with P3b-3's `drReceiveSemNF_full`, so it is unconditional.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (RecvTailShp
  recvTailShp_of_arms)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrReceiveSemNF)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}

/-- **Receive-tail shape** (`RecvTailShp`), given the DR receive semantics (needed by the inject
arm only). -/
theorem recvTailShp
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    RecvTailShp S ℓ Pt MP w hWin cap :=
  recvTailShp_of_arms HaltedKindStepShpDl.dlArmShp (HaltedKindStepShpIj.ijArmShp hRecv)
    HaltedKindStepShpCr.crArmShp

/-- **Receive-tail shape**, fully closed (`DrReceiveSemNF` from
`HaltedKindDrReceiveClosed.drReceiveSemNF_full`). -/
theorem recvTailShp_full : RecvTailShp S ℓ Pt MP w hWin cap :=
  recvTailShp HaltedKindDrReceiveClosed.drReceiveSemNF_full

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail
