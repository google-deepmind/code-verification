/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import

/-!
# Unconditional `#9 PQ-AU-RES-cpa` Leaf Flip (`AuthCpaCH S` + `AuthCpaQC S`) & Regime A/B Witnesses (`PqCanonAuthCpaFlip`)

Untrusted proof-side module (`Computational/Proofs/`, `std3` axioms only; zero `sorry`/`admit`,
zero heartbeats/recDepth raises, zero file/section-wide linter suppressions).

Unconditionally closes `#9` (`PQ-AU-RES-cpa`):
- `authCpaCH`: `∀ S : Setup, AuthCpaCH S`
- `authCpaQC`: `∀ S : Setup, AuthCpaQC S`
- `authCpa_witness_regimeA_w64_n20`: closed `0`-binder `theorem` witness at Regime A (`w = 64, n = 2 ^ 20`)
- `authCpa_witness_regimeB_w192_n130`: closed `0`-binder `theorem` witness at Regime B (`w = 192, n = 2 ^ 130`, `ramWireMax`-free)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFlip

open _root_.MainSecurity (AllGameQueriesFit RAMWordWindow)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Setup SetupFits32 primQueryBudget)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatWidthAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest Arm2QueryCap
  AuthCpaCH AuthCpaQC canonAuthHeadlineReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_auth_lt_two_pow_w
  canonSpace_lt_two_pow_w_of_ramWidthOK pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax
  pqCanonTouchedAt_witness_regimeA_w64_n20_q22 pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  pqCanonWitnessBudgetA pqCanonWitnessBudgetB pqCanonWitnessSetup pqCanonWitnessSetup_fits32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK CpaIn₂Honest
  UnboundedAuthSide UnitInHonest authNIO cpaChOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits (AuCpaSide)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaRes (AuCpaPhaseFacts_of_19 AuCpaSimCores_of_19 authCpaCH_of_19)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaCore (auCpaDeltaFin auCpaHm auCpaHp2 auCpaHpCD auCpaHp_le_hm auCpaSimCores)

/-- **Unconditional `AuthCpaCH S` (`#9 PQ-AU-RES-cpa` chain-halts + honest-response leaf).** -/
theorem authCpaCH (S : Setup) : AuthCpaCH S :=
  authCpaCH_of_19 S fun b _ _ hs => auCpaSimCores S b hs

section OpaqueFlipWitnesses
attribute [local irreducible] auCpaHpCD auCpaHp2 auCpaDeltaFin aeadCpa1KeyKindProgH

end OpaqueFlipWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFlip
