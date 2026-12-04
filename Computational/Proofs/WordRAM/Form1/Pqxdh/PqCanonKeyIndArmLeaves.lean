/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`Arm1PhaseFacts`, `KeyIndExecLeaves`, reductions in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles
-- proof-setup: allow-public-import (`Arm2PhaseFacts`, `Arm2RunFactsQ` in `KeyInd.shcr` statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2

/-!
# `KeyInd.sig` / `KeyInd.gdh` per-phase leaves from bundled phase facts (ADV)

Untrusted, proofs only. Instantiates `PqCanonArmHoles.Arm1PhaseFacts.toPhaseLeaves` /
`toHonestLeaves` at the canonical headline `KeyInd.sig` and `KeyInd.gdh` reductions
`(canonKeyIndHeadlineReds S b w n).sig` / `.gdh` (for `64 ≤ w`), i.e.
`withKindFuels (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w _ (2 ^ 15)) (canonKi{Sig,Gdh}R …)
(canonKi{Sig,Gdh}NatRCG …)) F.{sig,gdh}Ks` at `F = canonKeyIndHeadlineFuels S b n`, with
`J = reSampI pqAuthSigAndDdhIface (pqBaseSampFn w _)`, the compiler wire bridge `wireBridgeT J`,
and the challenger iso `((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w _)).wireIso`
(under its pull-back codecs, as in `KernelSim1`). The compiler answer guard `A` and the base
encoder `enc` stay generic. This pins down that the generic builders line up with the headline
wires (`sigWire` / `gdhWire` over `keyIndGame S`), fuels, budgets (`keyIndNIO n`, `b.q_ro`,
`keyIndKindCounts b`, `pqChalAnsBudget`) and honest predicates (`SigInHonest` / `GdhInHonest`,
`SigDdhAnsHonest`) of `PqCanonKeyIndExec.KeyIndExecLeaves`.

The 2-stage `KeyInd.shcr` arm is instantiated the same way from
`PqCanonArmHoles2.Arm2PhaseFacts.toPhaseLeavesQ` / `toHonestLeavesQ` at
`withKindFuels2 (compileRed2B 35 w (pqEMF w) (pqECNatAuthPrim w _ keyIndAnsCap) (canonKiShcrHR2 …)
(canonKiShcrHNatRC2Of …)) F.shcrKsPre F.shcrKsPost`, over the challenger iso
`((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w _)).wireIso`, with a generic query
domain guard `Q_dom` and generic per-phase, per-kind runtime query caps
`qI / qCD / qRes / qF / qPreK / qPostK`. `Q_dom` is deliberately *not* fixed to `fun _ _ => True`:
the interface is `pqAuthPrimIface` (incl. `.aeadEnc` / `.spqrInitRecv`), whose `pqPrimAnsBudget`
grows with the plaintext / message length, so the unguarded answer guard would be false; the
intended instance is an `AuthDomShort`-style length guard (as for `Auth`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame sigWire)
open _root_.ReductionDsl (Sig)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonKiSigR canonKiGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiSigNatRCG canonKiGdhNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndHeadlineReds canonKeyIndHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest SigDdhAnsHonest
  SigInHonest keyIndNIO pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1HonestFacts Arm1PhaseFacts
  Arm1RunFacts)

/-- The re-sampled `KeyInd` sig/DDH compiler interface at width `w`. -/
abbrev kiSdJ (w : ℕ) (hw : 0 < w) := reSampI pqAuthSigAndDdhIface
  (pqBaseSampFn w hw : SampFn pqAuthSigAndDdhIface)

/-- The re-sampled `KeyInd` sig/DDH `WireSec` (source of the pull-back codecs and of the iso). -/
abbrev kiSdWS (w : ℕ) (hw : 0 < w) :=
  (pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw : SampFn pqAuthSigAndDdhIface)

section Sig

variable (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)

end Sig

section Gdh

variable (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)

end Gdh

section Shcr

open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (shcrWire)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthPrimWireSecW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (ShcrIn₁Honest ShcrIn₂Honest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2HonestLeaves Arm2PhaseLeaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (Arm2HonestFactsQ Arm2PhaseFacts
  Arm2QFit Arm2RunFactsQ)

/-- The re-sampled `KeyInd` / `Auth` primitive compiler interface at width `w`. -/
abbrev kiPrJ (w : ℕ) (hw : 0 < w) := reSampI pqAuthPrimIface
  (pqBaseSampFn w hw : SampFn pqAuthPrimIface)

/-- The re-sampled primitive `WireSec` (source of the pull-back codecs and of the iso). -/
abbrev kiPrWS (w : ℕ) (hw : 0 < w) :=
  (pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw : SampFn pqAuthPrimIface)

variable (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)

end Shcr

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
