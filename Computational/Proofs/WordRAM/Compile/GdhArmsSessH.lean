/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SigArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# `NatRange` SOK arms of the hoisted gdh handler: the four session arms (`GdhArmsSessH`)
-/

public section

namespace Computational.Proofs.WordRAM.Compile.GdhArmsSessH

open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindInitiateSessLegH)
open _root_.ReductionDsl (pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy)

sig_sok_arm initOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true)

sig_sok_arm initNoOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false)

sig_sok_arm accOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b))

sig_sok_arm accNoOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b))

end Computational.Proofs.WordRAM.Compile.GdhArmsSessH
