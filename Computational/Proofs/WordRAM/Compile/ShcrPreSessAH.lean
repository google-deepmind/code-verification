/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH
import Computational.Proofs.WordRAM.Compile.ShcrArmsSessSendFAH
import Computational.Proofs.WordRAM.Compile.ShcrPostSessAH
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# `NatRange` SOK session arms of `shcrKindHandlePreC` (`ShcrPreSessAH`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ShcrPreSessAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH (sendOpkSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrArmsSessSendFAH (sendNoOpkSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrPostSessAH (postC7 postC8)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm (shcr_preSend_unif shcr_preWrapInl_unif)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open _root_.ReductionDsl (Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface PB authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy sendQTy pauseTy letV)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authSendQAtomicTy authRecvQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (liftAuthPrim1 syncShcrShadowRespC shcrSendKC shcrAcceptKB)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlAuthPrim)

shcr_try_pause_arm tryPauseOpkSOKA true (shcr_sess_wleaf h cap Bm Nm)
shcr_try_pause_arm tryPauseNoOpkSOKA false (shcr_sess_wleaf h cap Bm Nm)

shcr_pre_send_arm preCkC5 true tryPauseOpkSOKA sendOpkSOKA
shcr_pre_send_arm preCkC6 false tryPauseNoOpkSOKA sendNoOpkSOKA

shcr_pre_inl_arm preCkC7 authRecvQAtomicTy 131072
  (.bind (liftAuthPrim1
    (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
      shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x)
    (.pair (.fst .v1) .v0))
    (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2))) postC7

shcr_pre_inl_arm preCkC8 authRecvQAtomicTy 131072
  (.bind (liftAuthPrim1
    (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
      shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x)
    (.pair (.fst .v1) .v0))
    (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2))) postC8

end Computational.Proofs.WordRAM.Compile.ShcrPreSessAH
