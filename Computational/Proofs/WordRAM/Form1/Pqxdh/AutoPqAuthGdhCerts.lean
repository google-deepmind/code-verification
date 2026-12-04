/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsWalk

/-!
# `#dxhybC` & `#capswalk` Certificates for All 12 `Auth.gdh` Handle Arms + `finish` (`AutoPqAuthGdhCerts`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhCerts

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindFinish
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_recv a1gArm_registerKey a1gArm_revealDh
  a1gArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_genSPKH
  a1gArm_roRootQueryH a1gArm_sendH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (evalCompDXC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk (cW gdhStShp)

#dxhybC gInitPrin 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn] (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_initPrin F)
#capswalk cGInitPrin 20 fun (F : AuthKindFuels) => compLoopCaps (a1gArm_initPrin F) = [F.K_on, F.K_on]

#dxhybC gCorrupt 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kOn] (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_corrupt F)
#capswalk cGCorrupt 20 fun (F : AuthKindFuels) => compLoopCaps (a1gArm_corrupt F) = [F.K_on, F.K_on, F.K_on]

#dxhybC gGenSPK 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kOn, .kOn, .kOn] (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_genSPKH F)
#capswalk cGGenSPK 20 fun (F : AuthKindFuels) =>
  compLoopCaps (a1gArm_genSPKH F) = [F.K_on, F.K_on, F.K_on, F.K_on, F.K_on]

#dxhybC gGenOPK 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn] (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_genOPK F)
#capswalk cGGenOPK 20 fun (F : AuthKindFuels) => compLoopCaps (a1gArm_genOPK F) = [F.K_on, F.K_on]

#dxhybC gSendT 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kDh, .kOn, .kDh, .kOn, .kDh, .kDh, .kOn, .kRo, .kRo, .kOn, .kOn]
    (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_sendH S F true)
#capswalk cGSendT 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gArm_sendH S F true) =
  [F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
   F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_ro, F.K_ro,
   F.K_on, F.K_on]

#dxhybC gSendF 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kDh, .kOn, .kDh, .kOn, .kDh, .kDh, .kOn, .kRo, .kRo, .kOn, .kOn]
    (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_sendH S F false)
#capswalk cGSendF 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gArm_sendH S F false) =
  [F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
   F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_ro, F.K_ro,
   F.K_on, F.K_on]

#dxhybC gRecvT 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kDh, .kOn]
    (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_recv S F true)
#capswalk cGRecvT 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gArm_recv S F true) =
  [F.K_on, F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_ro, F.K_ro,
   min F.K_on S.N_dh, F.K_on]

#dxhybC gRecvF 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kDh, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kDh]
    (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_recv S F false)
#capswalk cGRecvF 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gArm_recv S F false) =
  [F.K_on, F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_ro, F.K_ro, min F.K_on S.N_dh]

#dxhybC gRoQ 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .hCap, .hCap, .hCap, .kOn, .hCap]
    (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_roQuery F)
#capswalk cGRoQ 20 fun (F : AuthKindFuels) =>
  compLoopCaps (a1gArm_roQuery F) =
  [F.K_on, avlHeightCap F.K_cap, avlHeightCap F.K_cap, avlHeightCap F.K_cap, F.K_on, avlHeightCap F.K_cap]

#dxhybC gRoRoot 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .hCap, .kOn, .hCap]
    (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_roRootQueryH F)
#capswalk cGRoRoot 20 fun (F : AuthKindFuels) =>
  compLoopCaps (a1gArm_roRootQueryH F) = [F.K_on, avlHeightCap F.K_cap, F.K_on, avlHeightCap F.K_cap]

#dxhybC gReveal 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn] (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_revealDh F)
#capswalk cGReveal 20 fun (F : AuthKindFuels) => compLoopCaps (a1gArm_revealDh F) = [F.K_on]

#dxhybC gReg 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn] (.cons (cW _) (.cons gdhStShp (.cons (cW _) .nil))) (a1gArm_registerKey F)
#capswalk cGReg 20 fun (F : AuthKindFuels) => compLoopCaps (a1gArm_registerKey F) = [F.K_on]

#dxhybC gFin 20 fun (S : Setup) (b : QueryBudget) =>
  evalCompDXC [.kDh, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kOn, .kOn]
    (.cons gdhStShp (.cons () .nil)) (a1g2KindFinish S b)
#capswalk cGFin 20 fun (S : Setup) (b : QueryBudget) =>
  compLoopCaps (a1g2KindFinish S b) =
  [(AuthKindFuels.ofBudget S b).M_off, (AuthKindFuels.ofBudget S b).M_off,
   (AuthKindFuels.ofBudget S b).M_dh, (AuthKindFuels.ofBudget S b).M_dh,
   min (AuthKindFuels.ofBudget S b).K_on S.N_dh, (AuthKindFuels.ofBudget S b).K_on,
   (AuthKindFuels.ofBudget S b).K_on, (AuthKindFuels.ofBudget S b).M_sess,
   min (AuthKindFuels.ofBudget S b).K_on S.N_dh, (AuthKindFuels.ofBudget S b).M_off,
   (AuthKindFuels.ofBudget S b).M_off, (AuthKindFuels.ofBudget S b).M_dh,
   (AuthKindFuels.ofBudget S b).M_sess, min (AuthKindFuels.ofBudget S b).K_on S.N_dh]

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhCerts
