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
# `#dxhybC` & `#capswalk` Certificates for All 12 `Auth.sig` Handle Arms (`AutoPqAuthSigCerts`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigCerts

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1sArm_corrupt
  a1sArm_genOPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1sArm_genSPKH
  a1sArm_roRootQueryH a1sArm_sendH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (evalCompDXC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk (cW sigStShp)

#dxhybC sInitPrin 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn] (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_initPrin F)
#capswalk cSInitPrin 20 fun (F : AuthKindFuels) => compLoopCaps (a1sArm_initPrin F) = [F.K_on, F.K_on]

#dxhybC sCorrupt 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kOn] (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_corrupt F)
#capswalk cSCorrupt 20 fun (F : AuthKindFuels) => compLoopCaps (a1sArm_corrupt F) = [F.K_on, F.K_on, F.K_on]

#dxhybC sGenSPK 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kOn, .kOn, .kOn] (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_genSPKH F)
#capswalk cSGenSPK 20 fun (F : AuthKindFuels) =>
  compLoopCaps (a1sArm_genSPKH F) = [F.K_on, F.K_on, F.K_on, F.K_on, F.K_on]

#dxhybC sGenOPK 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn] (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_genOPK F)
#capswalk cSGenOPK 20 fun (F : AuthKindFuels) => compLoopCaps (a1sArm_genOPK F) = [F.K_on, F.K_on]

#dxhybC sSendT 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kDh, .kOn, .kDh, .kOn, .kDh, .kDh, .kOn, .kRo, .kRo, .kOn, .kOn]
    (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_sendH S F true)
#capswalk cSSendT 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1sArm_sendH S F true) =
  [min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   F.K_on, F.K_ro, F.K_ro, F.K_on, F.K_on]

#dxhybC sSendF 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kDh, .kOn, .kDh, .kOn, .kDh, .kDh, .kOn, .kRo, .kRo, .kOn, .kOn]
    (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_sendH S F false)
#capswalk cSSendF 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1sArm_sendH S F false) =
  [min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   F.K_on, F.K_ro, F.K_ro, F.K_on, F.K_on]

#dxhybC sRecvT 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kDh, .kOn]
    (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_recv S F true)
#capswalk cSRecvT 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1sArm_recv S F true) =
  [F.K_on, F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_ro, F.K_ro,
   min F.K_on S.N_dh, F.K_on]

#dxhybC sRecvF 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .kOn, .kDh, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kDh]
    (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_recv S F false)
#capswalk cSRecvF 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1sArm_recv S F false) =
  [F.K_on, F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_ro, F.K_ro, min F.K_on S.N_dh]

#dxhybC sRoQ 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .hCap, .hCap, .hCap, .kOn, .hCap]
    (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_roQuery F)
#capswalk cSRoQ 20 fun (F : AuthKindFuels) =>
  compLoopCaps (a1sArm_roQuery F) =
  [F.K_on, avlHeightCap F.K_cap, avlHeightCap F.K_cap, avlHeightCap F.K_cap, F.K_on, avlHeightCap F.K_cap]

#dxhybC sRoRoot 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn, .hCap, .kOn, .hCap]
    (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_roRootQueryH F)
#capswalk cSRoRoot 20 fun (F : AuthKindFuels) =>
  compLoopCaps (a1sArm_roRootQueryH F) = [F.K_on, avlHeightCap F.K_cap, F.K_on, avlHeightCap F.K_cap]

#dxhybC sReveal 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn] (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_revealDh F)
#capswalk cSReveal 20 fun (F : AuthKindFuels) => compLoopCaps (a1sArm_revealDh F) = [F.K_on]

#dxhybC sReg 20 fun (F : AuthKindFuels) =>
  evalCompDXC [.kOn] (.cons (cW _) (.cons sigStShp (.cons (cW _) .nil))) (a1sArm_registerKey F)
#capswalk cSReg 20 fun (F : AuthKindFuels) => compLoopCaps (a1sArm_registerKey F) = [F.K_on]

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigCerts
