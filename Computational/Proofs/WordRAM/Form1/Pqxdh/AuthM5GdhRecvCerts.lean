/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsWalk

/-!
# `#dxhybC` & `#capswalk` Certificates for Audit-M5 `Auth.gdhRecv` (`AuthM5GdhRecvCerts`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Certifies the 4 new `send`/`recv` arms (`a1gRecvArm_sendH`, `a1gRecvArm_recvH` for `opk = true/false`)
and `a1g2RecvKindFinish` (`fgExtractM5RecvK`) of `a1g2RecvKindProgH`; the remaining 8 handle arms
reuse `AutoPqAuthGdhCerts` directly via `a1gRecvLiftA1gArm`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCerts

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvKindFinish a1g2RecvShadowStTy m5RecvExtraTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
  (a1gRecvArm_recvH a1gRecvArm_sendH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (CShp evalCompDXC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk (b1568 b32 bW cW gdhStShp)

/-- Converged fixed-point `CShp` for `embedTy m5RecvExtraTy` (`(idealSessions, sendRecs)`). -/
@[expose, reducible] def gdhRecvExtraShp : CShp (embedTy m5RecvExtraTy) :=
  let n0 : Option BLin := none
  let optN := (n0, n0, false)
  let optN2 := (n0, (n0, n0, false), false)
  let sidS := (optN, (optN, (optN2, optN2)))
  let drS := (b32, (b32, b32, false), false)
  let mkS := (b32, (b32, b32, false), false)
  let bCap : BLin := ⟨932067, 0⟩
  let bAd : BLin := ⟨2000000, 0⟩
  let iasS :=
    (sidS, (b32, (b32, (b32, (b32, (b32, (b1568, (b1568, (b32, (bCap,
      (bCap, (bAd, (bCap, (bW, (drS, (b32, (b32, (b32, (b32, mkS,
        false), false), false), false), false), false), false), false), false), false),
        false), false), false), false), false), false), false), false), false)
  (iasS, (n0, b32, false), false)

/-- Converged fixed-point `CShp` for `a1g2RecvShadowStTy` (`Auth.gdhRecv`). -/
@[expose, reducible] def gdhRecvStShp : CShp a1g2RecvShadowStTy :=
  (gdhStShp, gdhRecvExtraShp, false)

#dxhybC grSendT 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC
    [.kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kDh, .kOn, .kDh, .kOn, .kDh, .kDh, .kOn, .kOn, .kDh,
     .kDh, .kDh, .kDh, .kOn, .kRo, .kRo]
    (.cons (cW _) (.cons gdhRecvStShp (.cons (cW _) .nil))) (a1gRecvArm_sendH S F true)
#capswalk cGrSendT 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gRecvArm_sendH S F true) =
  [F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
   F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_on,
   F.M_dh, min F.K_on S.N_dh, F.M_dh, min F.K_on S.N_dh, F.K_on, F.K_ro, F.K_ro]

#dxhybC grSendF 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC
    [.kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kDh, .kOn, .kDh, .kOn, .kDh, .kDh, .kOn, .kOn, .kDh,
     .kDh, .kDh, .kDh, .kOn, .kRo, .kRo]
    (.cons (cW _) (.cons gdhRecvStShp (.cons (cW _) .nil))) (a1gRecvArm_sendH S F false)
#capswalk cGrSendF 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gRecvArm_sendH S F false) =
  [F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
   F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_on,
   F.M_dh, min F.K_on S.N_dh, F.M_dh, min F.K_on S.N_dh, F.K_on, F.K_ro, F.K_ro]

#dxhybC grRecvT 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC
    [.kOn, .kOn, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kDh, .kOn, .kDh, .kOn]
    (.cons (cW _) (.cons gdhRecvStShp (.cons (cW _) .nil))) (a1gRecvArm_recvH S F true)
#capswalk cGrRecvT 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gRecvArm_recvH S F true) =
  [F.K_on, F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on,
   min F.K_on S.N_send_tot, F.K_ro, F.K_ro, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, F.K_on]

#dxhybC grRecvF 20 fun (S : Setup) (F : AuthKindFuels) =>
  evalCompDXC
    [.kOn, .kOn, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kDh, .kDh]
    (.cons (cW _) (.cons gdhRecvStShp (.cons (cW _) .nil))) (a1gRecvArm_recvH S F false)
#capswalk cGrRecvF 20 fun (S : Setup) (F : AuthKindFuels) =>
  compLoopCaps (a1gRecvArm_recvH S F false) =
  [F.K_on, F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on,
   min F.K_on S.N_send_tot, F.K_ro, F.K_ro, min F.K_on S.N_dh, min F.K_on S.N_dh]

#dxhybC grFin 20 fun (S : Setup) (b : QueryBudget) =>
  evalCompDXC [.kOn, .kDh, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn]
    (.cons gdhRecvStShp (.cons () .nil)) (a1g2RecvKindFinish S b)
#capswalk cGrFin 20 fun (S : Setup) (b : QueryBudget) =>
  compLoopCaps (a1g2RecvKindFinish S b) =
  [(AuthKindFuels.ofBudget S b).K_on,
   (AuthKindFuels.ofBudget S b).M_off, (AuthKindFuels.ofBudget S b).M_off,
   (AuthKindFuels.ofBudget S b).M_dh, (AuthKindFuels.ofBudget S b).M_dh,
   (AuthKindFuels.ofBudget S b).M_dh, (AuthKindFuels.ofBudget S b).K_on,
   (AuthKindFuels.ofBudget S b).K_on, (AuthKindFuels.ofBudget S b).M_sess,
   min (AuthKindFuels.ofBudget S b).K_on S.N_dh]

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCerts
