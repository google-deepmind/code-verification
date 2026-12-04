/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosed  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX

/-!
# `AuTGdhXStepN` Discharged (`AuthGdhXStepNK1Asm`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Discharges `AuthGdhClosedD.AuTGdhXStepN` directly via the reflective `#dxhybC` + `#capswalk`
evaluator in `AutoPqAuthGdhDX` and instantiates the `#5` / `#16` `Auth.gdh` closers.
-/

public section

set_option autoImplicit false

open _root_.MainSecurity (AllGameQueriesFit)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame gdhWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD (AuTGdhXStepN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (unboundedAuthSide_toNoWireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuthGdhCHT AuthGdhQCT
  canonAuthHeadlineRedsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest UnboundedAuthSide)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm

/-- **`AuTGdhXStepN` holds** (PQXDH `#5` / `#16`): discharged via `AutoPqAuthGdhDX`. -/
theorem auTGdhXStepN_holds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuTGdhXStepN S b hs :=
  fun hw64 {_ _ _ t} _ _ hsum hk0 _ ht _ hP =>
    AutoPqAuthGdhDX.auTGdh_handle_exactX_le S b hw64 hs.1.2
      (hw0_of_side (unboundedAuthSide_toNoWireMax hs)) hs.2.2.1 (by omega) hP t ht
      (fun h0 => by have := hk0 h0; omega)

/-- `AuthGdhCHT S`, unconditionally (`#5`). -/
theorem authGdhCHT_closed (S : Setup) : AuthGdhCHT S :=
  AuthGdhClosed.authGdhCHT_of_xStep S (fun b _ _ hs => auTGdhXStepN_holds S b hs)

/-- `AuthGdhQCT S`, unconditionally (`#5`). -/
theorem authGdhQCT_closed (S : Setup) : AuthGdhQCT S :=
  AuthGdhClosed.authGdhQCT_of_xStep S (fun b _ _ hs => auTGdhXStepN_holds S b hs)

/-- `#16` `KernelSim1` on `(canonAuthHeadlineRedsT S b w n).gdh`, unconditionally. -/
theorem auTGdh_kernel_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (U V : Bytes) (hUV : GdhInHonest (U, V)) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))
      (gdhWire (authGame S)) (canonAuthHeadlineRedsT S b w n).gdh w b.q_total A.1.run (U, V) :=
  AuthGdhClosed.auTGdh_kernel_of_xStep S b hs (auTGdhXStepN_holds S b hs) A hFit U V hUV

/-- `#16` `CanonDom1` on `canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))`,
unconditionally. -/
theorem auTGdh_dom_sigDdhDomShort_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (U V : Bytes) (hUV : GdhInHonest (U, V)) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V) :=
  AuthGdhClosed.auTGdh_dom_sigDdhDomShort_of_xStep S b hs (auTGdhXStepN_holds S b hs) A hFit U V
    hUV

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm
