/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN  -- proof-setup: allow-public-import

/-!
# Closed `Auth.gdh` (`#5` + `#16`) Assembly (`AuthGdhClosed`)

Untrusted, proof-side only (`Computational/Proofs/`). Re-exports `AuthGdhClosedD.AuTGdhXStepN` and
`AuthGdhClosedD.auTGdhDynReachN`, instantiates `AuthGdhSimRes`'s `#5` closers (`AuthGdhCHT`,
`AuthGdhQCT`, `AuthGdhExecOKT`) and `#16` closers (`KernelSim1`, `CanonDom1`) with GDH-INIT's
premise-free honest certificate `AuthGdhHonestReachN.auTGdhHonestReachN` so only the single named
`handle` `exactX` hypothesis `AuTGdhXStepN` remains, and provides named `theorem` positive witnesses
for both Regime A (`w = 64, n = 2 ^ 20`) and `ramWireMax`-free Regime B (`w = 192, n = 2 ^ 130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosed

open OracleComp
open _root_.MainSecurity (AllGameQueriesFit)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame gdhWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest UnboundedAuthSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuthGdhCHT AuthGdhQCT
  canonAuthHeadlineRedsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (unboundedAuthSide_toNoWireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes (authGdhCHT_of_reach authGdhQCT_of_reach
  auTGdh_dom_sigDdhDomShort auTGdh_kernel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD (AuTGdhXStepN auTGdhDynReachN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN (auTGdhHonestReachN)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD (AuTGdhXStepN auTGdhDynReachN)

/-! ## `#5` Closers, Parametric Only in `hX` (`H` Discharged Unconditionally via `auTGdhHonestReachN`) -/

/-- `AuthGdhCHT S` from the `handle` `exactX` bound `AuTGdhXStepN` alone. -/
theorem authGdhCHT_of_xStep (S : Setup)
    (hX : ∀ b w n (hs : UnboundedAuthSide S b w n), AuTGdhXStepN S b hs) :
    AuthGdhCHT S :=
  authGdhCHT_of_reach S (fun b w n hs => auTGdhDynReachN hs (hX b w n hs))
    (fun _ _ _ hs => auTGdhHonestReachN (unboundedAuthSide_toNoWireMax hs))

/-- `AuthGdhQCT S` from the `handle` `exactX` bound `AuTGdhXStepN` alone. -/
theorem authGdhQCT_of_xStep (S : Setup)
    (hX : ∀ b w n (hs : UnboundedAuthSide S b w n), AuTGdhXStepN S b hs) :
    AuthGdhQCT S :=
  authGdhQCT_of_reach S (fun b w n hs => auTGdhDynReachN hs (hX b w n hs))

/-! ## `#16` Closers (`KernelSim1` & `CanonDom1`) from `AuTGdhXStepN` -/

/-- `#16` `KernelSim1` on `(canonAuthHeadlineRedsT S b w n).gdh` from `AuTGdhXStepN`. -/
theorem auTGdh_kernel_of_xStep (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (hX : AuTGdhXStepN S b hs)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (U V : Bytes) (hUV : GdhInHonest (U, V)) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))
      (gdhWire (authGame S)) (canonAuthHeadlineRedsT S b w n).gdh w b.q_total A.1.run (U, V) :=
  auTGdh_kernel S b hs (auTGdhDynReachN hs hX) A hFit U V hUV

/-- `#16` `CanonDom1` on `canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))` from `AuTGdhXStepN`. -/
theorem auTGdh_dom_sigDdhDomShort_of_xStep (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (hX : AuTGdhXStepN S b hs)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (U V : Bytes) (hUV : GdhInHonest (U, V)) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V) :=
  auTGdh_dom_sigDdhDomShort S b hs (auTGdhDynReachN hs hX) A hFit U V hUV

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosed
