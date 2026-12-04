/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepWit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

/-!
# Canonical `Auth.gdh` (`canonAuTGdhR`) Dynamic Reachability & Phase Core (`AuthGdhSimMid`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMid

open OracleComp OracleSpec
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns auTGdhShortAns)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (localCanonAuTGdhR_costAtS_le_tight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (authGame_kind_Zero_or_One)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax
  auTGdhAns auTGdhShortAns)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuSigDdhShortDom
  AuTGdhDynReach AuTGdhDynReachG)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit (auTGdh_xInit_unbounded)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit (auTGdhPhaseFacts auTGdh_qfit)

/-- Convenience builder turning separate `exactX` bounds (`≤ min xOn (4e9*(m0+1) + 150*(n+1))` on
`kind = 0` and `≤ min xOn (8820*cOff + 4e8 + 30*(n+1))` on `kind ≠ 0`) into `AuTGdhDynReachG.costXStep`
via `localCanonAuTGdhR_costAtS_le_tight`. Fix A: the `kind = 0` component is
`8820*cOn + 4e9*(m0+1) + 150*(n+1)`, paid by `canonAuTGdhR_costAtS_le_tight58`. -/
theorem auTGdh_costXStep_of_xStep (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (s : (canonAuTGdhR S b w hw0).σ.denote) (t : AuthQuery S)
    (hX : exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOff +
            160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1))) :
    let R := canonAuTGdhR S b w hw0
    35 * costAtS R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) +
      exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10850 * (canonAuthSplitNums S b).gdh.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10850 * (canonAuthSplitNums S b).gdh.cOff +
            160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1)) := by
  intro R
  have hUnif := Nat.mul_le_mul_left 35
    (costAtS_le_cost R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  obtain ⟨hcOn, -⟩ := AuthGdhXStepWit.canonAuTGdhR_costAtS_le_tight58 S b w hw0 s t
  obtain ⟨-, hcOff⟩ := localCanonAuTGdhR_costAtS_le_tight S b w hw0 s t
  change (authQueryKind t = 0 → 35 * costAtS R.handle _ ≤ 2030 * (canonAuthSplitNums S b).gdh.cOn) at hcOn
  change (authQueryKind t = 1 → 35 * costAtS R.handle _ ≤ 2030 * (canonAuthSplitNums S b).gdh.cOff) at hcOff
  have hOnArith : ∀ (cs ex cOn m0 : ℕ),
      cs ≤ 2030 * cOn → ex ≤ 8820 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1) →
      cs + ex ≤ 10850 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1) :=
    fun _ _ _ _ h1 h2 => le_trans (Nat.add_le_add h1 h2) (le_of_eq (by ring))
  have hOffArith : ∀ (cs ex cOff m0 : ℕ),
      cs ≤ 2030 * cOff → ex ≤ 8820 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1) →
      cs + ex ≤ 10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1) :=
    fun _ _ _ _ h1 h2 => le_trans (Nat.add_le_add h1 h2) (le_of_eq (by ring))
  by_cases h0 : (authGame S).kind t = 0
  · have hk0 := hcOn ((authGame_kind_Zero_or_One S t).1.mp h0)
    simp only [h0, ↓reduceIte] at hX ⊢
    exact le_min
      (Nat.add_le_add hUnif (le_trans hX (Nat.min_le_left _ _)))
      (hOnArith _ _ _ _ hk0 (le_trans hX (Nat.min_le_right _ _)))
  · have hk1 := hcOff ((authGame_kind_Zero_or_One S t).2.mp h0).2
    simp only [h0, ↓reduceIte] at hX ⊢
    exact le_min
      (Nat.add_le_add hUnif (le_trans hX (Nat.min_le_left _ _)))
      (hOffArith _ _ _ _ hk1 (le_trans hX (Nat.min_le_right _ _)))

/-! ### Static `gsupp` / `compQFit` / `DesSer` / Fuel Helpers for `canonAuTGdhR`
Moved to `AuthGdhSimMidGsupp`, `AuthGdhSimMidInit`, `AuthGdhSimMidStepFin`, and `AuthGdhSimMidQFit`. -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMid
