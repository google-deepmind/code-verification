/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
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
# Canonical `Auth.gdh` (`canonAuTGdhR`) `AuTGdhDynReachG`, `compQFit`, & Step Fuels (`AuthGdhSimMidGsupp`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMMacros RAMProgram
  RAMSnapshot RAMWidthOK runnerIOK stepFuel wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit
  a1gArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH
  a1gArm_roRootQueryH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regLen)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit compileRedB
  run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay boolLay pbPairLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natHandlePC)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest UnboundedAuthSide
  authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax
  gsuppFiniteAll_authSigDdh_nativeAnsAG localCanonAuTGdhR_eq_canonAuTGdhR
  localCanonAuTGdh_phases_le_cap unboundedAuthSide_toNoWireMax)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (gsupp_bind_elim)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (hp2Kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhNatRCG canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (pqCanonKindListOffOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (authChalDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (isVarAuthPTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  pqCanon1HpOffOn pqCanonDeltaOffOn pqCanonFB pqCanonHB pqCanonHm pqCanonLayoutOK
  q_total_le_two_pow_192_of_ramWidthOK)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns auTGdhShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigShortDom)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (localCanonAuTGdh_hp_le_hm)

/-- Canonical short-domain predicate on `pqAuthSigAndDdhIface` (`AuthSigValLev.AuSigShortDom`,
bounding `mk ≤ 16384`, `ad ≤ 200000`, `pt/ct ≤ 2 ^ 17` so `pqChalAnsBudget ≤ authAnsCap`). -/
abbrev AuSigDdhShortDom := AuSigShortDom

/-- Boolean discriminator for the 4 variable-length SPQR/AEAD primitive tags on `pqAuthSigAndDdhIface`. -/
@[expose] def isVarSigDdhTag : pqAuthSigAndDdhIface.Tag → Bool
  | .inl t => isVarAuthPTag t
  | .inr _ => false

/-- Canonical `Auth.gdh` T-transducer at `64 ≤ w` (`rfl`-equal to `(canonAuthHeadlineRedsT S b w n).gdh`
via `canonAuthHeadlineRedsT_of_ge64`, with `.r = numRegs`). -/
noncomputable abbrev canonAuTGdhTrans (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) : OracleRAMTransducer :=
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  withKindFuels (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTGdhR S b w (by omega)) (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)))
    (canonAuthHeadlineFuels S b n).gdhKs

/-- **`(Q_bare, Q_short, q_cap, AuthGdhSideNoWireMax)`-parametric 2-kind dynamic reachability
contract for `canonAuTGdhR`** (following `PqCanonAuthIntSim.AuHmDynReachG` 1:1 and matching
`AuthGdhDynXArms` + `AuthGdhDynXCost`; non-vacuous at BOTH Regime A `w = 64, n = 2 ^ 20, q_cap = n`
and Regime B `w = 192, n = 2 ^ 130, q_cap = 2 ^ 20` since `AuthGdhSideNoWireMax` omits `n ≤ ramWireMax`):
- `reachInit`, `fitsInit`, and `xInit` require only `GdhInHonest x` (`x.1.length ≤ 32 ∧ x.2.length ≤ 32`,
  and `AuthGdhSimRes` lifts `init` to arbitrary `nIO`-bounded inputs under `UnboundedAuthSide` via `clampPhase1`);
- `xInit`, `costXStep`, and `xFin` accept an explicit `(hw64 : 64 ≤ w)` parameter;
- `qShortStepOn` holds under bare `auTGdhAns w hw0` for `Q_bare` (`AuthSigDdhDomShort (2 ^ 17) ...`, `#16`);
- `qShortStepOn_shortDom` holds under conjoined `auTGdhShortAns w hw0` for `Q_short` (`AuSigDdhShortDom`, `#5`). -/
structure AuTGdhDynReachG (S : Setup) (b : QueryBudget) {w n : ℕ}
    (Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (q_cap : ℕ) (hSide : AuthGdhSideNoWireMax S b w n) where
  /-- 2-kind `(c0, c1)` reachable-state predicate on `(canonAuTGdhR S b w hw0).σ.denote`. -/
  Reach2 : ℕ → ℕ → (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote → Prop
  /-- `init` establishes `Reach2 0 0` on `gsupp` for every `GdhInHonest x`. -/
  reachInit :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ (x : Bytes × Bytes), GdhInHonest x →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).init (.cons x .nil)),
        Reach2 0 0 v.2
  /-- Online (`kind = 0`) `handle` step advances `Reach2 c0 c1 → Reach2 (c0 + 1) c1`. -/
  reachStep0 :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 (c0 + 1) c1 v.2
  /-- Offline (`kind ≠ 0`) `handle` step advances `Reach2 c0 c1 → Reach2 c0 (c1 + 1)`. -/
  reachStep1 :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 < authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t ≠ 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 c0 (c1 + 1) v.2
  /-- `compFitsW` on `init` for `GdhInHonest x`. -/
  fitsInit :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ (x : Bytes × Bytes), GdhInHonest x →
      compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).init (.cons x .nil)
  /-- `compFitsW` on `handle`. -/
  fitsStep :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  /-- `compFitsW` on `finish`. -/
  fitsFin :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).finish (.cons s (.cons bv .nil))
  /-- `exactX` extra-cost bound `≤ 1,000,000,000` on `init` for `GdhInHonest x`. -/
  xInit :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ (_hw64 : 64 ≤ w) (x : Bytes × Bytes), GdhInHonest x →
      exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).init (.cons x .nil) ≤ 1000000000
  /-- Combined per-kind `35 * costAtS + exactX` bound on `handle` (compatible with unchanged
  `canonAuthHeadlineFuels.gdhXS` and `gdhKs`). -/
  costXStep :
    let hw0 : 0 < w := hw0_of_side hSide
    let R := canonAuTGdhR S b w hw0
    ∀ (_hw64 : 64 ≤ w) {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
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
              160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1))
  /-- `exactX` extra-cost bound `≤ gdhXF` on `finish`. -/
  xFin :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ (_hw64 : 64 ≤ w) {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
      Reach2 c0 c1 s →
      exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
        (canonAuthHeadlineFuels S b n).gdhXF
  /-- Per-kind worst-case encoded response bit-length on `handle`. -/
  respStep :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
  /-- Online (`kind = 0`) `compQFit` for `Q_bare` under bare `auTGdhAns w hw0` (`#16`). -/
  qShortStepOn :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auTGdhAns w hw0) Q_bare
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))
  /-- Online (`kind = 0`) `compQFit` for `Q_short` under conjoined `auTGdhShortAns w hw0` (`#5`). -/
  qShortStepOn_shortDom :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auTGdhShortAns w hw0) Q_short
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))

/-- Headline `UnboundedAuthSide` specialization of `AuTGdhDynReachG` at
`Q_bare := AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)`, `Q_short := AuSigDdhShortDom`, `q_cap := n`. -/
abbrev AuTGdhDynReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : Type :=
  AuTGdhDynReachG S b (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuSigDdhShortDom n
    (unboundedAuthSide_toNoWireMax hs)

/-- `(authGame S).kind t` is `0` or `1`, matching `(authQueryKind t).val`. -/
theorem authGame_kind_Zero_or_One (S : Setup) (t : AuthQuery S) :
    ((authGame S).kind t = 0 ↔ authQueryKind t = 0) ∧
    ((authGame S).kind t ≠ 0 ↔ (authGame S).kind t = 1 ∧ authQueryKind t = 1) := by
  have hlt : (authQueryKind t).val < 2 := (authQueryKind t).isLt
  have hkeq : (authGame S).kind t = (authQueryKind t).val := rfl
  rcases h : authQueryKind t with ⟨_ | _ | k, hk⟩
  · simp [hkeq, h]
  · simp [hkeq, h]
  · omega

/-! ### Static `gsupp` / `compQFit` / `DesSer` / Fuel Helpers for `canonAuTGdhR` -/

theorem gsupp_mem_pure {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

private theorem gsupp_mem_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (x : α) {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (g x)) :
    y ∈ gsupp I A (oa >>= g) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv
      rw [gsupp_pure_subset A₁ a hv]
      exact gsupp_mem_pure A₂ a
  | query_bind t mx ih =>
      intro v hv
      rcases t with n | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨u, h1, h2⟩ := hv
        exact ⟨u, h1, ih u h2⟩
      · obtain ⟨u, hu, hvu⟩ := gsupp_bind_elim hv
        exact gsupp_mem_bind A₂ _ _ u
          (mem_gsupp_query A₂ g x u (hImp g x u (gsupp_query_inr_subset A₁ g x hu)))
          (ih u hvu)

theorem phaseOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₁)
    (hImp : ∀ pq b, Rel₁ pq b → Rel₂ pq b) :
    PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, fun v c' hpc hfd hvg =>
      let ⟨hp1, hp2, hp3, hp4⟩ := h9 v c' hpc hfd hvg
      ⟨hp1, hp2, hp3, hImp _ _ hp4⟩⟩

private theorem iterM_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (step : α → OracleComp (unifSpec + wireSpec I) α) :
    ∀ (j : ℕ) (a₀ : α), gsupp I A₁ (_root_.ReductionDsl.iterM step j a₀) ⊆
      gsupp I A₂ (_root_.ReductionDsl.iterM step j a₀)
  | 0, a₀ => gsupp_mono_ans hImp (pure a₀)
  | j + 1, a₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step a₀ >>= fun a₁ => _root_.ReductionDsl.iterM step j a₁) at hv
      obtain ⟨a₁, ha₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ a₁ (gsupp_mono_ans hImp _ ha₁)
        (iterM_gsupp_mono hImp step j a₁ hv₁)

private theorem foldML_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α β : Type} (step : α → β → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (z₀ : β), gsupp I A₁ (_root_.ReductionDsl.foldML step z₀ xs) ⊆
      gsupp I A₂ (_root_.ReductionDsl.foldML step z₀ xs)
  | [], z₀ => gsupp_mono_ans hImp (pure z₀)
  | x :: xs, z₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step x z₀ >>= fun z₁ => _root_.ReductionDsl.foldML step z₁ xs) at hv
      obtain ⟨z₁, hz₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ z₁ (gsupp_mono_ans hImp _ hz₁)
        (foldML_gsupp_mono hImp step xs z₁ hv₁)

theorem compQFit_mono_ans_dom {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A₁ A₂ : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hA : ∀ g x y, A₁ g x y → A₂ g x y) (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A₂ Q₁ cm ρ → compQFit A₁ Q₂ cm ρ := by
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
      intro ρ ⟨hc, hk⟩
      exact ⟨ihc ρ hc, fun x hx => ihk (.cons x ρ) (hk x (gsupp_mono_ans hA _ hx))⟩
  | ite b c d ihc ihd =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e n s ihn ihs =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihn ρ h
      · exact ihs _ h
  | caseSum e l r ihl ihr =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihl _ h
      · exact ihr _ h
  | iter m e body ihb =>
      intro ρ h j hj a ha
      exact ihb (.cons a ρ) (h j hj a (iterM_gsupp_mono hA _ j (e.eval ρ) ha))
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp | consumeFirstM K l p _ ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | foldM K l z fn ihf =>
      intro ρ h j hj x hx acc hacc
      exact ihf (.cons x (.cons acc ρ))
        (h j hj x hx acc (foldML_gsupp_mono hA _ ((l.eval ρ).take j) (z.eval ρ) hacc))

theorem auSigDdhShortDom_to_authSigDdhDomShort (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (h : AuSigDdhShortDom g x) :
    AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x := by
  rcases g with (t0 | t0) | _
  · cases t0 <;> trivial
  · cases t0 with
    | spqrInitSend _ _ => exact h
    | spqrInitRecv _ _ => exact ⟨h.1, h.2⟩
    | aeadEnc _ _ _ => exact h.2.2
    | aeadDec _ _ _ => exact h.2.2
    | _ => trivial
  · trivial

theorem authSigDdhDomShort_eq_authChalDomShort (B_spqr B_pt B_ct : ℕ)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote) :
    AuthSigDdhDomShort B_spqr B_pt B_ct g x ↔
      authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct g x := by
  rcases g with _ | _ <;> exact Iff.rfl

private def compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => !isVar g
  | _, _, .bind m k | _, _, .ite _ m k | _, _, .caseOpt _ m k | _, _, .caseSum _ m k =>
      compNoVarTag isVar m && compNoVarTag isVar k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compNoVarTag isVar b

private theorem compQFit_of_compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (isVar : I₁.Tag → Bool) (hQ : ∀ g x, isVar g = false → Q g x)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    ∀ (ρ : Env Γ), compNoVarTag isVar c = true → compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e =>
      intro ρ h
      simp only [compNoVarTag, Bool.not_eq_true'] at h
      exact hQ g (e.eval ρ) h
  | bind m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      exact ⟨ihm ρ h.1, fun x _ => ihk (.cons x ρ) h.2⟩
  | ite b m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]; split_ifs <;> [exact ihm ρ h.1; exact ihk ρ h.2]
  | caseOpt e m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]; cases e.eval ρ <;> [exact ihm ρ h.1; exact ihk _ h.2]
  | caseSum e m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]; cases e.eval ρ <;> [exact ihm _ h.1; exact ihk _ h.2]
  | iter _ _ _ ih => intro ρ h _ _ a _; exact ih (.cons a ρ) h
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ h x _; exact ih (.cons x ρ) h
  | foldM _ _ _ _ ih => intro ρ h _ _ x _ acc _; exact ih (.cons x (.cons acc ρ)) h

private theorem compNoVarTag_false {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compNoVarTag (fun _ => false) c = true := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compNoVarTag, ih1, ih2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem compQFit_true {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    compQFit A (fun _ _ => True) c ρ :=
  compQFit_of_compNoVarTag A (fun _ _ => True) (fun _ => false) (fun _ _ _ => trivial) c ρ
    (compNoVarTag_false c)

private theorem compNoVarTag_reSampC {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (f : SampFn I₁) (isVar : I₁.Tag → Bool)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compNoVarTag (I₁ := reSampI I₁ f) isVar (reSampC f c) = compNoVarTag isVar c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [reSampC, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [reSampC, compNoVarTag, ih]

private theorem compNoVarTag_compRename {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    ∀ {Γ Δ : List (Ty S₁)} (ren : ∀ {u}, Var Γ u → Var Δ u)
      {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compNoVarTag isVar (compRename ren c) = compNoVarTag isVar c := by
  intro Γ Δ ren t c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compNoVarTag, ih]

private theorem compNoVarTag_canonKiTruncReSamp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hc : compNoVarTag isVarSigDdhTag c = true) :
    compNoVarTag (I₁ := kiSdJ w hw0) isVarSigDdhTag
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) = true := by
  rw [compNoVarTag_reSampC]
  dsimp only [canonAuTruncC]
  induction c with
  | ret _ | sample _ _ => rfl
  | query g e =>
      simp only [compNoVarTag, Bool.not_eq_true'] at hc
      rcases g with (t0 | t0) | (m | ⟨⟩)
      · cases t0 <;> rfl
      · cases t0 with
        | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases hc
        | _ => rfl
      · rfl
      · rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compNoVarTag, Bool.and_eq_true] at hc
      simp only [mapQueryComp, compNoVarTag, ih1 hc.1, ih2 hc.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih hc

theorem auSigDdhShortDom_of_not_var (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (h : isVarSigDdhTag g = false) :
    AuSigDdhShortDom g x := by
  rcases g with (t0 | t0) | _
  · cases t0 <;> trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases h
    | _ => trivial
  · trivial

theorem authSigDdhDomShort_of_not_var (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (h : isVarSigDdhTag g = false) :
    AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x :=
  auSigDdhShortDom_to_authSigDdhDomShort g x (auSigDdhShortDom_of_not_var g x h)

private theorem compNoVarTag_a1gInit (S : Setup) (b : QueryBudget) :
    compNoVarTag isVarSigDdhTag (clampIn1 (a1g2KindProgH S b)).init = true := by
  dsimp only [clampIn1, clampPhase1, a1g2KindProgH]
  have hc : PqCanonClampIn.needsClamp (.prod (PB 32) (PB 32)) = true := rfl
  rw [hc]
  simp only [↓reduceIte, compNoVarTag, compNoVarTag_compRename, Bool.true_and]
  simp only [a1g2KindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals rfl

private theorem compNoVarTag_a1gFinish (S : Setup) (b : QueryBudget) :
    compNoVarTag isVarSigDdhTag (clampIn1 (a1g2KindProgH S b)).finish = true :=
  rfl

private theorem compNoVarTag_a1gArm_roQuery (F : AuthKindFuels) :
    compNoVarTag isVarSigDdhTag (a1gArm_roQuery F) = true :=
  rfl

private theorem compNoVarTag_a1gArm_roRootQuery (F : AuthKindFuels) :
    compNoVarTag isVarSigDdhTag (a1gArm_roRootQueryH F) = true :=
  rfl

private theorem compQFit_caseSum_inl {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {x : a.denote}
    (he : e.eval ρ = .inl x) (hl : compQFit A Q l (.cons x ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hl

private theorem compQFit_caseSum_inr {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {y : b.denote}
    (he : e.eval ρ = .inr y) (hr : compQFit A Q r (.cons y ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hr

/-- **Unconditional `compQFit` on `(canonAuTGdhR S b w hw0).init`** for any `Q_dom` holding on
non-variable tags. -/
theorem canonAuTGdhR_init_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (kiSdJ w hw0))
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarSigDdhTag g = false → Q_dom g x)
    (ρ : Env [.prod (PB 32) (PB 32)]) :
    compQFit A Q_dom (canonAuTGdhR S b w hw0).init ρ :=
  compQFit_of_compNoVarTag A Q_dom isVarSigDdhTag hQ _ ρ
    (compNoVarTag_canonKiTruncReSamp hw0 _ (compNoVarTag_a1gInit S b))

/-- **Unconditional `compQFit` on `(canonAuTGdhR S b w hw0).finish`** for any `Q_dom` holding on
non-variable tags. -/
theorem canonAuTGdhR_finish_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (kiSdJ w hw0))
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarSigDdhTag g = false → Q_dom g x)
    (ρ : Env [(canonAuTGdhR S b w hw0).σ, .bool]) :
    compQFit A Q_dom (canonAuTGdhR S b w hw0).finish ρ :=
  compQFit_of_compNoVarTag A Q_dom isVarSigDdhTag hQ _ ρ
    (compNoVarTag_canonKiTruncReSamp hw0 _ (compNoVarTag_a1gFinish S b))

private theorem dispatchAuthQ_kind1_compQFit {S : Setup} {w : ℕ} (hw0 : 0 < w)
    {stTy outTy : Ty pqAtomicSig}
    (A : AnsPred (kiSdJ w hw0))
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarSigDdhTag g = false → Q_dom g x)
    (c1 c2 : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, stTy, authQueryAtomicTy] outTy)
    (c3 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, stTy, authQueryAtomicTy] outTy)
    (c4 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat (.prod .nat .nat), stTy, authQueryAtomicTy] outTy)
    (c5 c6 : Comp pqAtomicOps pqAuthSigAndDdhIface
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy, stTy, authQueryAtomicTy] outTy)
    (c7 c8 : Comp pqAtomicOps pqAuthSigAndDdhIface
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy, stTy, authQueryAtomicTy] outTy)
    (c9 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 192, stTy, authQueryAtomicTy] outTy)
    (c10 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32), stTy, authQueryAtomicTy] outTy)
    (c11 : Comp pqAtomicOps pqAuthSigAndDdhIface [.unit, stTy, authQueryAtomicTy] outTy)
    (c12 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 32, stTy, authQueryAtomicTy] outTy)
    (hc9 : compNoVarTag isVarSigDdhTag c9 = true)
    (hc10 : compNoVarTag isVarSigDdhTag c10 = true)
    (s : stTy.denote) (t : AuthQuery S) (hk : (authGame S).kind t ≠ 0) :
    compQFit A Q_dom
      (reSampC (pqBaseSampFn w hw0)
        (canonAuTruncC tightWidths (dispatchAuthQ .v1 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12)))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [dispatchAuthQ, canonAuTruncC, mapQueryComp, reSampC]
  cases t with
  | roQuery sec =>
      refine compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inl rfl ?_
      exact compQFit_of_compNoVarTag A Q_dom (isVarSigDdhTag : (kiSdJ w hw0).Tag → Bool) hQ _ _
        (compNoVarTag_canonKiTruncReSamp hw0 _ ((compNoVarTag_compRename isVarSigDdhTag _ _).trans hc9))
  | roRootQuery rk dh =>
      refine compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inl rfl ?_
      exact compQFit_of_compNoVarTag A Q_dom (isVarSigDdhTag : (kiSdJ w hw0).Tag → Bool) hQ _ _
        (compNoVarTag_canonKiTruncReSamp hw0 _ ((compNoVarTag_compRename isVarSigDdhTag _ _).trans hc10))
  | _ => exact absurd rfl hk

/-- **Unconditional `compQFit` on offline (`kind ≠ 0`) `handle` queries** (`roQuery`, `roRootQuery`). -/
theorem canonAuTGdhR_handle_kind1_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (kiSdJ w hw0))
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarSigDdhTag g = false → Q_dom g x)
    (s : (canonAuTGdhR S b w hw0).σ.denote) (t : AuthQuery S)
    (hk : (authGame S).kind t ≠ 0) :
    compQFit A Q_dom (canonAuTGdhR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
  dispatchAuthQ_kind1_compQFit hw0 A Q_dom hQ _ _ _ _ _ _ _ _ _ _ _ _
    (compNoVarTag_a1gArm_roQuery _) (compNoVarTag_a1gArm_roRootQuery _) s t hk

/-- **`GsuppFiniteAll` for `auTGdhAns w hw0`.** -/
theorem auTGdhAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (kiSdJ w hw0) (auTGdhAns w hw0) :=
  gsuppFiniteAll_authSigDdh_nativeAnsAG (pqBaseSampFn w hw0) (auAuthSigDdhCapG authAnsCap)

/-- `CompXB` for `exactX` on any `kiSdJ w hw0` computation under `auTGdhAns w hw0`. -/
theorem auTGdh_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiSdJ w hw0) Γ t) :
    CompXB (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) cm
      (exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) cm) :=
  compXB_exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (auTGdhAns_gsuppFiniteAll w hw0) cm

/-- Static frame-slot requirement bounds `compReq ≤ 2000000` across all 3 phases of `canonAuTGdhR`. -/
theorem auTGdh_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := canonAuTGdhR S b w hw0
    let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  obtain ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩⟩ := localCanonAuTGdh_phases_le_cap S b hw64 authAnsCap
  rw [localCanonAuTGdhR_eq_canonAuTGdhR] at r1 r2 r3
  exact ⟨r1, r2, r3⟩

/-- `LayoutOK` across `init`, `handle`, and `finish` of `canonAuTGdhR` (`room ≤ 2000000`). -/
theorem auTGdh_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (nIO : ℕ) :
    let hw0 : 0 < w := by omega
    let R := canonAuTGdhR S b w hw0
    let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.init) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.handle) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.finish) := by
  obtain ⟨r1, r2, r3⟩ := auTGdh_compReq_le S b hw64
  exact ⟨pqCanonLayoutOK r1, pqCanonLayoutOK r2, pqCanonLayoutOK r3⟩

private theorem wordsFor_mono_len {w a b : ℕ} (hw : 0 < w) (hab : a ≤ b) :
    wordsFor w a ≤ wordsFor w b := by
  have hw0 : w ≠ 0 := by omega
  simp only [wordsFor, hw0, ↓reduceIte]
  exact Nat.div_le_div_right (by omega)

theorem inOK_pqCanonHB_of_len_le {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hn_lt : bs.length < 2 ^ w := by
    unfold canonSpace at hsp
    omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf := wordsFor_mono_len hw0 hbs
  dsimp only [pqCanonHB, pqCanonFB]
  omega

theorem pbPairLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) {L : ℕ} (hL : L ≤ nIO) :
    ndesSlopeTD (pbPairLay 32 32) w L ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (pbPairLay 32 32) + 2 ≤ 70 := by decide
  have hc : layConst (pbPairLay 32 32) ≤ 25000 := by decide
  have hm : (laySlope (pbPairLay 32 32) + 2) * L ≤ 70 * nIO := Nat.mul_le_mul hs hL
  unfold ndesSlopeTD
  omega

theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 70 * (nIO + 1) + 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]
  simp only [boolLay, ndesSlopeTD, laySlope, layConst]
  omega

theorem authQLay_ndesSlopeTD_le {S : Setup} {w n : ℕ} (hw192 : w ≤ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) :
    ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 := by
  have h0 : (BitCodec.encode t).length ≤ n := ht
  have h1 := authQ_ndesSlopeTD_le (w := w) t h0
  change ndesSlopeTD authQLay w (BitCodec.encode t).length ≤ 70 * (n + 1) + 30000
  omega

theorem compilePhase_natHandlePC_indep_t {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hw : 0 < w) (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax lB tD₁ tS₁ tD₂ tS₂ : ℕ) {Qt Rt : Ty S₀}
    (LQ : Lay Qt) (hLQ : Computational.Proofs.WordRAM.Native.Des.LayW w LQ)
    (SR : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc regLen Rt []) (dst : ℕ)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    compilePhase w E EC (natHandlePC hw FB room xMax lB tD₁ tS₁ LQ hLQ SR dst) cm =
      compilePhase w E EC (natHandlePC hw FB room xMax lB tD₂ tS₂ LQ hLQ SR dst) cm :=
  rfl

theorem auTGdh_tB_on_le_delta0 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10850 * (canonAuthSplitNums S b).gdh.cOn +
      4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).gdh 0 := by
  dsimp only [pqCanonDeltaOffOn]
  generalize (canonAuthSplitNums S b).gdh.cOn = cOn at hb ⊢
  generalize authKindCounts b 0 = m0 at hb ⊢
  omega

theorem auTGdh_tB_off_le_delta1 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10850 * (canonAuthSplitNums S b).gdh.cOff +
      160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).gdh 1 := by
  dsimp only [pqCanonDeltaOffOn]
  generalize (canonAuthSplitNums S b).gdh.cOff = cOff at hb ⊢
  generalize authKindCounts b 0 = m0 at hb ⊢
  omega

private theorem phaseFuel_canonAuTGdhNatRCG_step (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (n : ℕ)
    (cm : Comp pqAtomicOps (kiSdJ w hw0)
      [(canonAuTGdhR S b w hw0).σ, (authCodec S).Q]
      ((authCodec S).R.prod (canonAuTGdhR S b w hw0).σ)) :
    phaseFuel 35 (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem canonAuthHeadlineFuels_gdhKs (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).gdhKs =
      pqCanonKindListOffOn 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).gdh :=
  rfl

private theorem stepFuel_pqCanonKindListOffOn_zero {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindListOffOn mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindListOffOn]
  rw [hk0]
  rfl

private theorem stepFuel_pqCanonKindListOffOn_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindListOffOn mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 160000000 * mOn + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindListOffOn]
  rw [hk1]
  rfl

private theorem auTGdh_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auTGdh_stepFuel_off_arith (hCost qTot cOff m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1)) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * cOff + 160000000 * m0 + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1))
  exact le_min (by omega) (by omega)

theorem auTGdh_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w)
    (n : ℕ) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let R := canonAuTGdhR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuTGdhNatRCG S b hw64 n F
    let s := (canonAuthSplitNums S b).gdh
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10850 * s.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    let tS := 26 * (n + 1) + 3400000000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t := by
  have h1 := phaseFuel_canonAuTGdhNatRCG_step S b hw64 hw0 n (canonAuTGdhR S b w hw0).handle
  have h2 := canonAuthHeadlineFuels_gdhKs S b n
  have h3 := stepFuel_pqCanonKindListOffOn_zero w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuTGdhR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).gdh (authGame S) t hk0
  have heq : stepFuel w
      (phaseFuel 35 (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step
        (canonAuTGdhR S b w hw0).handle)
      (canonAuthHeadlineFuels S b n).gdhKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * (canonAuTGdhR S b w hw0).handle.cost +
            (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).gdh.cOn +
        4000000000 * (authKindCounts b 0 + 1) + 280 * (n + 1) + 6800050000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_trans
    (auTGdh_stepFuel_on_arith ((canonAuTGdhR S b w hw0).handle.cost)
      b.q_total (canonAuthSplitNums S b).gdh.cOn (authKindCounts b 0) n
      (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    (le_of_eq heq.symm)

theorem auTGdh_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w)
    (n : ℕ) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let R := canonAuTGdhR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuTGdhNatRCG S b hw64 n F
    let s := (canonAuthSplitNums S b).gdh
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10850 * s.cOff + 160000000 * m0 + 400000000 + 30 * (n + 1))
    let tS := 150000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp hk1).1
  have h1 := phaseFuel_canonAuTGdhNatRCG_step S b hw64 hw0 n (canonAuTGdhR S b w hw0).handle
  have h2 := canonAuthHeadlineFuels_gdhKs S b n
  have h3 := stepFuel_pqCanonKindListOffOn_one w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuTGdhR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).gdh (authGame S) t
    hk1_eq
  have heq : stepFuel w
      (phaseFuel 35 (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step
        (canonAuTGdhR S b w hw0).handle)
      (canonAuthHeadlineFuels S b n).gdhKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * (canonAuTGdhR S b w hw0).handle.cost +
            (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).gdh.cOff +
        160000000 * authKindCounts b 0 + 400000000 + 100 * (n + 1) + 400000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_trans
    (auTGdh_stepFuel_off_arith ((canonAuTGdhR S b w hw0).handle.cost)
      b.q_total (canonAuthSplitNums S b).gdh.cOff (authKindCounts b 0) n
      (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    (le_of_eq heq.symm)

/-! ### Core 2-Kind Phase Closers (`init`, `step`, `fin`) for `canonAuTGdhR` -/

@[expose] noncomputable def auTGdhDeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuTGdhR S b w hw0).init.cost + 1000000000)

@[expose] def auTGdhDelta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).gdh 0

@[expose] def auTGdhDelta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).gdh 1

@[expose] def auTGdhHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

private theorem hp2Kind_fin_arith (w nIO ci cf xf m0 n c0 c1 hm : ℕ) (sp : ArmSplitNums)
    (h : pqCanon1HpOffOn w nIO ci cf xf 10850 m0 n 280 100 6800050000 sp c0 c1 ≤ hm) :
    hp2Kind (pqCanonHB w nIO) ((70 * (nIO + 1) + 30000) + (35 * ci + 1000000000))
      (pqCanonDeltaOffOn 10850 m0 n 280 100 6800050000 sp 0)
      (pqCanonDeltaOffOn 10850 m0 n 280 100 6800050000 sp 1) c0 c1 +
      ((70 * (nIO + 1) + 30000) + (35 * cf + xf)) ≤ hm := by
  dsimp only [pqCanon1HpOffOn, hp2Kind] at h ⊢
  omega

/-- Universal `hp2Kind + Δ_fin ≤ auTGdhHm` bound for `canonAuTGdhR` under `AuthGdhSideNoWireMax`
(holds at BOTH Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`!). -/
theorem auTGdh_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 : 0 < w := hw0_of_side hSide
    hp2Kind (pqCanonHB w (authNIO n)) (auTGdhDeltaInit S b w hw0 n)
      (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuTGdhR S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).gdhXF)) ≤
      auTGdhHm S b n := by
  let hw0 : 0 < w := hw0_of_side hSide
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  exact hp2Kind_fin_arith w (authNIO n)
    (canonAuTGdhR S b w hw0).init.cost (canonAuTGdhR S b w hw0).finish.cost
    (canonAuthHeadlineFuels S b n).gdhXF (authKindCounts b 0) n c0 c1
    (auTGdhHm S b n) (canonAuthSplitNums S b).gdh
    (localCanonAuTGdh_hp_le_hm (n := n) S b hw0 hq192 hc0 hc1)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp
