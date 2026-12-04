/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLinksClosed  -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.ElfNative  -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen  -- proof-setup: allow-public-import
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps

/-!
# Canonical Macro-Free PQXDH Lemma 1 Word-RAM Headline Assembly (`PqCanonHeadline`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Combines:
1. **`PqCanonSimHoles` + `PqCanonRes`:** unified canonical hoisted macro-free `OracleRAMTransducer`
   / `TwoStageRAMTransducer` families (`keyIndPqMFReds` at `D_red = 2 ^ 35` and `authPqMFReds` at
   `D_red = 2 ^ 38`), unconditional `Res.desc` (`256 * R.descBits ≤ 2 ^ 35` / `2 ^ 38`), `Res.r_le`,
   `RedGenOK1 35` / `RedGenOK 35` (`RAMMacros.none`), space-floor bounds (`pqCanonTUnif`,
   `pqCanonTSplit`), and hoisted `KeyIndAdvLinkSpqr` / `AuthAdvLinkSpqr`;
2. **`PqCanonFuels`:** `w = 64`-satisfiable native fuel witnesses (`canonKeyIndNatFuels`,
   `canonAuthNatFuels`) and unconditional proofs of all **33 static transducer fuel obligations**
   (`tStep_le`, `tPre_le`, `tPost_le`, `total_le`, `kind_le`) across all 10 PQXDH arms (valid for
   every `b : QueryBudget`, including `b.q_total = 0`);
3. **`PqCanonSplitCosts`:** unconditional per-query-kind `SplitCost1Cert` / `SplitCost2Cert`
   certificates at `stepCostBudgetSplitRAM S b b.q_ro` (`KeyInd`) and
   `stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)` (`Auth`) for all 10 hoisted PQXDH reductions;
4. **`PqxdhLinksClosed`:** unconditional 1-stage and 2-stage native word-RAM transducer
   linkers (`keyIndTransducerLinks`, `authTransducerLinks`, `keyIndTransducerLinks_at`,
   `authTransducerLinks_at`).

### Note on `Res.desc` and `2 ≤ τ` (`C ≥ 91`)

In the generic `DescBits.compileRed_descBits_le` bound (`2 * C * w * (|R| + 1) ≤ 2 ^ (22 + τ)` when
`|R| ≤ 2 ^ τ`), `w ≥ 64` requires `2 ≤ τ` (`C ≥ 91`: `pqEMF w` has `C = 1043 ≥ 91`, `pqAuthEMF w`
has `C = 1060 ≥ 91`, and `PqQuerySerG` has `C = 1145 ≥ 91`). On the canonical PQXDH macro-free
families assembled here, `PqMFTightKeyInd` (`≤ 2 ^ 27` bits, so `256 * descBits ≤ 2 ^ 35`) and
`PqMFTightAuth` / `PqMFTightAuthCodec` (`≤ 2 ^ 30` bits, so `256 * descBits ≤ 2 ^ 38`) discharge
`Res.desc` directly by structural per-arm code-length bounds without requiring a separate `2 ≤ τ`
hypothesis, while remaining compatible with any generic `2 ≤ τ` (`C ≥ 91`) discharger.

### Remaining Named Open Leaf Hypotheses

With `Res.desc`, `Res.r_le`, `RedGenOK`, all 33 static fuel inequalities, all 10 split-cost
certificates (`canonKeyIndSplitOK`, `canonAuthSplitOK`), and all 10 1-stage/2-stage native
transducer linkers (`PqxdhLinksClosed`) **closed unconditionally**, the Lemma 1 Word-RAM headline
(`PqxdhCorrectAndSecureAbstractδ` and tight `(2 ^ 35, 2 ^ 38)` `PqxdhCorrectAndSecureAbstractδAt`)
is reduced to three orthogonal, `w = 64`-satisfiable leaf bundles:
* `KeyIndChainHonestHyps` / `AuthChainHonestHyps` (`chain_halts` + `honestResp` at the concrete
  canonical fuels `canonKeyIndHeadlineFuels` / `canonAuthHeadlineFuels`);
* `KeyIndQueryCapHyps` / `AuthQueryCapHyps` (`queryCaps` on the 3 `KeyInd` and 7 `Auth` arms);
* `KeyIndSimHoleHyps` / `AuthSimHoleHyps` (`CanonKeyIndKernelSimH` / `KeyIndCompileSimHolesPqMF` and
  `AuthCompileSimHolesPqMF`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMMacros
  RAMWordWindow TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec)
open _root_.ReductionDsl (CostedReduction Env GameCodec Iface TwoStageCostedReduction Ty
  pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv KeyIndAdversary KeyIndQuery QueryBudget
  Setup gdhPrimQueryBudget gdhQueryBudget primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authQueryKind keyIndKindCounts
  keyIndQueryKind stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire cpaWire gdhWire intWire keyIndGame mkWire
  shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  PqxdhKeyIndAbstractδ PqxdhKeyIndAbstractδAt authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CkInHonest
  CpaIn₂Honest Form1Auth1KeyForAbstract Form1KeyIndForAbstract GdhInHonest IntAnsHonest MkAnsHonest
  PrimAnsHonest RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMStage1ChainHaltsByKind
  RAMStage1ChainHonestResp ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedAuthSide
  UnboundedSide UnitInHonest authNIO cpaChOK gdhChalPreds intChalPreds keyIndNIO liftChalPred
  mkChalPreds pqChalAnsBudget pqPrimAnsBudget primChalPreds sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange ckH_inRange
  cpaH_inRange gdhKH_toAuth_inRange mkH_tight shcrAH_inRange shcrKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR canonAuCpaR2 canonAuGdhR
  canonAuHmR canonAuMkR canonAuShcrR2 canonAuSigR canonKiGdhR canonKiSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthCanonKernelSimG AuthCompileSimHolesPqMF AuthNatFuels CanonKeyIndKernelSimH KeyIndNatFuels authAnsCap authPqMFRedsOf keyIndAnsCap keyIndPqMFRedsOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped KeyIndCompileSimHolesPqMF authPqMFReds authPqMFReds_of_ge64 form1Auth1KeyForAbstract_38_of_canonPhaseHyps form1KeyIndForAbstract_35_of_canonPhaseHyps keyIndCanonKernelSimH_of_pqMFHoles keyIndPqMFReds keyIndPqMFReds_of_ge64 pqCanonQFix pqCanonQKind pqCanonTSplit pqCanonTUnif pqxdhAbstractδAt_35_38_of_canonPhaseHyps pqxdhAbstractδ_of_canonPhaseHyps pqxdhAuth1KeyAbstractδAt_38_of_canonPhaseHyps pqxdhAuth1KeyAbstractδ_of_canonPhaseHyps pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHyps pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHyps pqxdhKeyIndAbstractδAt_35_of_canonPhaseHyps pqxdhKeyIndAbstractδ_of_canonPhaseHyps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK ArmSplit2OK ArmSplitNums AuthCanonExecHyps AuthSplitNums AuthSplitOK CanonArm1ExecOK CanonArm2ExecOK KeyIndCanonExecHyps KeyIndSplitNums KeyIndSplitOK canonAuSigDdhC_costAtS_le canonAuthNatFuels canonKiAuthPrimC_costAtS_le canonKiAuthSigDdhC_costAtS_le canonKeyIndNatFuels costAtS_reSampC hmH_exact)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert SplitCost2Cert
  a1g2KindProgH_splitCert a1s2KindProgH_splitCert aeadCpa1KeyKindProgH_splitCert
  fgKeyInd1KeyGapDhKindAtomicProgH_splitCert prfCk1KeyKindProgH_splitCert
  prfHmac1KeyKindProgH_splitCert prfMsgKeys1KeyKindProgH_splitCert shcrAuth1KeyKindProgH_splitCert
  shcrKeyInd1KeyKindAtomicProgH_splitCert sigKeyInd1KeyKindAtomicProgH_splitCert)
open Computational.Proofs.WordRAM.Link.PqxdhLinksClosed (authTransducerLinks authTransducerLinks_at
  keyIndTransducerLinks keyIndTransducerLinks_at)

/-! ## 1. Unconditional `SplitOK` Closure & Canonical Headline Fuel / Reduction Witnesses -/

/-- Extracts `ArmSplitNums` from a 1-stage `SplitCost1Cert`. -/
@[expose] def armSplitNumsOf1 {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost1Cert R kind counts cSplit) : ArmSplitNums :=
  ⟨c.cFix, c.cOn, c.cOff⟩

/-- Extracts `ArmSplitNums` from a 2-stage `SplitCost2Cert`. -/
@[expose] def armSplitNumsOf2 {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost2Cert R kind counts cSplit) : ArmSplitNums :=
  ⟨c.cFix, c.cOn, c.cOff⟩

theorem armSplit1OK_of_cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost1Cert R kind counts cSplit) :
    ArmSplit1OK R counts cSplit (armSplitNumsOf1 c) :=
  ⟨c.fix_le, c.split_le⟩

theorem armSplit2OK_of_cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost2Cert R kind counts cSplit) :
    ArmSplit2OK R counts cSplit (armSplitNumsOf2 c) :=
  ⟨c.fix_le, c.split_le⟩

/-- Concrete nominal split-cost triples for all 3 hoisted `KeyInd` arms. -/
@[expose] def canonKeyIndSplitNums (S : Setup) (b : QueryBudget) : KeyIndSplitNums where
  sig := armSplitNumsOf1 (sigKeyInd1KeyKindAtomicProgH_splitCert S b)
  gdh := armSplitNumsOf1 (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert S b)
  shcr := armSplitNumsOf2 (shcrKeyInd1KeyKindAtomicProgH_splitCert S b)

/-- **Unconditional `KeyIndSplitOK`** for all `S` and `b`. -/
theorem canonKeyIndSplitOK (S : Setup) (b : QueryBudget) :
    KeyIndSplitOK S b (canonKeyIndSplitNums S b) where
  sig := armSplit1OK_of_cert (sigKeyInd1KeyKindAtomicProgH_splitCert S b)
  gdh := armSplit1OK_of_cert (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert S b)
  shcr := armSplit2OK_of_cert (shcrKeyInd1KeyKindAtomicProgH_splitCert S b)

/-- Concrete nominal split-cost triples for all 7 hoisted `Auth` arms. -/
@[expose] def canonAuthSplitNums (S : Setup) (b : QueryBudget) : AuthSplitNums where
  sig := armSplitNumsOf1 (a1s2KindProgH_splitCert S b)
  shcr := armSplitNumsOf2 (shcrAuth1KeyKindProgH_splitCert S b)
  gdh := armSplitNumsOf1 (a1g2KindProgH_splitCert S b)
  ck := armSplitNumsOf1 (prfCk1KeyKindProgH_splitCert S b)
  msgk := armSplitNumsOf1 (prfMsgKeys1KeyKindProgH_splitCert S b)
  cpa := armSplitNumsOf2 (aeadCpa1KeyKindProgH_splitCert S b)
  int := armSplitNumsOf1 (prfHmac1KeyKindProgH_splitCert S b)

/-- **Unconditional `AuthSplitOK`** for all `S` and `b`. -/
theorem canonAuthSplitOK (S : Setup) (b : QueryBudget) :
    AuthSplitOK S b (canonAuthSplitNums S b) where
  sig := armSplit1OK_of_cert (a1s2KindProgH_splitCert S b)
  shcr := armSplit2OK_of_cert (shcrAuth1KeyKindProgH_splitCert S b)
  gdh := armSplit1OK_of_cert (a1g2KindProgH_splitCert S b)
  ck := armSplit1OK_of_cert (prfCk1KeyKindProgH_splitCert S b)
  msgk := armSplit1OK_of_cert (prfMsgKeys1KeyKindProgH_splitCert S b)
  cpa := armSplit2OK_of_cert (aeadCpa1KeyKindProgH_splitCert S b)
  int := armSplit1OK_of_cert (prfHmac1KeyKindProgH_splitCert S b)

/-- Canonical `KeyIndNatFuels` with `canonKeyIndSplitNums` wired in. -/
@[expose] def canonKeyIndHeadlineFuels (S : Setup) (b : QueryBudget) (n : ℕ) : KeyIndNatFuels :=
  canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)

/-- Canonical `AuthNatFuels` with `canonAuthSplitNums` wired in. -/
@[expose] def canonAuthHeadlineFuels (S : Setup) (b : QueryBudget) (n : ℕ) : AuthNatFuels :=
  canonAuthNatFuels b n (canonAuthSplitNums S b)

/-- Canonical hoisted macro-free `KeyIndPqMFReds` at `canonKeyIndHeadlineFuels`. -/
def canonKeyIndHeadlineReds (S : Setup) (b : QueryBudget) (w n : ℕ) : KeyIndReds :=
  keyIndPqMFReds S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b w n

theorem canonKeyIndHeadlineReds_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    canonKeyIndHeadlineReds S b w n =
      keyIndPqMFRedsOf S b hw n (canonKeyIndHeadlineFuels S b n) :=
  keyIndPqMFReds_of_ge64 S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b hw n

/-- Canonical hoisted macro-free `AuthPqMFReds` at `canonAuthHeadlineFuels`. -/
def canonAuthHeadlineReds (S : Setup) (b : QueryBudget) (w n : ℕ) : AuthReds :=
  authPqMFReds S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b w n

theorem canonAuthHeadlineReds_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    canonAuthHeadlineReds S b w n =
      authPqMFRedsOf S b hw n (canonAuthHeadlineFuels S b n) :=
  authPqMFReds_of_ge64 S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b hw n

/-! ## 2. Per-Kind `35 * costAtS` Bounds on All 10 Canonical Reductions (for `chain_halts`) -/

/-- `KeyInd.sig` (`canonKiSigR`) per-kind `35 * costAtS` bounds matching `pqCanonKindList 1925`. -/
theorem canonKiSigR_costAtS_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonKiSigR S b w hw).σ.denote) (t : KeyIndQuery S) :
    (keyIndQueryKind t = 0 →
      35 * costAtS (canonKiSigR S b w hw).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).sig.cOn) ∧
    (keyIndQueryKind t = 1 →
      35 * costAtS (canonKiSigR S b w hw).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).sig.cOff) := by
  have hT := (sigKH_toAuth_inRange S b).handle
  let cert := sigKeyInd1KeyKindAtomicProgH_splitCert S b
  have hmul : costAtS (canonKiSigR S b w hw).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      55 * costAtS (sigKeyInd1KeyKindAtomicProgH S b).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiSigR, Computational.Proofs.WordRAM.Compile.ReSamp.reSampR]
    rw [costAtS_reSampC]
    exact canonKiAuthSigDdhC_costAtS_le _ hT _
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hc := cert.on_le st t h0
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, cert] at *; omega
  · have hc := cert.off_le st t h1
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, cert] at *; omega

/-- `KeyInd.gdh` (`canonKiGdhR`) per-kind `35 * costAtS` bounds matching `pqCanonKindList 1925`. -/
theorem canonKiGdhR_costAtS_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonKiGdhR S b w hw).σ.denote) (t : KeyIndQuery S) :
    (keyIndQueryKind t = 0 →
      35 * costAtS (canonKiGdhR S b w hw).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).gdh.cOn) ∧
    (keyIndQueryKind t = 1 →
      35 * costAtS (canonKiGdhR S b w hw).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).gdh.cOff) := by
  have hT := (gdhKH_toAuth_inRange S b).handle
  let cert := fgKeyInd1KeyGapDhKindAtomicProgH_splitCert S b
  have hmul : costAtS (canonKiGdhR S b w hw).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      55 * costAtS (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiGdhR, Computational.Proofs.WordRAM.Compile.ReSamp.reSampR]
    rw [costAtS_reSampC]
    exact canonKiAuthSigDdhC_costAtS_le _ hT _
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hc := cert.on_le st t h0
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, cert] at *; omega
  · have hc := cert.off_le st t h1
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, cert] at *; omega

/-- `KeyInd.shcr` (`canonKiShcrHR2`) per-kind `35 * costAtS` bounds matching `pqCanonKindList 1925`. -/
theorem canonKiShcrHR2_costAtS_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonKiShcrHR2 S b w hw).σ.denote) (t : KeyIndQuery S) :
    (keyIndQueryKind t = 0 →
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePre
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOn ∧
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePost
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOn) ∧
    (keyIndQueryKind t = 1 →
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePre
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOff ∧
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePost
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOff) := by
  have hT := shcrKH_toAuth_inRange S b
  let cert := shcrKeyInd1KeyKindAtomicProgH_splitCert S b
  have hmPre : costAtS (canonKiShcrHR2 S b w hw).handlePre
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      55 * costAtS (shcrKeyInd1KeyKindAtomicProgH S b).handlePre
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiShcrHR2, Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2]
    rw [costAtS_reSampC]
    exact canonKiAuthPrimC_costAtS_le _ hT.handlePre _
  have hmPost : costAtS (canonKiShcrHR2 S b w hw).handlePost
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      55 * costAtS (shcrKeyInd1KeyKindAtomicProgH S b).handlePost
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiShcrHR2, Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2]
    rw [costAtS_reSampC]
    exact canonKiAuthPrimC_costAtS_le _ hT.handlePost _
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun h1 => ⟨?_, ?_⟩⟩
  · have hc := cert.pre_on_le st t h0; dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; omega
  · have hc := cert.post_on_le st t h0; dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; omega
  · have hc := cert.pre_off_le st t h1; dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; omega
  · have hc := cert.post_off_le st t h1; dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; omega

theorem canonAuGdhR_costAtS_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonAuGdhR S b w hw).σ.denote) (t : AuthQuery S) :
    (authQueryKind t = 0 →
      35 * costAtS (canonAuGdhR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      10850 * (canonAuthSplitNums S b).gdh.cOn) ∧
    (authQueryKind t = 1 →
      35 * costAtS (canonAuGdhR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      10850 * (canonAuthSplitNums S b).gdh.cOff) := by
  have hT := (a1g2H_inRange S b).handle
  let cert := a1g2KindProgH_splitCert S b
  have hmul : costAtS (canonAuGdhR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      310 * costAtS (a1g2KindProgH S b).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
    dsimp only [canonAuGdhR, Computational.Proofs.WordRAM.Compile.ReSamp.reSampR]
    rw [costAtS_reSampC]; exact canonAuSigDdhC_costAtS_le _ hT _
  exact ⟨fun h0 => by have := cert.on_le st t h0; dsimp only [canonAuthSplitNums, armSplitNumsOf1, cert] at *; omega,
    fun h1 => by have := cert.off_le st t h1; dsimp only [canonAuthSplitNums, armSplitNumsOf1, cert] at *; omega⟩

/-! ## 3. Orthogonal Leaf Parameter Bundles (`ChainHonest`, `QueryCap`, `SimHole`) -/

/-- 1-stage `chain_halts` + `honestResp` pair on a canonical transducer `R`. -/
structure Arm1ChainHonest {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (ansW : W.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer) : Prop where
  chain_halts :
    RAMHandleChainHaltsByKind wire R w RAMMacros.none 2 b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off) n nIO
      (min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2) ansW
  honestResp :
    RAMHandleChainHonestResp wire R w RAMMacros.none 2 b.q_total counts n honestIn honestW

/-- 2-stage `chain_halts` + `honestResp` pair on a canonical transducer `R`. -/
structure Arm2ChainHonest {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [∀ t : G.Domain, BitCodec (G.Range t)]
    (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop := fun _ => True) : Prop where
  chain_halts :
    RAMStage1ChainHaltsByKind wire R w RAMMacros.none 2 b.q_total b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQKind S b q_off) n nIO
      (min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2)
      pqPrimAnsBudget pqPrimAnsBudget chOK
  honestResp :
    RAMStage1ChainHonestResp wire R w RAMMacros.none 2 b.q_total b.q_total counts n
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK

/-- 1-stage `queryCaps` obligation on a canonical transducer `R`. -/
structure Arm1QueryCap {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (b : QueryBudget) (w n nIO : ℕ) (counts : Fin 2 → ℕ)
    (ansW : W.Domain → ℕ) (honestIn : In → Prop) {numClasses : ℕ} (ps : Fin numClasses → W.Domain → Bool)
    (caps : Fin numClasses → ℕ) (wire : TransducerWireSpec G W T In Unit Bool Out)
    (R : OracleRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  /-- Uncapped per-class `IsQueryBoundP` under `honestIn x` and `advOK oa` (without `advOK`,
  1 send + 8 forged recvs give `9 > N_recv_tot + 1` HMAC queries on `Auth.int`, and `q_ro = 0,
  q_roRoot = 100, q_on = 10` gives `4,000 > 1,400` DDH queries on `Auth.{sig,gdh}`). -/
  queryCaps :
    ∀ (x : In), honestIn x → (wire.cIn.encode x).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      ∀ j : Fin numClasses,
        IsQueryBoundP
          (simulateQ (MainSecurity.restrictAnsAt (spec := W) ansW)
            (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := MainSecurity.specAnsAt W ansW) (ps j) q = true)
          (caps j)

/-- 2-stage `queryCaps` obligation on a canonical transducer `R`. -/
structure Arm2QueryCap {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    (b : QueryBudget) (w n nIO : ℕ) (counts : Fin 2 → ℕ) (q_prim : ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  /-- `honestIn₁`/`honestIn₂` are deliberately omitted: `link12_haltsStepAt` and Stage-1 dummy `x₂`
  need arbitrary encoded-length-bounded inputs, and both 2-stage caps are syntactic via `clampIn2`. -/
  queryCaps :
    ∀ (x₁ : In₁) (x₂ : In₂),
      (wire.cIn₁.encode x₁).length ≤ nIO → (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      IsQueryBoundP
        (simulateQ (MainSecurity.restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ b.q_total
          R.eval2Kernel w RAMMacros.none wire mid x₂ b.q_total)
        (fun q => q.isRight = true)
        q_prim

/-- **`KeyInd` `chain_halts` + `honestResp` leaf bundle** (owned by ADV / l1b). -/
structure KeyIndChainHonestHyps (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest (sigWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).sig
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest (gdhWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).gdh
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr

/-- **`KeyInd` `queryCaps` leaf bundle** (owned by SC7p). -/
structure KeyIndQueryCapHyps (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget SigInHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).sig
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget GdhInHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).gdh
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))

/-- **`KeyInd` compiled simulation leaf bundle** (owned by l1d). -/
structure KeyIndSimHoleHyps (S : Setup) where
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimH S b w keyIndAnsCap (by have := hs.1.1; omega)
      (canonKeyIndHeadlineReds S b w n) A

/-- Per-arm wrapper types keeping `AuthChainHonestHyps` & `AuthQueryCapHyps` O(1) in `whnf`. -/
structure AuthSigCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest (sigWire (authGame S)) (canonAuthHeadlineReds S b w n).sig

structure AuthGdhCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest (gdhWire (authGame S)) (canonAuthHeadlineReds S b w n).gdh

structure AuthShcrCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr

structure AuthCkCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqPrimAnsBudget
      CkInHonest PrimAnsHonest (ckWire (authGame S)) (canonAuthHeadlineReds S b w n).ck

structure AuthMkCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest MkAnsHonest (mkWire (authGame S)) (canonAuthHeadlineReds S b w n).msgk

structure AuthCpaCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) UnitInHonest
      CpaIn₂Honest (cpaWire (authGame S)) (canonAuthHeadlineReds S b w n).cpa (cpaChOK n)

structure AuthIntCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest IntAnsHonest (intWire (authGame S)) (canonAuthHeadlineReds S b w n).int

/-- **`Auth` `chain_halts` + `honestResp` leaf bundle** (owned by l1b). -/
structure AuthChainHonestHyps (S : Setup) : Prop where
  sig : AuthSigCH S
  gdh : AuthGdhCH S
  shcr : AuthShcrCH S
  ck : AuthCkCH S
  msgk : AuthMkCH S
  cpa : AuthCpaCH S
  int : AuthIntCH S

structure AuthSigQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget SigInHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S)) (canonAuthHeadlineReds S b w n).sig
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthGdhQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget GdhInHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (canonAuthHeadlineReds S b w n).gdh
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthShcrQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2QueryCap b w n (authNIO n) (authKindCounts b) (primQueryBudget S b)
      (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthCkQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqPrimAnsBudget CkInHonest primChalPreds
      ![primQueryBudget S b] (ckWire (authGame S)) (canonAuthHeadlineReds S b w n).ck
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthMkQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget UnitInHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S))
      (canonAuthHeadlineReds S b w n).msgk
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthCpaQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2QueryCap b w n (authNIO n) (authKindCounts b) (primQueryBudget S b)
      (cpaWire (authGame S)) (canonAuthHeadlineReds S b w n).cpa
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthIntQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget UnitInHonest intChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S))
      (canonAuthHeadlineReds S b w n).int
      (UnboundedAssembly.AuthAdvOK S b)

/-- **`Auth` `queryCaps` leaf bundle** (owned by SC7p). -/
structure AuthQueryCapHyps (S : Setup) : Prop where
  sig : AuthSigQC S
  gdh : AuthGdhQC S
  shcr : AuthShcrQC S
  ck : AuthCkQC S
  msgk : AuthMkQC S
  cpa : AuthCpaQC S
  int : AuthIntQC S

/-- **`Auth` kernel simulation leaf bundle** (owned by l1d; Constructible via `.ofPqMFHoles`). -/
structure AuthSimHoleHyps (S : Setup) where
  kernel_sim : ∀ b w n (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueriesFit n A.1.run →
    AuthCanonKernelSimG S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17) (by have := hs.1.1; omega)
      (canonAuthHeadlineReds S b w n) A

/-- Assembles `KeyIndCanonExecHyps S` from `(KeyIndChainHonestHyps, KeyIndQueryCapHyps, KeyIndSimHoleHyps)`
and unconditional `canonKeyIndSplitOK`. -/
def keyIndCanonExecHyps_of_leaves {S : Setup}
    (hCH : KeyIndChainHonestHyps S) (hQC : KeyIndQueryCapHyps S) (hSim : KeyIndSimHoleHyps S) :
    KeyIndCanonExecHyps S where
  splits := canonKeyIndSplitNums S
  splits_ok := canonKeyIndSplitOK S
  sig_exec b w n hs hb :=
    ⟨(hCH.sig b w n hs hb).chain_halts, (hCH.sig b w n hs hb).honestResp,
      (hQC.sig b w n hs hb).queryCaps⟩
  gdh_exec b w n hs hb :=
    ⟨(hCH.gdh b w n hs hb).chain_halts, (hCH.gdh b w n hs hb).honestResp,
      (hQC.gdh b w n hs hb).queryCaps⟩
  shcr_exec b w n hs hb :=
    ⟨(hCH.shcr b w n hs hb).chain_halts, (hCH.shcr b w n hs hb).honestResp,
      (hQC.shcr b w n hs hb).queryCaps⟩
  kernel_sim := hSim.kernel_sim

/-- Assembles `AuthCanonExecHyps S` from `(AuthChainHonestHyps, AuthQueryCapHyps, AuthSimHoleHyps)`
and unconditional `canonAuthSplitOK`. -/
def authCanonExecHyps_of_leaves {S : Setup}
    (hCH : AuthChainHonestHyps S) (hQC : AuthQueryCapHyps S) (hSim : AuthSimHoleHyps S) :
    AuthCanonExecHyps S where
  splits := canonAuthSplitNums S
  splits_ok := canonAuthSplitOK S
  sig_exec := ⟨fun b w n hs =>
    ⟨(hCH.sig.ok b w n hs).chain_halts, (hCH.sig.ok b w n hs).honestResp,
      (hQC.sig.ok b w n hs).queryCaps⟩⟩
  gdh_exec := ⟨fun b w n hs =>
    ⟨(hCH.gdh.ok b w n hs).chain_halts, (hCH.gdh.ok b w n hs).honestResp,
      (hQC.gdh.ok b w n hs).queryCaps⟩⟩
  shcr_exec := ⟨fun b w n hs =>
    ⟨(hCH.shcr.ok b w n hs).chain_halts, (hCH.shcr.ok b w n hs).honestResp,
      (hQC.shcr.ok b w n hs).queryCaps⟩⟩
  ck_exec := ⟨fun b w n hs =>
    ⟨(hCH.ck.ok b w n hs).chain_halts, (hCH.ck.ok b w n hs).honestResp,
      (hQC.ck.ok b w n hs).queryCaps⟩⟩
  mk_exec := ⟨fun b w n hs =>
    ⟨(hCH.msgk.ok b w n hs).chain_halts, (hCH.msgk.ok b w n hs).honestResp,
      (hQC.msgk.ok b w n hs).queryCaps⟩⟩
  cpa_exec := ⟨fun b w n hs =>
    ⟨(hCH.cpa.ok b w n hs).chain_halts, (hCH.cpa.ok b w n hs).honestResp,
      (hQC.cpa.ok b w n hs).queryCaps⟩⟩
  int_exec := ⟨fun b w n hs =>
    ⟨(hCH.int.ok b w n hs).chain_halts, (hCH.int.ok b w n hs).honestResp,
      (hQC.int.ok b w n hs).queryCaps⟩⟩
  sim_holes := ⟨hSim.kernel_sim⟩

/-! ## 4. Fully Wired Lemma 1 Word-RAM Headlines (`PqxdhLinksClosed` + `PqCanonSplitCosts` Closed) -/

/-- **Lemma 1a (`KeyInd` Word-RAM Security) at `D_red = 2 ^ 35`**, with `PqxdhLinksClosed`
and `PqCanonSplitCosts` wired in unconditionally. -/
theorem pqxdhKeyIndAbstractδAt_35_of_leaves {S : Setup}
    (hCH : KeyIndChainHonestHyps S) (hQC : KeyIndQueryCapHyps S) (hSim : KeyIndSimHoleHyps S) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_canonPhaseHyps
    (keyIndCanonExecHyps_of_leaves hCH hQC hSim).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))

/-- Legacy Lemma 1a (`KeyInd` Word-RAM Security) at `2 ^ 35`. -/
theorem pqxdhKeyIndAbstractδ_of_leaves {S : Setup}
    (hCH : KeyIndChainHonestHyps S) (hQC : KeyIndQueryCapHyps S) (hSim : KeyIndSimHoleHyps S) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδ_of_canonPhaseHyps
    (keyIndCanonExecHyps_of_leaves hCH hQC hSim).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))

/-- **Lemma 1b (`Auth` Word-RAM Security) at `D_red = 2 ^ 38`**, with `PqxdhLinksClosed`
and `PqCanonSplitCosts` wired in unconditionally. -/
theorem pqxdhAuth1KeyAbstractδAt_38_of_leaves {S : Setup}
    (hCH : AuthChainHonestHyps S) (hQC : AuthQueryCapHyps S) (hSim : AuthSimHoleHyps S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_38_of_canonPhaseHyps
    (authCanonExecHyps_of_leaves hCH hQC hSim).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- Legacy Lemma 1b (`Auth` Word-RAM Security) at `2 ^ 38`. -/
theorem pqxdhAuth1KeyAbstractδ_of_leaves {S : Setup}
    (hCH : AuthChainHonestHyps S) (hQC : AuthQueryCapHyps S) (hSim : AuthSimHoleHyps S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδ_of_canonPhaseHyps
    (authCanonExecHyps_of_leaves hCH hQC hSim).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- **Combined Lemma 1 Word-RAM Security (`PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S`)**. -/
theorem pqxdhAbstractδAt_35_38_of_leaves {S : Setup}
    (hCHKi : KeyIndChainHonestHyps S) (hQCKi : KeyIndQueryCapHyps S) (hSimKi : KeyIndSimHoleHyps S)
    (hCHAu : AuthChainHonestHyps S) (hQCAu : AuthQueryCapHyps S) (hSimAu : AuthSimHoleHyps S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHyps
    (keyIndCanonExecHyps_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHyps_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- Legacy combined Lemma 1 Word-RAM Security at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhAbstractδ_of_leaves {S : Setup}
    (hCHKi : KeyIndChainHonestHyps S) (hQCKi : KeyIndQueryCapHyps S) (hSimKi : KeyIndSimHoleHyps S)
    (hCHAu : AuthChainHonestHyps S) (hQCAu : AuthQueryCapHyps S) (hSimAu : AuthSimHoleHyps S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδ_of_canonPhaseHyps
    (keyIndCanonExecHyps_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHyps_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- **Top-level Lemma 1 Word-RAM Headline (`PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`)**. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_leaves
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHyps S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHyps S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHyps S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHyps S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHyps S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHyps S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHyps
    (fun S => (keyIndCanonExecHyps_of_leaves (hCHKi S) (hQCKi S) (hSimKi S)).toPhaseHyps)
    (fun S => keyIndTransducerLinks_at S (by decide))
    (fun S => (authCanonExecHyps_of_leaves (hCHAu S) (hQCAu S) (hSimAu S)).toPhaseHyps)
    (fun S => authTransducerLinks_at S (by decide))

/-- Legacy top-level Lemma 1 Word-RAM Headline at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_leaves
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHyps S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHyps S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHyps S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHyps S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHyps S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHyps S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHyps
    (fun S => (keyIndCanonExecHyps_of_leaves (hCHKi S) (hQCKi S) (hSimKi S)).toPhaseHyps)
    (fun S => keyIndTransducerLinks_at S (by decide))
    (fun S => (authCanonExecHyps_of_leaves (hCHAu S) (hQCAu S) (hSimAu S)).toPhaseHyps)
    (fun S => authTransducerLinks_at S (by decide))

/-! ## 5. Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130 + 2 ^ 18`) Witnesses -/

/-- **Regime A (`w = 64, n = 2 ^ 20`)** word-window & native cap/fuel `Fits 64` witness
(including `gdhXF = 10^9 + 5·10^8·mOn(mOn+1) + 5·10^7·mOff` up to `mOn = 2 ^ 16, mOff = 2 ^ 20`). -/
example : RAMWordWindow 64 ∧ Fits 64 keyIndAnsCap ∧ Fits 64 authAnsCap ∧
    Fits 64 (authNIO (2 ^ 20)) ∧ Fits 64 (26 * (authNIO (2 ^ 20) + 1) + 3400000000) ∧
    Fits 64 (1000000000 + 500000000 * (2 ^ 16 * (2 ^ 16 + 1)) + 50000000 * 2 ^ 20) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

/-- **Regime B (`w = 192, n = 2 ^ 130 + 2 ^ 18`)** word-window & native cap/fuel `Fits 192` witness
(including `gdhXF = 10^9 + 5·10^8·mOn(mOn+1) + 5·10^7·mOff` up to `mOn = 2 ^ 64, mOff = 2 ^ 128`). -/
example : RAMWordWindow 192 ∧ Fits 192 keyIndAnsCap ∧ Fits 192 authAnsCap ∧
    Fits 192 (authNIO (2 ^ 130 + 2 ^ 18)) ∧
    Fits 192 (26 * (authNIO (2 ^ 130 + 2 ^ 18) + 1) + 3400000000) ∧
    Fits 192 (1000000000 + 500000000 * (2 ^ 64 * (2 ^ 64 + 1)) + 50000000 * 2 ^ 128) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

section B5KeyIndRegimeWitnesses

open scoped ENNReal
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoVerification.E2E (modelPrims realUnreachedPrims)
open CryptoVerification.SignalSession (realPEParams)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open _root_.SignalPqxdh (Bytes CryptoWellFormedPrimitivesδ HasQueryBound PrimBaseSpec Primitives
  SetupFits32 isDdhChalQuery isSigChalQuery sampleKemKeyGen sigAndDdhSpec)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (fgKeyInd1KeyGapDhKindAtomicProg pqxdhKeyInd1KeyKindCostedSims sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine
  (CoinDropRel)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
  (sigKeyInd1KeyKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
  (fgKeyInd1KeyGapDhKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
  (fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap fgKeyInd1KeyGapDhKindAtomicProgH_sigCap
   sigKeyInd1KeyKindAtomicProgH_ddhCap sigKeyInd1KeyKindAtomicProgH_sigCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (KeyIndAdvLinkSpqr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAdvLinkSpqr_of_canonKernelSimH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (clampBudget keyIndAdvLinkSpqr_of_pqMFHoles
  keyIndBudgetClamped_clampBudget)

attribute [local irreducible] kyber1024KemKeyGen

/-- **B5-Guarded `KeyInd.{sig,gdh}` Real-Hook Regime A (`w = 64, n = 2 ^ 20, q ≤ 2 ^ 24`) Witness:**
instantiates `P := modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams` via
`cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen kyber1024_kem_delta_correct_proof.1 hKemColl`
and the real B5-guarded `sig` and `gdh` hooks (`sigKeyInd1KeyKindAtomicProgH_elim`,
`fgKeyInd1KeyGapDhKindAtomicProgH_elim`, `sigKeyInd1KeyKindAtomicProgH_{sigCap,ddhCap}`,
`fgKeyInd1KeyGapDhKindAtomicProgH_{ddhCap,sigCap}`, `keyIndAdvLinkSpqr_of_pqMFHoles`,
`keyIndAdvLinkSpqr_of_canonKernelSimH`, `canonKeyIndSplitOK`, `canonKiSigR_costAtS_le`, and
`canonKiGdhR_costAtS_le`) at `(w := 64, n := 2 ^ 20)` on concrete `S₀ := ⟨2, 2, 2, 4, 4, 4⟩`,
`b₀ := ⟨2 ^ 24, 0, 2 ^ 24, 2 ^ 24⟩` (`b₀.q_total ≤ 2 ^ 24`), concrete `pk := P.sigPkGen (List.replicate 32 1)`,
`U := P.x25519Base (List.replicate 32 2)`, `V := P.x25519Base (List.replicate 32 3)`, and universally
across all `SetupFits32 S`, `b.q_total ≤ 2 ^ 24`, and `A : BoundedAdv (KeyIndAdversary S) b`. -/
theorem b5KeyIndRegimeAWitness_realHooks
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← sampleKemKeyGen (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255) :
    let P : Primitives := modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams
    let S₀ : Setup := ⟨2, 2, 2, 4, 4, 4⟩
    let b₀ : QueryBudget := ⟨2 ^ 24, 0, 2 ^ 24, 2 ^ 24⟩
    let A₀ : BoundedAdv (KeyIndAdversary S₀) b₀ :=
      ⟨⟨pure false⟩, by simp [HasQueryBound.QueryBounded]⟩
    let pk₀ : Bytes := P.sigPkGen (List.replicate 32 1)
    let U₀ : Bytes := P.x25519Base (List.replicate 32 2)
    let V₀ : Bytes := P.x25519Base (List.replicate 32 3)
    CryptoWellFormedPrimitivesδ P ∧
    RAMWordWindow 64 ∧ SetupFits32 S₀ ∧ b₀.q_total ≤ 2 ^ 24 ∧
    KeyIndBudgetClamped (clampBudget b₀) ∧ Fits 64 (keyIndNIO (2 ^ 20)) ∧
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKeyInd1KeyKindAtomicProgH S₀ b₀).eval (fun _ => A₀.1.run) pk₀))
      (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKeyInd1KeyKindAtomicProg S₀ b₀).eval (fun _ => A₀.1.run) pk₀)) ∧
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((fgKeyInd1KeyGapDhKindAtomicProgH S₀ b₀).eval (fun _ => A₀.1.run) (U₀, V₀)))
      (simulateQ (primElimL sigAndDdhSpec P)
        ((fgKeyInd1KeyGapDhKindAtomicProg S₀ b₀).eval (fun _ => A₀.1.run) (U₀, V₀))) ∧
    ∀ (S : Setup), SetupFits32 S →
    ∀ (b : QueryBudget), b.q_total ≤ 2 ^ 24 →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      (let pk : Bytes := P.sigPkGen (List.replicate 32 1)
       CoinDropRel
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProg S b).eval (fun _ => A.1.run) pk)) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
         (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
         (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b)) ∧
      (let U : Bytes := P.x25519Base (List.replicate 32 2)
       let V : Bytes := P.x25519Base (List.replicate 32 3)
       CoinDropRel
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProg S b).eval (fun _ => A.1.run) (U, V))) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
         (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
         (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv)) ∧
      KeyIndSplitOK S b (canonKeyIndSplitNums S b) ∧
      (∀ st t,
        ((keyIndQueryKind t = 0 →
            35 * costAtS (canonKiSigR S b 64 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).sig.cOn) ∧
          (keyIndQueryKind t = 1 →
            35 * costAtS (canonKiSigR S b 64 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).sig.cOff))) ∧
      (∀ st t,
        ((keyIndQueryKind t = 0 →
            35 * costAtS (canonKiGdhR S b 64 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).gdh.cOn) ∧
          (keyIndQueryKind t = 1 →
            35 * costAtS (canonKiGdhR S b 64 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).gdh.cOff))) ∧
      (CanonKeyIndKernelSimH S b 64 keyIndAnsCap (by decide)
          (canonKeyIndHeadlineReds S b 64 (2 ^ 20)) A →
        KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b 64
          (canonKeyIndHeadlineReds S b 64 (2 ^ 20)) A) ∧
      (KeyIndCompileSimHolesPqMF S b (by decide : 64 ≤ 64) (2 ^ 20)
          (canonKeyIndHeadlineFuels S b (2 ^ 20)) A →
        KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b 64
          (canonKeyIndHeadlineReds S b 64 (2 ^ 20)) A) := by
  dsimp only
  set P : Primitives := modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams
  have hP : CryptoWellFormedPrimitivesδ P :=
    cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen
      kyber1024_kem_delta_correct_proof.1 hKemColl
  have hpk₀ : ∃ sk, P.sigPkGen (List.replicate 32 1) = P.x25519Base sk :=
    ⟨List.replicate 32 1, congrFun hP.sigPkGen_eq_x25519Base (List.replicate 32 1)⟩
  have hUV₀ :
      (∃ u, P.x25519Base (List.replicate 32 2) = P.x25519Base u) ∧
        (∃ v, P.x25519Base (List.replicate 32 3) = P.x25519Base v) :=
    ⟨⟨List.replicate 32 2, rfl⟩, ⟨List.replicate 32 3, rfl⟩⟩
  refine ⟨hP, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, keyIndBudgetClamped_clampBudget _, by decide,
    sigKeyInd1KeyKindAtomicProgH_elim P _ _ hP _ _ hpk₀,
    fgKeyInd1KeyGapDhKindAtomicProgH_elim P _ _ hP _ _ hUV₀,
    fun S _ b _ A => ⟨?_, ?_, canonKeyIndSplitOK S b,
      canonKiSigR_costAtS_le S b 64 (by decide),
      canonKiGdhR_costAtS_le S b 64 (by decide), ?_, ?_⟩⟩
  · exact
      ⟨sigKeyInd1KeyKindAtomicProgH_elim P S b hP (fun _ => A.1.run) _ hpk₀,
       sigKeyInd1KeyKindAtomicProgH_sigCap P S b A hP _ hpk₀,
       sigKeyInd1KeyKindAtomicProgH_ddhCap P S b A hP _ hpk₀⟩
  · exact
      ⟨fgKeyInd1KeyGapDhKindAtomicProgH_elim P S b hP (fun _ => A.1.run) _ hUV₀,
       fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap P S b A hP _ _ hUV₀,
       fgKeyInd1KeyGapDhKindAtomicProgH_sigCap P S b A hP _ _ hUV₀⟩
  · exact keyIndAdvLinkSpqr_of_canonKernelSimH ⟨by decide, by decide⟩
  · intro hHoles
    rw [canonKeyIndHeadlineReds_of_ge64 S b (by decide : 64 ≤ 64) (2 ^ 20)]
    exact keyIndAdvLinkSpqr_of_pqMFHoles ⟨by decide, by decide⟩ hHoles

example := @b5KeyIndRegimeAWitness_realHooks

/-- **B5-Guarded `KeyInd.{sig,gdh}` Exact Regime B (`w = 192, n = 2 ^ 130`) Real-Hook Witness:**
instantiates `P := modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams` via
`cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen kyber1024_kem_delta_correct_proof.1 hKemColl`
and the real B5-guarded `sig` and `gdh` hooks directly at `(w := 192, n := 2 ^ 130)` on concrete
`S₀ := ⟨2, 2, 2, 4, 4, 4⟩` (and `S₁ := ⟨2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32⟩`),
`b₁ := ⟨2 ^ 40, 2 ^ 40, 2 ^ 41, 2 ^ 64⟩`, concrete `pk := P.sigPkGen (List.replicate 32 1)`,
`U := P.x25519Base (List.replicate 32 2)`, `V := P.x25519Base (List.replicate 32 3)`, with
**NO `n ≤ ramWireMax` and NO `UnboundedSide` dependence**. -/
theorem b5KeyIndRegimeBWitness_realHooks
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← sampleKemKeyGen (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255) :
    let P : Primitives := modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams
    let S₀ : Setup := ⟨2, 2, 2, 4, 4, 4⟩
    let S₁ : Setup := ⟨2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32⟩
    let b₁ : QueryBudget := ⟨2 ^ 40, 2 ^ 40, 2 ^ 41, 2 ^ 64⟩
    let A₁ : BoundedAdv (KeyIndAdversary S₀) b₁ :=
      ⟨⟨pure false⟩, by simp [HasQueryBound.QueryBounded]⟩
    let pk₀ : Bytes := P.sigPkGen (List.replicate 32 1)
    let U₀ : Bytes := P.x25519Base (List.replicate 32 2)
    let V₀ : Bytes := P.x25519Base (List.replicate 32 3)
    CryptoWellFormedPrimitivesδ P ∧
    RAMWordWindow 192 ∧ SetupFits32 S₀ ∧ SetupFits32 S₁ ∧
    KeyIndBudgetClamped (clampBudget b₁) ∧ Fits 192 (keyIndNIO (2 ^ 130)) ∧
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKeyInd1KeyKindAtomicProgH S₀ b₁).eval (fun _ => A₁.1.run) pk₀))
      (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKeyInd1KeyKindAtomicProg S₀ b₁).eval (fun _ => A₁.1.run) pk₀)) ∧
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((fgKeyInd1KeyGapDhKindAtomicProgH S₀ b₁).eval (fun _ => A₁.1.run) (U₀, V₀)))
      (simulateQ (primElimL sigAndDdhSpec P)
        ((fgKeyInd1KeyGapDhKindAtomicProg S₀ b₁).eval (fun _ => A₁.1.run) (U₀, V₀))) ∧
    ∀ (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      (let pk : Bytes := P.sigPkGen (List.replicate 32 1)
       CoinDropRel
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProg S b).eval (fun _ => A.1.run) pk)) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
         (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
         (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b)) ∧
      (let U : Bytes := P.x25519Base (List.replicate 32 2)
       let V : Bytes := P.x25519Base (List.replicate 32 3)
       CoinDropRel
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProg S b).eval (fun _ => A.1.run) (U, V))) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
         (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) ∧
       IsQueryBoundP
         (simulateQ (primElimL sigAndDdhSpec P)
           ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
         (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv)) ∧
      KeyIndSplitOK S b (canonKeyIndSplitNums S b) ∧
      (∀ st t,
        ((keyIndQueryKind t = 0 →
            35 * costAtS (canonKiSigR S b 192 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).sig.cOn) ∧
          (keyIndQueryKind t = 1 →
            35 * costAtS (canonKiSigR S b 192 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).sig.cOff))) ∧
      (∀ st t,
        ((keyIndQueryKind t = 0 →
            35 * costAtS (canonKiGdhR S b 192 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).gdh.cOn) ∧
          (keyIndQueryKind t = 1 →
            35 * costAtS (canonKiGdhR S b 192 (by decide)).handle
              (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
            1925 * (canonKeyIndSplitNums S b).gdh.cOff))) ∧
      (CanonKeyIndKernelSimH S b 192 keyIndAnsCap (by decide)
          (canonKeyIndHeadlineReds S b 192 (2 ^ 130)) A →
        KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b 192
          (canonKeyIndHeadlineReds S b 192 (2 ^ 130)) A) ∧
      (KeyIndCompileSimHolesPqMF S b (by decide : 64 ≤ 192) (2 ^ 130)
          (canonKeyIndHeadlineFuels S b (2 ^ 130)) A →
        KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b 192
          (canonKeyIndHeadlineReds S b 192 (2 ^ 130)) A) := by
  dsimp only
  set P : Primitives := modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams
  have hP : CryptoWellFormedPrimitivesδ P :=
    cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen
      kyber1024_kem_delta_correct_proof.1 hKemColl
  have hpk₀ : ∃ sk, P.sigPkGen (List.replicate 32 1) = P.x25519Base sk :=
    ⟨List.replicate 32 1, congrFun hP.sigPkGen_eq_x25519Base (List.replicate 32 1)⟩
  have hUV₀ :
      (∃ u, P.x25519Base (List.replicate 32 2) = P.x25519Base u) ∧
        (∃ v, P.x25519Base (List.replicate 32 3) = P.x25519Base v) :=
    ⟨⟨List.replicate 32 2, rfl⟩, ⟨List.replicate 32 3, rfl⟩⟩
  refine ⟨hP, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    keyIndBudgetClamped_clampBudget _, by decide,
    sigKeyInd1KeyKindAtomicProgH_elim P _ _ hP _ _ hpk₀,
    fgKeyInd1KeyGapDhKindAtomicProgH_elim P _ _ hP _ _ hUV₀,
    fun S b A => ⟨?_, ?_, canonKeyIndSplitOK S b,
      canonKiSigR_costAtS_le S b 192 (by decide),
      canonKiGdhR_costAtS_le S b 192 (by decide), ?_, ?_⟩⟩
  · exact
      ⟨sigKeyInd1KeyKindAtomicProgH_elim P S b hP (fun _ => A.1.run) _ hpk₀,
       sigKeyInd1KeyKindAtomicProgH_sigCap P S b A hP _ hpk₀,
       sigKeyInd1KeyKindAtomicProgH_ddhCap P S b A hP _ hpk₀⟩
  · exact
      ⟨fgKeyInd1KeyGapDhKindAtomicProgH_elim P S b hP (fun _ => A.1.run) _ hUV₀,
       fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap P S b A hP _ _ hUV₀,
       fgKeyInd1KeyGapDhKindAtomicProgH_sigCap P S b A hP _ _ hUV₀⟩
  · exact keyIndAdvLinkSpqr_of_canonKernelSimH ⟨by decide, by decide⟩
  · intro hHoles
    rw [canonKeyIndHeadlineReds_of_ge64 S b (by decide : 64 ≤ 192) (2 ^ 130)]
    exact keyIndAdvLinkSpqr_of_pqMFHoles ⟨by decide, by decide⟩ hHoles

example := @b5KeyIndRegimeBWitness_realHooks

end B5KeyIndRegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
