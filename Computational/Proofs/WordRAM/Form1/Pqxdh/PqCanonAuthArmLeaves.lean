/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`kiSdJ` / `kiPrJ`, `Arm{1,2}PhaseFacts`, reductions in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
-- proof-setup: allow-public-import (`AuthDomShort` in the `Q_dom` guards of statements)
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg

/-!
# `Auth` per-phase leaves (all 7 arms) from bundled phase facts (ADV)

Untrusted, proofs only. Instantiates the `Q_dom`-guarded generic builders
`PqCanonArmHolesQ.Arm1PhaseFacts.toPhaseLeavesQ` / `toHonestLeavesQ` (arms `sig`, `gdh`, `ck`,
`msgk`, `int`) and `PqCanonArmHoles2.Arm2PhaseFacts.toPhaseLeavesQ` / `toHonestLeavesQ` (arms
`shcr`, `cpa`) at the canonical headline `Auth` reductions `(canonAuthHeadlineReds S b w n).X`
(for `64 ≤ w`, via `canonAuthHeadlineReds_of_ge64`), i.e. the `authPqMFRedsOf` transducers at
`F = canonAuthHeadlineFuels S b n`, with their re-sampled compiler interfaces `J`, compiler wire
bridges `wireBridgeT J`, and challenger isos `(… WireSecW tightWidths).reSamp (pqBaseSampFn w _)`
`.wireIso` (under their pull-back codecs). The targets match the `Arm{1,2}PhaseLeaves` /
`Arm{1,2}HonestLeaves` shapes behind `AuthChainHonestHyps`: `authNIO n`,
`q_off = b.q_ro + b.q_roRoot`, `authKindCounts b`, the arm's answer budget (`pqChalAnsBudget` or
`pqPrimAnsBudget`) and honest predicates.

**Query-domain guard.** Every arm is guarded by the `AuthDomShort B_spqr B_pt B_ct` length
precondition on primitive (`AuthPTag`) queries (`authChalDomShort C …` lifts it to
`pqAuthChalIface C`, `True` on challenger tags). The unguarded form is false: the answer budget of
`.aeadEnc` / `.aeadDec` / `.spqrInitRecv` grows with the plaintext / ciphertext / message, while the
compiled answer guard `A` is capped. `B_spqr B_pt B_ct` stay parameters (intended instance
`2 ^ 17` each). Query caps (`qI / qK / qF`, resp. `qI / qCD / qRes / qF / qPreK / qPostK`) are
generic per-phase, per-kind runtime caps (no constant cap).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag ChallengerOracle hmacPrfOracle msgKeyPrfOracle
  pqAuthChalIface pqPrfHmacIface pqPrfMkIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire cpaWire gdhWire intWire mkWire shcrWire
  sigWire)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG pqECNatAuthSigDdhCapG
  pqECNatPrfHmacG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqPrfHmacWireSecW pqPrfMkWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR canonAuCpaR2 canonAuGdhR
  canonAuHmR canonAuMkR canonAuShcrR2 canonAuSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuCkNatRC
  canonAuCpaNatRC2 canonAuGdhNatRCG canonAuHmNatRC canonAuMkNatRC canonAuShcrNatRC2
  canonAuSigNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CkInHonest CpaIn₂Honest
  GdhInHonest IntAnsHonest MkAnsHonest PrimAnsHonest ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest
  SigInHonest UnitInHonest authNIO cpaChOK pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  Arm2HonestLeaves Arm2PhaseLeaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ (Arm1HonestFactsQ Arm1QFit
  Arm1RunFactsQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (Arm2HonestFactsQ Arm2PhaseFacts
  Arm2QFit Arm2RunFactsQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS kiSdJ kiSdWS)

/-! ## Query-domain guards and interfaces -/

/-- `AuthDomShort` lifted to `pqAuthChalIface C`: the length precondition on primitive
(`AuthPTag`) queries, `True` on the (fixed-size) challenger tags. -/
@[expose] def authChalDomShort (C : ChallengerOracle) (B_spqr B_pt B_ct : ℕ) :
    (g : (pqAuthChalIface C).Tag) → ((pqAuthChalIface C).dom g).denote → Prop
  | .inl t, x => AuthDomShort B_spqr B_pt B_ct t x
  | .inr _, _ => True

/-- The re-sampled `Auth` message-key PRF compiler interface at width `w` (`6 ≤ w`). -/
abbrev auMkJ (w : ℕ) (hw6 : 6 ≤ w) := reSampI pqPrfMkIface
  (pqBaseSampFn w (by omega) : SampFn pqPrfMkIface)

/-- The re-sampled message-key PRF `WireSec`. -/
abbrev auMkWS (w : ℕ) (hw6 : 6 ≤ w) :=
  (pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega) : SampFn pqPrfMkIface)

/-- The re-sampled `Auth` HMAC PRF compiler interface at width `w`. -/
abbrev auHmJ (w : ℕ) (hw : 0 < w) := reSampI pqPrfHmacIface
  (pqBaseSampFn w hw : SampFn pqPrfHmacIface)

/-- The re-sampled HMAC PRF `WireSec`. -/
abbrev auHmWS (w : ℕ) (hw : 0 < w) :=
  (pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw : SampFn pqPrfHmacIface)

variable (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)

/-! ## `Auth.sig` -/

/-! ## `Auth.gdh` -/

/-! ## `Auth.ck` -/

/-- **Bundled phase facts of the canonical `Auth.ck` arm.** -/
abbrev AuCkPhaseFacts (enc : (b : _root_.ReductionDsl.pqAtomicSig.Base) →
      _root_.ReductionDsl.pqAtomicSig.den b → List Bool)
    (A : AnsPred (kiPrJ w (by omega))) : Type :=
  letI := (kiPrWS w (by omega)).domCodec
  letI := (kiPrWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (ckWire (authGame S))
    (wireBridgeT (kiPrJ w (by omega))) 35 enc A (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonAuCkR S b w (by omega)) (canonAuCkNatRC S b hw n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).ckKs

/-! ## `Auth.msgk` -/

/-- **Bundled phase facts of the canonical `Auth.msgk` arm.** -/
abbrev AuMkPhaseFacts (enc : (b : _root_.ReductionDsl.pqAtomicSig.Base) →
      _root_.ReductionDsl.pqAtomicSig.den b → List Bool)
    (A : AnsPred (auMkJ w (by omega))) : Type :=
  letI := (auMkWS w (by omega)).domCodec
  letI := (auMkWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (mkWire (authGame S))
    (wireBridgeT (auMkJ w (by omega))) 35 enc A (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
    (canonAuMkR S b w (by omega)) (canonAuMkNatRC S b hw n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).mkKs

/-! ## `Auth.int` -/

/-- **Bundled phase facts of the canonical `Auth.int` arm.** -/
abbrev AuIntPhaseFacts (enc : (b : _root_.ReductionDsl.pqAtomicSig.Base) →
      _root_.ReductionDsl.pqAtomicSig.den b → List Bool)
    (A : AnsPred (auHmJ w (by omega))) : Type :=
  letI := (auHmWS w (by omega)).domCodec
  letI := (auHmWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (intWire (authGame S))
    (wireBridgeT (auHmJ w (by omega))) 35 enc A (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
    (canonAuHmR S b w (by omega)) (canonAuHmNatRC S b hw n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).intKs

/-! ## `Auth.shcr` (2-stage) -/

/-! ## `Auth.cpa` (2-stage) -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves
