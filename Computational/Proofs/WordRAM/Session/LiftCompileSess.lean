/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.WireBijIso  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import

/-!
# Lift-and-compile with the full `sessTbl` onto the Session option-C wire (SC2)

Untrusted, proofs only. The Session standard lift: a DSL reduction `R` over `I : Iface (atomicSig ℓ
Pt) (unifSpec + W)` is lifted with the full session table `sessTblL` and the `samplePt` rest query
(`sessIface`, SC7′ `OpQuerySessBij`), compiled with `compileRedB`/`compileRed2B` against the
**pull-back codecs** of `sessWireBij hI`, and transported along `WireIso.ofBij (sessWireBij hI)`
onto the trusted `advWire`/`advWire2` of `Specifications/Session/HeadlineRAM.lean`.

The compile-wire codec instances are taken as instance arguments `iD`/`iP` with equations
`hiD : iD = (sessWireBij … hI).domCodec`, `hiP : iP = (sessWireBij … hI).pairCodec`.

* `sess_bridgeCompat`: `BridgeCompatJ (WireIso.ofBij (sessWireBij hI)) (unifBridge _)`, from
  `I`'s coins being forwarded verbatim (`hIU`).
* `runAdv_sessCompileB`: `runAdv P W g dIn dA w qF qOut c (compiled lift) Adv x = R.eval Adv x`.
* `advRedOK_sessCompileB`: `AdvRedOK` of the compiled lift.
* `advRed2OK_sessCompile2B`: `AdvRed2OK` (two-stage bounded-ness and the 1x total time cap).
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec LawfulBitCodec CanonBitCodec RAMMacros RAMSnapshot
  RAMHandleChainHaltsWithin GameWireCodec TargetWireBridge RAMStage1ChainHaltsWithin)
open MainSecurity.RAMBound (ramBudget ramTime ramBudget2 unifBridge)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction
  atomicSig atomicSessionOps)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed withOpQ liftRed liftRed2 AnsOK WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL sessIface sampRest noStbl
  sessWireBij)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed liftRestRed2
 liftRest_capQ_eq compileJ_bounded compileRed2B_totalTime_ramTime)
open CryptoVerification.E2E.RAM (SessPrimArgs runAdv advWire advWire2 advCls advDflt AdvRedOK
  AdvRed2OK)
open SessionPrim (sessPrimSpec)

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open Matrix (vecCons vecEmpty)
open ReductionDsl (CostedReduction GameCodec Iface TwoStageCostedReduction Ty atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.LiftCompileSess

open OracleComp OracleSpec

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {C : Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

section OneStage

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

end OneStage

section TwoStage

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

end TwoStage

end Computational.Proofs.WordRAM.Session.LiftCompileSess
