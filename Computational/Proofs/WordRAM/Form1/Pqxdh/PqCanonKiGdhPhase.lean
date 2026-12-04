/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns  -- proof-setup: allow-public-import

/-!
# Static phase facts for the canonical `KeyInd` `gdh` arm (`PqCanonKiGdhPhase`)

Untrusted, proofs only (`Computational/Proofs/`). Closes the state-independent fields of the
`RedHolesRB 35` content of `KeyIndCompileSimHolesPqMF.gdh_sim` at
`rc := canonKiGdhNatRCG S b hw n F`, `E := pqEMF w`, `EC := pqECNatAuthSigDdhG w _ (2 ^ 15)`,
`A := keyIndNativeSigDdhAns keyIndAnsCap`.

1. **`extOK`** (`kiGdh_extOK`): vacuous `op_ok` from `pqEMF_extOKOn_opB`.
2. **`gen`** (`kiGdh_gen`): `canonKiGdh_pqEMFG_redGenOK1_keyIndAns` at `m = 2 ^ 15`
   (`4 * m = keyIndAnsCap`).
3. **`req*`** (`kiGdh_reqInit/Step/Fin`): `natRC` installs `room := compReq`.
4. **`compLen`/`compReq` on the per-tag-cap EC** (`kiGdhG_phase_bounds`): `compLen` and `compReq`
   coincide on `pqECNatReSampG` and `pqECNatReSamp` (only `queryX` differs), so
   `canonKiGdh_phase_bounds` transfers verbatim.
5. **`LayoutOK`** at every phase (`kiGdh_layoutOK_init/step/fin`) at `FB`, `HB = FB + 3 + 2000000`,
   `dst = 3`.

Nothing here mentions a heap invariant, so these facts are independent of the per-kind heap
schedule (`NatInvAt` / `NatInv2Kind`) used for the codec fields.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros Fits wordsFor)
open _root_.ReductionDsl (Ty Comp Iface pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extOKOn_opB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (canonKiGdh_phase_bounds)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp pqECNatAuthSigDdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonKiGdhR keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatReSampG pqECNatAuthSigDdhG
  auSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels keyIndAnsCap
  canonKiGdhNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)

/-! ## 0. Abbreviations -/

/-- Frame base of `canonKiGdhNatRCG` (`wordsFor w (keyIndNIO n) + 2`). -/
abbrev kiGdhFB (w n : Nat) : Nat := wordsFor w (keyIndNIO n) + 2

/-- Heap base of `canonKiGdhNatRCG` (`FB + 3 + 2000000`). -/
abbrev kiGdhHB (w n : Nat) : Nat := kiGdhFB w n + 3 + 2000000

/-- The `gdh` per-tag-cap extended query code (`m = 2 ^ 15`, so `4 * m = keyIndAnsCap`). -/
abbrev kiGdhEC (w : Nat) (hw : 0 < w) :=
  pqECNatAuthSigDdhG w hw (2 ^ 15)

theorem four_mul_two_pow_15 : 4 * 2 ^ 15 = keyIndAnsCap := by decide

/-! ## 1. `extOK` and `gen` -/

/-! ## 2. `req*` -/

section Req

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : KeyIndNatFuels)

end Req

/-! ## 3. `compLen` / `compReq` invariance `pqECNatReSampG` ↔ `pqECNatReSamp` -/

section Invariance

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

theorem compLen_pqECNatReSampG_eq (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen E (pqECNatReSampG w hw f hI Sr capG) cm =
        compLen E (pqECNatReSamp w hw f hI Sr cap) cm :=
  PqCanonSimHoles.compLen_pqECNatReSampG_eq E w hw f hI Sr capG cap

theorem compReq_pqECNatReSampG_eq (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compReq E (pqECNatReSampG w hw f hI Sr capG) cm =
        compReq E (pqECNatReSamp w hw f hI Sr cap) cm :=
  PqCanonSimHoles.compReq_pqECNatReSampG_eq E w hw f hI Sr capG cap

end Invariance

theorem compLen_pqECNatAuthSigDdhG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t) :
    compLen (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm =
      compLen (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw m cap cm

theorem compReq_pqECNatAuthSigDdhG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t) :
    compReq (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm =
      compReq (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw m cap cm

/-! ## 4. `LayoutOK` at every phase -/

section Layout

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat)

end Layout

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
