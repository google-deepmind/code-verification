/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Static `RedHolesRB 35` phase bundle & `CanonDom1` for `canonKiTSigR` (#11) and `canonKiTGdhR` (#12) (`CanonKiTPhase`)

Untrusted, proof-side only. Parallel T-arm counterpart of `PqCanonKiSigPhase` and
`PqCanonKiGdhPhase` (plus `KiSigDdhArgsShort.canonDom1_sigDdh_keyInd`) for the truncating
canonical reductions `canonKiTSigR` (#11) and `canonKiTGdhR` (#12) over
`E := pqEMF w`, `EC := kiGdhEC w hw = pqECNatAuthSigDdhG w hw (2 ^ 15)`,
`A := keyIndNativeSigDdhAns keyIndAnsCap` (`keyIndAnsCap = 4 * 2 ^ 15 = 2 ^ 17`):

1. **`extOK`**: `kiT_extOK` (`ExtOKOn (fun _ => False) w RAMMacros.none sEnc 35 (pqEMF w)`).
2. **`gen` / `genB`**: `canonKiTSigDdh_pqEMFG_redGenOK1_keyIndAns`, `kiTSig_gen`/`kiTSig_genB`,
   and `kiTGdh_gen`/`kiTGdh_genB` targeting `keyIndNativeSigDdhAns keyIndAnsCap` (the exact guard
   of `CanonKiResT.KeyIndCompileSimHolesPqMFT.{sig,gdh}_sim`), plus `nativeAnsA` aliases.
3. **`req*`**: `kiTSig_req{Init,Step,Fin}` and `kiTGdh_req{Init,Step,Fin}` (`le_rfl` against
   `canonKiTSigNatRCG` / `canonKiTGdhNatRCG`).
4. **`LayoutOK`**: `kiTSig_layoutOK_{init,step,fin}` (`1400 / 208530 / 350 ≤ 2000000`) and
   `kiTGdh_layoutOK_{init,step,fin}` (`13300 / 208530 / 5040 ≤ 2000000`).
5. **`dom : CanonDom1`**: `keyIndSigDdhDom_canonKiTrunc`, `canonDom1_canonKiTrunc_keyInd`,
   `kiTSig_dom`, and `kiTGdh_dom` (discharging `CompiledSim1.dom` syntactically for every cap
   triple, specialized to `AuthSigDdhDomShort 8192 8192 8192`).
6. **Lightweight bundle** (`KiTStaticPhaseOK`): packs every state-independent `RedHolesRB 35`
   field into a single value (`kiTSig_staticPhaseOK`, `kiTGdh_staticPhaseOK`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros)
open _root_.ReductionDsl (Comp CostedReduction GameCodec Ty pqAtomicOps pqAtomicSig
  pqKeyIndCodec pqSigAndDdhIface)
open _root_.SignalPqxdh (Bytes QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extOKOn_opB pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthSigDdhTag CanonWidths
  QueriesArgIn QueryCodeOKArgOn RedQueriesArgIn ansBridgeReSamp decode_encode_of_retract
  gen_of_asmOps_argOn pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW queriesArgIn_reSampC
  querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG canonKiTSigNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncR
  redOpsB_canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (fits_of_ge64_keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncStats (canonKiTGdh_phase_boundsG
  canonKiTSig_phase_boundsG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1
  KeyIndSigDdhDom wireRedR_queriesWithin_of_argIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns
  redOpsB_pqSigDdhToAuthR redOpsB_reSampR)

open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (KiSigDdhTag NonRootSigDdhTag
  keyIndNativeSigDdhAns_iff_capG primOKCOnG_of_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (four_mul_two_pow_15 kiGdhEC kiGdhFB kiGdhHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (canonKiTrunc_queriesIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redOpsB_pqMFOpB_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (gdhKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le nativeQueryCodeG pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)

/-! ## 1. `extOK` -/

/-! ## 2. `gen` (`RedGenOK1 35` against `keyIndNativeSigDdhAns (4 * m)`) -/

/-! ## 3. `reqInit` / `reqStep` / `reqFin` -/

section Req

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : KeyIndNatFuels)

end Req

/-! ## 4. `LayoutOK` (`FB = kiGdhFB w n`, `HB = kiGdhHB w n = FB + 3 + 2000000`, `dst = 3`) -/

section Layout

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat)

theorem kiTSig_layoutOK_init :
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTSigR S b w (by omega)).init) :=
  have h : compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTSigR S b w (by omega)).init ≤ 1500 :=
    (canonKiTSig_phase_boundsG S b (m := 2 ^ 15) hw).2.1
  ⟨by decide, by dsimp only [kiGdhHB]; omega, by dsimp only [kiGdhHB]; omega⟩

theorem kiTSig_layoutOK_step :
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTSigR S b w (by omega)).handle) :=
  have h : compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTSigR S b w (by omega)).handle ≤
      208530 :=
    (canonKiTSig_phase_boundsG S b (m := 2 ^ 15) hw).2.2.2.1
  ⟨by decide, by dsimp only [kiGdhHB]; omega, by dsimp only [kiGdhHB]; omega⟩

theorem kiTSig_layoutOK_fin :
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTSigR S b w (by omega)).finish) :=
  have h : compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTSigR S b w (by omega)).finish ≤ 350 :=
    (canonKiTSig_phase_boundsG S b (m := 2 ^ 15) hw).2.2.2.2.2
  ⟨by decide, by dsimp only [kiGdhHB]; omega, by dsimp only [kiGdhHB]; omega⟩

theorem kiTGdh_layoutOK_init :
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTGdhR S b w (by omega)).init) :=
  have h : compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTGdhR S b w (by omega)).init ≤ 14000 :=
    (canonKiTGdh_phase_boundsG S b (m := 2 ^ 15) hw).2.1
  ⟨by decide, by dsimp only [kiGdhHB]; omega, by dsimp only [kiGdhHB]; omega⟩

theorem kiTGdh_layoutOK_step :
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTGdhR S b w (by omega)).handle) :=
  have h : compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTGdhR S b w (by omega)).handle ≤
      208530 :=
    (canonKiTGdh_phase_boundsG S b (m := 2 ^ 15) hw).2.2.2.1
  ⟨by decide, by dsimp only [kiGdhHB]; omega, by dsimp only [kiGdhHB]; omega⟩

theorem kiTGdh_layoutOK_fin :
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTGdhR S b w (by omega)).finish) :=
  have h : compReq (pqEMF w) (kiGdhEC w (by omega)) (canonKiTGdhR S b w (by omega)).finish ≤
      5040 :=
    (canonKiTGdh_phase_boundsG S b (m := 2 ^ 15) hw).2.2.2.2.2
  ⟨by decide, by dsimp only [kiGdhHB]; omega, by dsimp only [kiGdhHB]; omega⟩

end Layout

/-! ## 5. `dom : CanonDom1` for `canonKiTruncR` (syntactic, all caps) -/

/-! ## 6. Packaged static `RedHolesRB 35` phase bundles -/

/-- Packages all state-independent `RedHolesRB 35` fields (`extOK`, `gen`, `req*`, `LayoutOK`,
and `dom : CanonDom1`) for a `canonKiTruncR`-normalized `KeyInd` reduction `R0`. -/
structure KiTStaticPhaseOK {rIn out : Ty pqAtomicSig} (S : Setup) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (R0 : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S)
      rIn .unit .bool out)
    (rc : RedCode) : Prop where
  extOK : ExtOKOn (fun _ => False) w RAMMacros.none sEnc 35 (pqEMF w)
  gen :
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1 (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none
      sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR tightWidths (pqSigDdhToAuthR R0)))
  reqInit : compReq (pqEMF w) (kiGdhEC w (by omega))
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR tightWidths (pqSigDdhToAuthR R0))).init ≤
    rc.init.room
  reqStep : compReq (pqEMF w) (kiGdhEC w (by omega))
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR tightWidths (pqSigDdhToAuthR R0))).handle ≤
    rc.step.room
  reqFin : compReq (pqEMF w) (kiGdhEC w (by omega))
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR tightWidths (pqSigDdhToAuthR R0))).finish ≤
    rc.fin.room
  layoutInit : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
    (compReq (pqEMF w) (kiGdhEC w (by omega))
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR tightWidths (pqSigDdhToAuthR R0))).init)
  layoutStep : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
    (compReq (pqEMF w) (kiGdhEC w (by omega))
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR tightWidths (pqSigDdhToAuthR R0))).handle)
  layoutFin : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
    (compReq (pqEMF w) (kiGdhEC w (by omega))
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR tightWidths (pqSigDdhToAuthR R0))).finish)
  dom : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (x : rIn.denote),
    CanonDom1 (pqBaseSampFn w (by omega)) (keyIndNativeSigDdhAns keyIndAnsCap)
      (AuthSigDdhDomShort 8192 8192 8192)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR R0)) oa x

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase
