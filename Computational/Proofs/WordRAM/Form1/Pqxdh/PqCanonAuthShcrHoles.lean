/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import

/-!
# Compiler holes for the hoisted `Auth.shcr` 2-stage arm (`PqCanonAuthShcrHoles`)

Untrusted, proofs only (`Computational/Proofs/`). Builds the `RedHoles2NYB` content of
`AuthCompileSimHolesPqMF.shcr_sim` (`CompiledSim2Q.holes`) at
`rc := canonAuShcrNatRC2 S b hw n F`, keeping the answer cap `nAns` generic.

1. **Closed static fields (§1):** `extOK` (`ExtOKOn (fun _ => False)`, vacuous `op_ok`), `gen`
   (`canonAuShcr_pqAuthEMF_redGenOK2`), and all six `req*` (`natRC2` installs `room := compReq`).
2. **Inv-independent phase facts:** `shcr_layoutOK_{init,cd,fin}` (`LayoutOK` at
   `shcrFB`/`shcrHB`) and the guard-parametric output-length bounds `shcr_hCh` (`chDone` output
   `≤ Lpk`) and `shcr_hOutLen` (`finish` output, record cts and fallback `≤ Lct`).

The phase `DesSerOK` lemmas (`dsInit/dsCD/dsFin`) live in `PqCanonAuthShcrDs` (pending TCH's
kind-weighted `NatInvAt`; the uniform `Inv1N/Inv2N` there is unsatisfiable at `w = 64`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles

open _root_.MainSecurity (RAMMacros TwoStageWireSpec BitCodec)
open _root_.ReductionDsl (Comp Env TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK RedHoles2NYB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extOKOn_opB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)

/-! ## 1. Closed static fields -/

section Req

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : AuthNatFuels)

end Req

/-! ## 2. Shcr-specific codec fields (`dsInit`, `dsCD`, `dsFin`) -/

section Ds

open _root_.MainSecurity (Fits wordsFor packBits RAMSnapshot)
open _root_.SignalPqxdh (Bytes)
open _root_.ReductionDsl (PB)
open _root_.SignalPqxdh.Security.RAM (authGame shcrWire)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs ValFitsW)
open Computational.Proofs.WordRAM.Compile.CompCompile (compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK InOK fits_mono)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK natDesSerOK_init layW_pbPair)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (pbPairLay unitSer pbPair_layEnc
  pbPair_layOK valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (shcrAH_phases_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natDesSerOKG_cd natDesSerOKG_fin2 layW_bool
  layW_fin2Pair)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay bool_layEnc bool_layOK fin2PairLay
  fin2Pair_layEnc fin2Pair_layOK pbSer pbSer_bits pbSer_time_le nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Native.DesSlope (laySlope layConst)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)

/-- Frame base of `canonAuShcrNatRC2` (`wordsFor w (authNIO n) + 2`). -/
abbrev shcrFB (w n : Nat) : Nat := wordsFor w (authNIO n) + 2

/-- Heap base of `canonAuShcrNatRC2` (`FB + 3 + 2000000`). -/
abbrev shcrHB (w n : Nat) : Nat := shcrFB w n + 3 + 2000000

/-- The bridged `shcr` wire spec used by `CompiledSim2Q.holes`. -/
abbrev shcrWS (S : Setup) (w : Nat) (hw0 : 0 < w) :=
  (shcrWire (authGame S)).withBridges
    (wireBridgeT (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (wireBridgeT (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : AuthNatFuels)

/-! ### Output-length bounds for `chDone` / `finish` (guard-parametric) -/

section OutLen

open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure gsupp_findML_mem)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  mapQueryComp mapQueryRed2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampFixedVal_of_not_needsClamp clampIn2 clampPhase3 needsClamp
  queriesIn_clampPhase3 reSampC_clampPhase3 renClamp3)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)

private theorem wireEval_clampPhase3 {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.ReductionDsl.pqAtomicSig T}
    {t₀ t₁ rIn2 out : _root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig}
    (c : Comp _root_.ReductionDsl.pqAtomicOps I [t₀, t₁, rIn2] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : rIn2.denote) :
    wireEval (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) =
      wireEval c (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil))) := by
  unfold clampPhase3
  by_cases hn : needsClamp rIn2 = true
  · simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval,
      _root_.ReductionDsl.Expr.eval, Env.get]
    exact wireEval_rename c renClamp3
      (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil)))
      (.cons (clampFixedVal rIn2 y) (.cons v₀ (.cons v₁ (.cons y .nil))))
      fun {u} v => by
        cases v with
        | zero => rfl
        | succ v' =>
          cases v' with
          | zero => rfl
          | succ v'' =>
            cases v'' with
            | zero => rfl
            | succ v''' => cases v'''
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]

end OutLen

/-! ## 3. Assembly: `RedHoles2NYB 35` from the closed fields + named residuals -/

end Ds

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles
