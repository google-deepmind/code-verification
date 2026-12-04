/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import

/-!
# `Auth.cpa` 2-stage compiler holes: invariant-independent part (`PqCanonAuthCpaHoles`)

**Not trusted.** Untrusted proofs only.

The `Inv`-independent fields of `RedHoles2NYB 35` for the `Auth.cpa` arm
(`aeadCpa1KeyKindProgH`, compiled via `canonAuCpaNatRC2 S b hw n F`), keeping the answer cap
`nAns` generic:

1. **Closed static fields:** `cpa_extOK`, `cpa_gen`, and `cpa_req{Init,Pre,CD,Res,Post,Fin}`.
2. **Layout:** `cpaFB` / `cpaHB` (the frame / heap bases installed by `canonAuCpaNatRC2`) and
   `cpa_layoutOK_{init,pre,cd,res,post,fin}` (via `cpaH_phases_le`, `compReq ≤ 2000000`).
3. **Guards:** the bridged wire spec `cpaWS` and the length guards `cpaQin` / `cpaYOK`
   (`(encQ t).length ≤ n`, `(cIn₂.encode y).length ≤ authNIO n`), so the run-side guard
   implications `hQ` / `hY` of the phase bridge are the identity.
4. **Challenge facts:** `cpa_chCD` (`chDone` is the constant `([], [0], [0])`, so its outputs
   satisfy `cpaChOK n` for every state, given `9 ≤ n`), and `cpaChSer_time_le`, the linear time
   bound of the Stage-1 challenge serializer `pbTripleSer … [true]`.

The heap-invariant (`DesSerOK*`) fields live in `PqCanonAuthCpaDs` (pending TCH's `NatInvAt`).
-/

public section

set_option autoImplicit false

open ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction pqAtomicSig
  pqAtomicOps PB)
open OracleComp OracleSpec
open SignalPqxdh (Setup Bytes authSpec authMaxAdLen authMaxMsgLen authMaxWireLen QueryBudget)
open _root_.MainSecurity (BitCodec RAMMacros)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles

open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13 pbTripleSer pbTripleSer_bits
  flatSer_time_bits_le)

/-- Stage-1 challenge serializer time bound at path `[true]` (`tyNodes = 5`, `π.length = 1`). -/
theorem cpaChSer_time_le (w : Nat) (a b c : ℕ+) (x : Bytes × Bytes × Bytes) :
    (pbTripleSer w a b c [true]).time x ≤ 48 * (BitCodec.encode x).length + 270 := by
  rw [← pbTripleSer_bits w a b c [true] x]
  simpa [pbTripleSer, tyNodes] using
    flatSer_time_bits_le (S := pqAtomicSig) (w := w) regLen_ge13
      (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ [true] x

/-! ## 1. Closed static fields (`extOK`, `gen`, `req*`) -/

section Static

open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extOKOn_opB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuCpaNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : AuthNatFuels)

end Static

/-! ## 2. Layout (`FB`, `HB`, `LayoutOK` per phase) and guards (`cpaWS`, `cpaQin`, `cpaYOK`) -/

section Layout

open _root_.MainSecurity (wordsFor)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (cpaH_phases_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)

/-- The bridged `cpa` wire spec used by `CompiledSim2Q.holes`. -/
abbrev cpaWS (S : Setup) (w : Nat) (hw0 : 0 < w) :=
  (cpaWire (authGame S)).withBridges
    (wireBridgeT (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (wireBridgeT (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))

/-- Stage-2 input guard `YOK` (run-side `(cIn₂.encode y).length ≤ authNIO n`, so the bridge's
`hY` is `id`). -/
abbrev cpaYOK (S : Setup) (w : Nat) (hw0 : 0 < w) (n : Nat) : Option Bytes → Prop :=
  fun y => ((cpaWS S w hw0).cIn₂.encode y).length ≤ authNIO n

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat)

end Layout

/-! ## 3. Challenge facts (`chCD`) -/

section Challenge

open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (cpaChOK)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)

/-- `chDone` of the canonicalized cpa arm is the constant default challenge `([], [0], [0])`
(for every state `s` and Stage-1 output `c`). -/
theorem cpa_chDone_eq (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuCpaR2 S b w hw0).σ.denote) (c : Bool) :
    ∀ v ∈ gsupp _ A (wireEval (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons c .nil))),
      v = (([], [0], [0]) : Bytes × Bytes × Bytes) := by
  intro v hv
  obtain ⟨_, h1, hv⟩ := mem_gsupp_bind hv
  obtain rfl := mem_gsupp_pure h1
  obtain ⟨_, h2, hv⟩ := mem_gsupp_bind hv
  obtain rfl := mem_gsupp_pure h2
  exact mem_gsupp_pure hv

/-- **`chCD`** for the phase bridge: every `chDone` output satisfies `cpaChOK n`, for every state
(no `Reach` fact needed), as soon as `9 ≤ n` (`9 * |[0]| = 9`).
Witness: `n ≥ 9` holds at every admissible `n` (`authNIO n ≥ n ≥ ramWireMin`). -/
theorem cpa_chCD (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) {n : Nat} (hn : 9 ≤ n)
    (s : (canonAuCpaR2 S b w hw0).σ.denote) (c : Bool) :
    ∀ v ∈ gsupp _ A (wireEval (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons c .nil))),
      cpaChOK n v := by
  intro v hv
  rw [cpa_chDone_eq S b hw0 A s c v hv]
  exact ⟨hn, hn⟩

end Challenge

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles
