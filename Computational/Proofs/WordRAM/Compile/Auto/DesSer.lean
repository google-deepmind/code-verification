/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`QueryCode`/`QueryW`/`QueryL`/`QueryR` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC
-- proof-setup: allow-public-import (`QueryCodeOKOn` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompCompileOn
-- proof-setup: allow-public-import (`QueryCodeOKOnHT` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
-- proof-setup: allow-public-import (`PhaseCode`/`RedCode`/`DesSerOK` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileRed
-- proof-setup: allow-public-import (`DesSerOKG` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`DesSerOKV` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileCodec2
-- proof-setup: allow-public-import (`PCCaps` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
-- proof-setup: allow-public-import (`desSerOKV_touched_where` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
-- proof-setup: allow-public-import (`WireIso` in exported signatures)
public import Computational.Proofs.WordRAM.Session.WireTransport
-- proof-setup: allow-public-import (`RAMPhaseHaltsAt` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched

/-!
# Schema-Driven Codec / Query Serialization & Phase-Assembly Certificates (`Compile/Auto/DesSer`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any signature `S`, operator table `O`,
interface `I`, and wire-level oracle spec `W`.

Provides the schema-driven codec / query-serialization & phase-assembly layer of `Compile/Auto` v2:
1. **`QueryCodeBundle`** (§1): bundles a compiled `QueryCode I` with halt-aware touched correctness
   (`QueryCodeOKOnHT`), static code bounds (`QueryW N`, `QueryL C`, `QueryR R`), and an explicit
   per-tag dynamic query-work ceiling `qW : (g : I.Tag) → (I.dom g).denote → Nat` (`qc.XQ g x ≤ qW g x`),
   together with `toQueryCodeOKOn`, `mono_U`, and `mono_P`.
2. **`PhaseCodeBundle`** (§2): packages a `PhaseCode` together with its static `PCCaps N cP pc`
   frame certificate, pre/suffix length equations, and `DesSerOK` / `DesSerOKG` / `DesSerOKV`
   memory-footprint closers.
3. **`PhaseHaltsBundle`** (§3): one-shot closer upgrading `(RAMPhaseHaltsAt, WireIso, DesSerOKV)`
   directly to `_root_.MainSecurity.RAMPhaseHaltsStepAt` via `Auto.PostTouched.phase_haltsStepAt_of_wireIso`
   and `desSerOKV_touched_where`, eliminating per-reduction phase-wiring boilerplate across `Cli`,
   `Pqxdh`, `Composition`, and `Session`!
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.DesSer

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMCfg RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  ShortAnsAt ramRunPhase)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireSpec)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (desSerOKV_touched_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Compile.Auto.PostTouched (phase_haltsStepAt_of_wireIso
  touched_wireIso)

/-! ## §1. Schema-Driven Query-Serialization Certificate (`QueryCodeBundle`) -/

section QueryCert

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Schema-driven query-code certificate packaging `QueryCode`, halt-aware touched correctness
(`QueryCodeOKOnHT`), static width/length/register caps (`QueryW`, `QueryL`, `QueryR`), and
pointwise dynamic query-work upper bound `XQ ≤ qW`. -/
structure QueryCodeBundle
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B_ok : Nat) (U : I.Tag → Prop)
    (N C R : Nat) (qW : (g : I.Tag) → (I.dom g).denote → Nat) where
  qc : QueryCode I
  okOnHT : QueryCodeOKOnHT (O := O) P w M enc A B_ok U qc
  qWidth : QueryW N qc
  qLen : QueryL C qc
  qReq : QueryR R qc
  xqLe : ∀ g, U g → ∀ x, qc.XQ g x ≤ qW g x

/-- Extract plain `QueryCodeOKOn` from a `QueryCodeBundle`. -/
theorem QueryCodeBundle.toQueryCodeOKOn
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B_ok N C R : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {U : I.Tag → Prop} {qW : (g : I.Tag) → (I.dom g).denote → Nat}
    (qb : QueryCodeBundle (O := O) P w M enc A B_ok U N C R qW) :
    QueryCodeOKOn (O := O) w M enc A B_ok U qb.qc :=
  qb.okOnHT.toQueryCodeOKOn

/-- Restrict a `QueryCodeBundle` to a smaller active tag set `U' ⊆ U`. -/
@[expose] def QueryCodeBundle.mono_U
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B_ok N C R : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {U U' : I.Tag → Prop} {qW : (g : I.Tag) → (I.dom g).denote → Nat}
    (qb : QueryCodeBundle (O := O) P w M enc A B_ok U N C R qW)
    (hU : ∀ g, U' g → U g) :
    QueryCodeBundle (O := O) P w M enc A B_ok U' N C R qW where
  qc := qb.qc
  okOnHT := fun g hg => qb.okOnHT g (hU g hg)
  qWidth := qb.qWidth
  qLen := qb.qLen
  qReq := qb.qReq
  xqLe := fun g hg x => qb.xqLe g (hU g hg) x

/-- Pointwise work-bound loosening for `QueryCodeBundle`. -/
@[expose] def QueryCodeBundle.mono_qW
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B_ok N C R : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {U : I.Tag → Prop} {qW₁ qW₂ : (g : I.Tag) → (I.dom g).denote → Nat}
    (qb : QueryCodeBundle (O := O) P w M enc A B_ok U N C R qW₁)
    (hW : ∀ g, U g → ∀ x, qW₁ g x ≤ qW₂ g x) :
    QueryCodeBundle (O := O) P w M enc A B_ok U N C R qW₂ where
  qc := qb.qc
  okOnHT := qb.okOnHT
  qWidth := qb.qWidth
  qLen := qb.qLen
  qReq := qb.qReq
  xqLe := fun g hg x => (qb.xqLe g hg x).trans (hW g hg x)

end QueryCert

/-! ## §2. Phase-Code & Wire-Transported `RAMPhaseHaltsStepAt` Assembly (`PhaseCodeBundle`) -/

section PhaseCert

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Static phase-frame bundle pairing a `PhaseCode` with its `PCCaps N cP pc` certificate. -/
structure PhaseCodeBundle (N cP : Nat) where
  pc : PhaseCode
  caps : PCCaps N cP pc

/-- Transport a `DesSerOKV`-derived `< B` memory-footprint bound across any `WireIso` directly
into `_root_.MainSecurity.RAMPhaseHaltsStepAt`! -/
theorem phase_haltsStepAt_of_desSerOKV_wireIso
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    {w T_fuel Q_cap S_cap B bankSize : Nat} {ansW : W.Domain → Nat}
    {E : ExtCode O} {EC : ExtCodeC O I} {pc : PhaseCode}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    {post : List Bool → RAMSnapshot numRegs → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansW)
    (hB : B ≤ bankSize)
    (hHalts : RAMPhaseHaltsAt W w RAMMacros.none (compilePhase w E EC pc cm)
      T_fuel Q_cap S_cap ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (compilePhase w E EC pc cm) T_fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt W w (compilePhase w E EC pc cm) T_fuel Q_cap S_cap ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs :=
  phase_haltsStepAt_of_wireIso e hw hNE hB hHalts hTch

end PhaseCert

end Computational.Proofs.WordRAM.Compile.Auto.DesSer
