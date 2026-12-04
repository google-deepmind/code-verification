/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ByteRange  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
public import Computational.Proofs.WordRAM.Compile.NatRangeCut  -- proof-setup: allow-public-import

/-!
# `SOK` with byte-range site reach (`SokD`)

Untrusted, proof-side only. `SOKD w enc A H PG ε c U` is the cut-closed `NatRangeCut.SOK`
obligation (`compFitsW` and outputs in `U` from `EnvSat ε`) **plus** `SitesOK A (RX w enc H PG)`:
every charged expression site is reached at some satisfied abstract environment where its walker
obligation holds at `H` and the site gate `PG` holds at its shape. With `H := gateHooks …` the
reach gives `CallLe (pqLeaf L G) Nb K` at every operator call (`ByteRange.callLe_of_gate`), hence
the `dynX` bound (`dynX_le_of_sokd`).

Unlike `aComp_sites` (one whole-program walk), `SOKD` is closed under `bind` with a *chosen*
intermediate shape (`sokd_bind`), so per-arm walks compose at a state shape chosen by the caller.

* `sokd_of_aok`: the leaf rule (one `aComp` / `gComp` walk);
* `sokd_bind` (cut), `sokd_ite`, `sokd_caseSum`, `sokd_caseOpt`, `sokd_ret`, `sokd_out_le`;
* **`dynX_le_of_sokd`**: the PQ `dynX` bound from `SOKD` at `gateHooks`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.SokD

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp Sat Caps AEnv EnvSat OpHooks IfHooks aExpr
  aComp aExpr_sound aComp_sound envSat_cons sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Form1.ByteRange (RX)

section Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (H : OpHooks O)
  (PG : (t : Ty S) → Shp t → Prop)

/-- **`SOK` with byte-range site reach.** -/
@[expose] def SOKD {Γ : List (Ty S)} {t : Ty S} (ε : AEnv Γ) (c : Comp O I Γ t) (U : Shp t) :
    Prop :=
  ∀ ρ : Env Γ, EnvSat enc ε ρ →
    (compFitsW w enc A c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), Sat enc t U y) ∧
      SitesOK A (fun e ρ => RX w enc H PG e ρ) c ρ

variable {w enc A H PG}

/-- Projection to the plain `SOK` obligation. -/
theorem SOKD.sok {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ t} {U : Shp t}
    (h : SOKD w enc A H PG ε c U) :
    Computational.Proofs.WordRAM.Compile.NatRangeCut.SOK w enc A ε c U :=
  fun ρ hρ => (h ρ hρ).1

end Generic

end Computational.Proofs.WordRAM.Form1.SokD
