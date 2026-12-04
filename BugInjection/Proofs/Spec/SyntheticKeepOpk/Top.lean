/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.PtNoCollision
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision

/-!
# Top-Level Stage-5 Real-Primitive + Real-SPQR Spec-Half Disproof for `synthetic-keep-opk`

Exports:
- `CliSetupMatchesRealPinned` / `keepOpkCompFitsRealPinned` and its satisfiability witness
  `keepOpkCompFitsRealPinned_satisfiable` (and `cliSetupMatchesRealPinned_satisfiable`),
- `coinsFresh_keepOpkCli_real`,
- `not_explains_full_real`, `not_kyberMismatchOn_2_real`, `not_kyberMismatchOn_5_real`,
- `spec_half_real_c2`: unconditional `SpecHalf` against the exact `C1 + C2` (`RealSpqrMatch` +
  scoped `KyberMismatchOn`) specification (`cliCompShapeRealSpecC2`),
- `spec_half_real_spqr_of_noKyberMismatch`: pre-rebase `SpecHalf` against `cliCompShapeRealSpec`
  (parameterized by the pre-`C2` unscoped `¬ KyberMismatch` premises at `p2` and `p5`),
- `not_signalSessionSecureRealC2Local_of_realSpec_witness` and
  `not_signalSessionSecureRealLocal_of_realSpec_witness`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top

open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry Explains)
open DY.Libsignal.Composed.Refinement.Cli
  (CoinsFresh NextEventCollides realCliHooks)
open Symbolic.BugInjection
  (PQXDHSpqrSetup RefinementShape cliCompShape cliCompShapeReal)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup
  (CliSetupMatchesRealPinned keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
  (RealSpqrMatch KyberMismatchOn)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse (p2 p5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace (cleanPreKeyRep)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (gClean not_kyberMismatchOn_2 not_kyberMismatchOn_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.PtNoCollision
  (not_nextEventCollides_send_real)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains
  (not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision
  (NextEventCollidesC2 CollisionAfterExplainedPrefixC2 not_nextEventCollides_recv_real_c2)

/-- Satisfiability of `keepOpkCompFitsRealPinned` (`CliSetupMatchesRealPinned KeepOpkCli.setup`). -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, keepOpkCompFitsRealPinned iw r := by
  obtain ⟨interp, _, _, hfit⟩ :=
    Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup.keepOpkCompFitsRealPinned_satisfiable
  exact ⟨(interp, realCliHooks), _, hfit⟩

/-- `CoinsFresh` for `KeepOpkCli.trace` under `keepOpkCompFitsRealPinned` (`withOpk = true`). -/
theorem coinsFresh_keepOpkCli_real :
    ∀ iw r, keepOpkCompFitsRealPinned iw r →
      CoinsFresh r Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits_withOpk
      hf.1.1 (by decide +kernel)

/-- Unconditional refutation of scoped `KyberMismatchOn` at Call 2 (`ev 2`, `p2`). -/
theorem not_kyberMismatchOn_2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (cls : Nat → Nat)
    (hfit : keepOpkCompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p2 (cleanPreKeyRep cls 2) :=
  not_kyberMismatchOn_2 p2 hfit

/-- Unconditional refutation of scoped `KyberMismatchOn` at Call 5 (`ev 5`, `p5`). -/
theorem not_kyberMismatchOn_5_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (cls : Nat → Nat)
    (hfit : keepOpkCompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p5 (cleanPreKeyRep cls 5) :=
  not_kyberMismatchOn_5 p5 hfit

/-- Canonical Stage-5 (`C1 + C2`) refinement shape (`Symbolic.BugInjection.cliCompShapeRealSpec`). -/
abbrev cliCompShapeRealSpec : RefinementShape :=
  Symbolic.BugInjection.cliCompShapeRealSpec

/-- Alias for `Symbolic.BugInjection.cliCompShapeRealSpec` (`C1 + C2`). -/
abbrev cliCompShapeRealSpecC2 : RefinementShape :=
  Symbolic.BugInjection.cliCompShapeRealSpec

/-- Unconditional Stage-5 (`C1 + C2`) specification-half disproof for `KeepOpkCli.trace`. -/
theorem spec_half_real_c2 :
    cliCompShapeRealSpecC2.SpecHalf keepOpkCompFitsRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace := by
  intro iw r hfit
  refine ⟨hfit.1.1.1, ?_⟩
  intro S hSpqr hor
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · exact not_explains_full_real hfit.1 g ss vis hex
  · cases hcmd : ev.cmd with
    | init _ _ | keygen _ _ =>
      unfold NextEventCollides at hcol
      rw [hcmd] at hcol
      exact hcol
    | send peer =>
      exact not_nextEventCollides_send_real iw r S g ss vis evs₁ ev evs₂
        hfit hsplit hex ⟨peer, hcmd⟩ hcol
    | recv peer =>
      exact not_nextEventCollides_recv_real_c2 iw r S g ss vis evs₁ ev evs₂
        hfit hSpqr hsplit hex ⟨peer, hcmd⟩ hcol

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top
