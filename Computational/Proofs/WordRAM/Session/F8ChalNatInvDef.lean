/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost -- proof-setup: allow-public-import simBaseT, simBaseEnc appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simHaltedT appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT appears in exported signatures

/-!
# `F8ChalNatInv` / `DFChalNatInv`: challenger `< 2 ^ 60` nat invariant for #51 and #52

Tracks the four state-carried `< 2 ^ 60` / `≤ qep_eff` bounds mirrored from
`SessPresQueryFitProofs.SimBaseInv` directly on the `atomicSig ℓ Pt` state encodings `simBaseT`,
`simHaltedT` (#51 `simFig8`), and `dfHaltedT` (#52 `simDeliverForge`):
1. `mir.epoch .A ≤ qep_eff + 1` and `mir.epoch .B ≤ qep_eff + 1` (`b.1.2.2.1`),
2. `∀ r ∈ mir.trans, r.pos.epoch ≤ qep_eff` (`b.1.2.2.2.2.2.1`),
3. `∀ g ∈ chains R, g.epoch < 2 ^ 60` for `R ∈ {.A, .B}` (`b.2.2.2.2.2.1`),
4. `∀ wc ∈ honest, wc.2.1.1 < 2 ^ 60 ∧ wc.2.2.1 < 2 ^ 60` (`b.2.2.2.2.1`),
plus `∀ c ∈ ex, c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60` (`s.1.2`) for `dfHaltedT`.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet.LibsignalSim (Fig8C GhostChain SimState initSim)
open CryptoGames.SM (Record posEnc)
open CryptoVerification.E2E (Bytes)
open ReductionDsl (B Ty fig8CtT fig8CtV lctV)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainEnc ghostChainT
  honestPairEnc simBaseEnc simBaseT simMirEnc simRecEnc simRecT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT)

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvDef

variable {ℓ : ℕ} {Pt : Type}

/-- Header epoch (`c.1.1`) and message index (`c.2.1`) of an encoded `fig8CtT` value fit `< 2 ^ 60`,
matching `fig8NatFit60` on `.dl` and `.ij` challenger queries. -/
@[expose] def CtNatLt60 (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60

/-- `CtNatLt60` over an `ssHonest` list of `(wire, ct)` pairs. -/
@[expose] def HonestCtNatLt60
    (hon : (Ty.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))).denote) :
    Prop :=
  ∀ wc ∈ hon, CtNatLt60 (ℓ := ℓ) (Pt := Pt) wc.2

/-- Shared `simBaseT`-level challenger-nat invariant for #51 (`simFig8`) and #52
(`simDeliverForge`), mirroring `SessPresQueryFitProofs.SimBaseInv` on the DSL tuple encoding. -/
@[expose] def F8ChalNatBase (qep_eff : ℕ) (b : (simBaseT ℓ Pt).denote) : Prop :=
  (b.1.2.2.1.1 ≤ qep_eff + 1 ∧ b.1.2.2.1.2 ≤ qep_eff + 1) ∧
  (∀ r ∈ b.1.2.2.2.2.2.1, r.1.2.1 ≤ qep_eff) ∧
  (∀ g ∈ b.2.2.2.2.2.1.1, g.2.1 < 2 ^ 60) ∧
  (∀ g ∈ b.2.2.2.2.2.1.2, g.2.1 < 2 ^ 60) ∧
  HonestCtNatLt60 (ℓ := ℓ) (Pt := Pt) b.2.2.2.2.1

/-- Challenger-nat invariant on a #51 (`simFig8`) halted state (`s.1.1 : simBaseT`). -/
@[expose] def F8ChalNatInv (qep_eff : ℕ) (s : (simHaltedT ℓ Pt).denote) : Prop :=
  F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep_eff s.1.1

/-- Challenger-nat invariant on a #52 (`simDeliverForge`) halted state (`s.1.1.1 : simBaseT` and
`s.1.2 : List fig8CtT`). -/
@[expose] def DFChalNatInv (qep_eff : ℕ) (s : (dfHaltedT ℓ Pt).denote) : Prop :=
  F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep_eff s.1.1.1 ∧
  ∀ c ∈ s.1.2, CtNatLt60 (ℓ := ℓ) (Pt := Pt) c

theorem honestCtNatLt60_cons
    {hon : (Ty.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))).denote}
    {wc : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))).denote}
    (hc : CtNatLt60 (ℓ := ℓ) (Pt := Pt) wc.2) (hh : HonestCtNatLt60 hon) :
    HonestCtNatLt60 (wc :: hon) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hc
  · exact hh x hx

/-- Party-indexed `mir.epoch` bound extracted from `F8ChalNatBase`. -/
theorem F8ChalNatBase.epoch_le {qep_eff : ℕ} {b : (simBaseT ℓ Pt).denote}
    (h : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep_eff b) (qB : Bool) :
    (if qB then b.1.2.2.1.1 else b.1.2.2.1.2) ≤ qep_eff + 1 := by
  cases qB
  · exact h.1.2
  · exact h.1.1

end Computational.Proofs.WordRAM.Session.F8ChalNatInvDef
