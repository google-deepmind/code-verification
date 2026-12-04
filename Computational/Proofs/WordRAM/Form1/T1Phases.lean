/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.WordRAM.Form1.ChainFromPhases  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: restricted chain halting from T1's `CodecHolesRB`

Untrusted. Instantiates `ChainFromPhases.chainHaltsWhere_of_phasesR` for `compileRedB` with
T1's concrete-codec holes `CodecHolesRB`, per input `x`. The trusted init/finish posts also need
decode *success*, which the holes' `serInit` / `serFin` facts (`Out bs r → decodeOut bs = r`) do
not record. The "Dec" variants `serInitD` / `serFinD` strengthen these by `(decode bs).isSome`
(provided at instance level by `wordDec_of_outWord`). All other obligations are taken from the
holes unchanged, via `desSerOK_init` (with `dec := (decodeOut, isSome ∘ decode)`),
`desSerOK_handle_gsupp`, `desSerOK_finish_gsupp_rel` and `phaseOK(G)_of_genOKC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.T1Phases

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot TransducerWireSpec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Phase (InOK SerOK Hmax InvN)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC desSerOK_init)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP CodecHolesRB compileRedB
  phaseOKG_of_genOKC desSerOK_handle_gsupp desSerOK_finish_gsupp_rel)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (ChainHaltsWithinWhere)
open Computational.Proofs.WordRAM.Form1.ChainFromPhases (chainHaltsWhere_of_phasesR)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Restricted chain halting for `compileRedB` from per-input `CodecHolesRB`** plus the
decode-success ("Dec") strengthenings `serInitD` / `serFinD` of the holes' `serInit` / `serFin`. -/
theorem chainHaltsWhere_of_codecHolesRB {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : rIn.denote → Nat → R.σ.denote → Prop) (qFuel n steps : Nat)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → A g x y)
    (hQ : ∀ t : G.Domain, (ws.game.encQ t).length ≤ n → Q_in t)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hT : (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)).tInit +
      qFuel * (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)).tStep +
      (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)).tFin ≤ steps)
    (h : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      CodecHolesRB B w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws (Reach x) x qFuel)
    (serInitD : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∃ Out : List Bool → aIn.denote → Prop,
        SerOK (spec := wireSpec I) w M enc
          (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init)
          (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB
          (Hmax HB Δ qFuel) cc.tS aIn Out ∧
        ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r ∧ (ws.cAIn.decode bs).isSome = true)
    (serFinD : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ k s b, k ≤ qFuel → Reach x k s →
      ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
        (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v) ∧
        SerOKP (spec := wireSpec I) w M enc
          (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish)
          (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
          (Hmax HB Δ qFuel) cc.tS out P_out Out ∧
        ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
          Out bs v → ws.cOut.decodeOut bs = v ∧ (ws.cOut.decode bs).isSome = true) :
    ChainHaltsWithinWhere P ws (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF))
      w M qFuel n (steps + n + 2) := by
  refine chainHaltsWhere_of_phasesR R w M enc A Q_in _ _ _ _ _ _ ws
    (fun _ k snap s => InvN w enc HB Δ qFuel R.σ k snap s) Reach qFuel n steps P hPA hQ hT
    (fun v : aIn.denote × R.σ.denote => ((v.1, true), v.2))
    (fun _ (p : List Bool × RAMSnapshot numRegs) (z : (aIn.denote × Bool) × R.σ.denote) =>
      (ws.cAIn.decodeOut p.1, (ws.cAIn.decode p.1).isSome) = z.1 ∧
        InvN w enc HB Δ qFuel R.σ qFuel p.2 z.2) ?_
    (fun _ => id)
    (fun _ k t (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
      ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN w enc HB Δ qFuel R.σ k p.2 v.2)
    (fun _ _ _ _ _ hr => hr.2) id
    (fun _ (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
      ws.cOut.decodeOut p.1 = o ∧ (ws.cOut.decode p.1).isSome = true) ?_
    (fun x hx => (h x hx).reachInit) (fun x hx => (h x hx).reachStep) ?_ ?_ ?_
  · rintro x p v ⟨hd, hinv⟩
    refine ⟨?_, hinv⟩
    have hs : (ws.cAIn.decode p.1).isSome = true := (Prod.mk.inj hd).2
    obtain ⟨⟨a, rem⟩, he⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨a, rem, he⟩
  · rintro x p o ⟨-, hs⟩
    obtain ⟨⟨a, rem⟩, he⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨a, rem, he⟩
  · intro x hx
    have hh := h x hx
    obtain ⟨XI, hXI, hXIb⟩ := hh.xInit
    have gI := (hh.gen hB hw).init hXI
    obtain ⟨DI, hDI, hDIx, hIIx⟩ := hh.desInit
    obtain ⟨OI, hOI, hOIo⟩ := serInitD x hx
    exact phaseOK_of_genOKC gI _ (le_refl _) _ _ _ hXIb _ _
      (desSerOK_init w M enc cc FB HB dst _ Δ qFuel xI _ _ _ (gI.1 _ _ _) DI
        (fun bs => (ws.cAIn.decodeOut bs, (ws.cAIn.decode bs).isSome)) (fun r => (r, true)) OI
        hh.width hh.layInit hh.ΔInit hDI hOI
        (fun bs r ho => by rw [(hOIo bs r ho).1, (hOIo bs r ho).2]) _ x hIIx hDIx)
      hh.fitsInit
  · intro x hx k t snap s hk ht hs hR
    have hh := h x hx
    obtain ⟨XS, hXS, hXSb⟩ := hh.xStep
    have gS := (hh.gen hB hw).handle hXS
    obtain ⟨DS, hDS, hDSq⟩ := hh.desStep
    obtain ⟨P_out, OS, hPout, hOS, hOSo⟩ := hh.serStep k t s hk ht hR
    exact phaseOKG_of_genOKC gS _ (le_refl _) _ _ _ (hXSb k t snap s hk ht hs hR) _ _
      (desSerOK_handle_gsupp w M enc A cc FB HB dst _ Δ qFuel xS _ _ R.handle _ (gS.1 _ _ _) DS
        (Cd.rdec t) (ws.game.decR t) P_out OS hh.width hh.layStep hh.ΔStep hDS k hk snap s hs _ _
        (hDSq t ht).2 (hDSq t ht).1 hPout hOS hOSo)
      (hh.fitsStep k t snap s hk ht hs hR)
  · intro x hx k snap s b hk hs hR
    have hh := h x hx
    obtain ⟨XF, hXF, hXFb⟩ := hh.xFin
    have gF := (hh.gen hB hw).finish hXF
    obtain ⟨DF, hDF, hDFb⟩ := hh.desFin
    obtain ⟨P_out, OF, hPout, hOF, hOFo⟩ := serFinD x hx k s b hk hR
    exact phaseOKG_of_genOKC gF _ (le_refl _) _ _ _ (hXFb k snap s b hk hs hR) _ _
      (desSerOK_finish_gsupp_rel w M enc A cc FB HB dst _ Δ qFuel xF _ _ R.finish _ (gF.1 _ _ _) DF
        (fun bs' v => ws.cOut.decodeOut bs' = v ∧ (ws.cOut.decode bs').isSome = true) P_out OF
        hh.width hh.layFin hh.ΔFin hDF k hk snap s hs _ b (hDFb b).2 (hDFb b).1 hPout hOF hOFo)
      (hh.fitsFin k snap s b hk hs hR)

end Computational.Proofs.WordRAM.Form1.T1Phases
