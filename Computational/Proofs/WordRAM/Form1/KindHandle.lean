/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.T1Phases  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import

/-!
# Form-1: per-query handle phases and chain halting at per-kind fuels (codec layer)

Untrusted. Connects the input-specialized compiler bound (`GenOKCAt`) to the per-kind chain
(`KindFuel`):

* `phaseOKG_of_genOKCF`: `CompileSim.phaseOKG_of_genOKC` for a `GenOKCF` bound `F`, at any body
  budget `tB ≥ F ρ`: `PhaseOKG` at fuel `pc.tPre + tB + pc.tSuf + 1`.
* `chainHaltsWhere_of_codecHolesRB_kind`: `T1Phases.chainHaltsWhere_of_codecHolesRB` for
  `withKindFuels (compileRedB …) ks`. The handle phase on a reachable env `ρ = (s, qenc t)` is run
  at body budget `B * costAtS R.handle ρ + XS ρ` (taken-arm cost, run-local extra time `XS`), so
  the per-query obligation is
  `cc.tD + 5 + (B * costAtS R.handle ρ + XS ρ) + (7 + (cc.tS + 5)) + 1 ≤ fS t ≤ stepFuel …`.
  Width/heap still use the static `Δ` (`ΔStep`, with `XS ρ ≤ xS`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindHandle

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot TransducerWireSpec stepFuel)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Phase (InOK SerOK Hmax InvN)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC handlePC desSerOK_init)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB compileComp compLen
  compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP CodecHolesRB compileRedB PhaseOKG
  DesSerOKG phaseOKG_of_genOKC desSerOK_handle_gsupp desSerOK_finish_gsupp_rel)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (ChainHaltsWithinWhere)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels phaseOKG_mono
  chainHaltsWhere_of_phasesR_kind)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF costAtS costAtS_le_cost)
open OracleComp OracleSpec

section Phase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **`PhaseOKG` from `GenOKCF` and `DesSerOKG`** at a per-env body budget `tB ≥ F ρ`. -/
theorem phaseOKG_of_genOKCF {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {g : Gen} {lB req : Nat} {F : Env Γ → Nat}
    (hg : GenOKCF w M enc A g lB req F cm) (pc : PhaseCode) (hreq : req ≤ pc.room)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ) (tB : Nat) (hF : F ρ ≤ tB)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hds : DesSerOKG I w M enc A pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs
      cm ρ m Rel)
    (hfits : compFitsW w enc A cm ρ) :
    PhaseOKG w M enc A (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      (pc.tPre + tB + pc.tSuf + 1) snap bs cm ρ m Rel := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  have hblk : BlockAt (phaseProg pc (g pc.offs pc.dst pc.pre.length)) pc.pre.length
      (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have hok := ok _ pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have ht : time ρ ≤ tB := (htb ρ).trans hF
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  refine ⟨c0, pc.pre.length, lB, pc.suf.length, tP, tS, hw, gP, gS, pc.offs, pc.dst, pc.room, time,
    hb, PreS, pc.ptr, pc.len, hload, hP,
    Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre ht, hfits, hok, hS,
    ?_, by omega, fun v c' hpc hD hv => hsuf (time ρ) ht v c' hpc hD hv⟩
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
    by omega]

end Phase

section Chain

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Restricted chain halting for `withKindFuels (compileRedB …) ks`** from per-input
`CodecHolesRB` (+ Dec strengthenings, as `T1Phases.chainHaltsWhere_of_codecHolesRB`), an
input-specialized handle generator `genAt` (e.g. `GenOKCAt.asmCompileComp_okAt_on hXS hU`) for a
run-local extra-time function `XS` (`hXS`), and the per-query fuel obligations:
`XS ρ ≤ xS` and `cc.tD + 5 + (B * costAtS R.handle ρ + XS ρ) + (7 + (cc.tS + 5)) + 1 ≤ fS t` on
reachable handle envs `ρ = (s, qenc t)`, with `fS t ≤ stepFuel …` on `Q_in`. -/
theorem chainHaltsWhere_of_codecHolesRB_kind {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : rIn.denote → Nat → R.σ.denote → Prop) (qFuel n steps : Nat) (ks : List Nat)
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
          Out bs v → ws.cOut.decodeOut bs = v ∧ (ws.cOut.decode bs).isSome = true)
    (XS : Env [R.σ, Cd.Q] → Nat)
    (genAt : GenOKCF w M enc A (compileComp w E EC R.handle) (compLen E EC R.handle)
      (compReq E EC R.handle) (fun ρ => B * costAtS R.handle ρ + XS ρ) R.handle)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)).tStep
        ks ws.game t)
    (hXS : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ k t snap s, k < qFuel → Q_in t → InvN w enc HB Δ qFuel R.σ (k + 1) snap s →
      Reach x (k + 1) s →
      XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ xS ∧
      cc.tD + 5 + (B * costAtS R.handle (.cons s (.cons (Cd.qenc t) .nil)) +
        XS (.cons s (.cons (Cd.qenc t) .nil))) + (7 + (cc.tS + 5)) + 1 ≤ fS t) :
    ChainHaltsWithinWhere P ws
      (withKindFuels (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)) ks)
      w M qFuel n (steps + n + 2) := by
  refine chainHaltsWhere_of_phasesR_kind R w M enc A Q_in _ _ _ _ _ _ ks ws
    (fun _ k snap s => InvN w enc HB Δ qFuel R.σ k snap s) Reach qFuel n steps P hPA hQ hT fS hfS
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
    obtain ⟨DS, hDS, hDSq⟩ := hh.desStep
    obtain ⟨P_out, OS, hPout, hOS, hOSo⟩ := hh.serStep k t s hk ht hR
    obtain ⟨hxle, hfuel⟩ := hXS x hx k t snap s hk ht hs hR
    have hcost := Nat.mul_le_mul_left B
      (costAtS_le_cost R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    have hΔ := hh.ΔStep
    refine phaseOKG_mono w M enc A _ hfuel _ _ _ _ _ _ ?_
    exact phaseOKG_of_genOKCF genAt _ (le_refl _) _ _ _ _ le_rfl _ _
      (desSerOK_handle_gsupp w M enc A cc FB HB dst _ Δ qFuel xS _ _ R.handle _ (genAt.1 _ _ _) DS
        (Cd.rdec t) (ws.game.decR t) P_out OS hh.width hh.layStep (by omega) hDS k hk snap s hs
        _ _ (hDSq t ht).2 (hDSq t ht).1 hPout hOS hOSo)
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

end Chain

end Computational.Proofs.WordRAM.Form1.KindHandle
