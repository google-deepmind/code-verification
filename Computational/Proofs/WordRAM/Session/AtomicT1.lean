/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.T1Phases  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileTimeSharp  -- proof-setup: allow-public-import
public import Computational.Specifications.MainSecurity.RAMCore  -- proof-setup: allow-public-import

/-!
# Sig-generic single-stage T1 halting with run-local fuels (`AtomicT1`)

Untrusted. A `Sig`/`Ops`-generic port of the PQXDH-specific `Form1.PqT1Dyn` route
(`PqHioD` / `PqResidD` / `t1D_time_ramTime` / `t1D_halts_ramTime`). Nothing here mentions
`pqAtomicSig`: the base code `E`, the control-hole code `EC`, the macro set `M` (e.g.
`RAMMacros.none` under option C), the answer predicate `A` and the codec code `cc` are all
parameters. The per-instance work is packaged in a `DynKit`:

* `DynKit w M enc A E EC`: run-local site weights `W`, a per-site guard `Pe`, the soundness
  bound `xVD` (`exactX ≤ dynX` under `SitesOK Pe`, as a `CompXB` witness) and `ExtOK w M enc 35 E`.
* `DynKit.ofSize`: the kit from `GsuppFiniteAll`, a size-cost op table `OpTableOKSize`, and the
  sampler / query extra bounds (the generic content of `PqDynSites.pq_xVD`).
* `HioD` (hio′, run-local part) and `HioD.holesX`: the `xInit / xStep / xFin` fuel holes.
* `ResidD`: the remaining `CodecHolesRB 35` fields; `ResidD.toHoles` assembles `CodecHolesR35`
  from `ResidD`, `HioD`, the kit and a `RedGenOK1 35` fact.
* `HioB cC cC0 c q n xI xS xF` (hio′, numeric part) and **`t1_time_ramTime`**: the compiled step
  sum is within the trusted `ramTime c q n` for any codec with `tD + tS ≤ cC (n + 1) + cC0`.
* **`t1_halts_ramTime`**: G4 restricted chain halting within `ramTime c q n + n + 2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.AtomicT1

open _root_.MainSecurity (BitCodec RAMMacros TransducerWireSpec OracleRAMTransducer)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (SerOK Hmax InvN WidthOK LayoutOK InOK DesOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq compLen)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP compileRed35 CodecHolesR35
  RedGenOK1)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX
  exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.CompileTimeSharp (time_of_sum_sharp)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (ChainHaltsWithinWhere)
open Computational.Proofs.WordRAM.Form1.T1Phases (chainHaltsWhere_of_codecHolesRB)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open OracleSpec OracleComp

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-! ## 1. The per-instance kit -/

/-- **Run-local fuel kit** for a base code `E` and control-hole code `EC`: site weights `W`, a
per-site guard `Pe`, the run-local soundness bound (`exactX ≤ dynX` under `SitesOK Pe`, packaged
as a `CompXB` witness), and the base code's `ExtOK` at multiplier `35`. -/
structure DynKit (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) where
  /-- Run-local site weights. -/
  W : SiteD O I
  /-- Per-site guard (e.g. "every charged call is linear"). -/
  Pe : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop
  /-- Run-local soundness: a `CompXB` bound below `dynX` on guarded environments. -/
  xVD : ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
    ∃ X, CompXB A E EC cm X ∧ ∀ ρ, SitesOK A (fun e ρ => Pe e ρ) cm ρ → X ρ ≤ dynX A W cm ρ
  /-- The base code's bounded-loop fields are sound at multiplier `35` (op-relativized to empty). -/
  extOK : ExtOKOn (fun _ => False) w M enc 35 E

/-- **`DynKit` from a size-cost op table** (generic `pq_xVD`): answers have finite `gsupp`, the
base code's op extras satisfy `OpTableOKSize E.opX P κc κw sz` on ops in `P`, every guarded
expression only calls ops in `P`, and sampler / query extras are bounded by `s` / `q` on the
actual operand. -/
@[expose] noncomputable def DynKit.ofSize {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O}
    {EC : ExtCodeC O I} (hext : ExtOKOn (fun _ => False) w M enc 35 E) (hfin : GsuppFiniteAll I A)
    {P : O.Op → Prop} {κc κw : Nat} {sz : (o : O.Op) → (O.dom o).denote → Nat}
    (hop : OpTableOKSize E.opX P κc κw sz)
    (s : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat) (q : (g : I.Tag) → (I.dom g).denote → Nat)
    (Pe : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hPe : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), Pe e ρ →
      ExprCalls (fun o _ => P o) e ρ)
    (hsc : ∀ s' {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s')) (ρ : Env Γ), Pe e ρ →
      EC.sampX s' (e.eval ρ) ≤ s s' (e.eval ρ))
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), Pe e ρ →
      EC.queryX g (e.eval ρ) ≤ q g (e.eval ρ)) :
    DynKit w M enc A E EC where
  W := SiteD.ofSize κc κw sz s q
  Pe := Pe
  xVD := fun cm => ⟨_, compXB_exactX A E EC hfin cm, fun ρ hR =>
    exactX_le_dynX_size A E EC hfin hop s q (fun e ρ => Pe e ρ) (fun e ρ h => hPe e ρ h) hsc hqc
      cm ρ hR⟩
  extOK := hext

/-! ## 2. hio′ (run-local part) and the fuel holes -/

/-- **hio′, run-local part.** At the input environment, at every reachable handle environment
(`k < q`, `Q_in t`, `Reach (k + 1) s`) and at every reachable finish environment (`k ≤ q`), the
kit guard holds at every site and the run-local site sum `dynX` is within the fuel. -/
structure HioD {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I} (K : DynKit w M enc A E EC)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (Q_in : G.Domain → Prop)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (q xI xS xF : Nat) : Prop where
  sitesInit : SitesOK A (fun e ρ => K.Pe e ρ) R.init (.cons x .nil)
  dynInit : dynX A K.W R.init (.cons x .nil) ≤ xI
  sitesStep : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
    SitesOK A (fun e ρ => K.Pe e ρ) R.handle (.cons s (.cons (Cd.qenc t) .nil))
  dynStep : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
    dynX A K.W R.handle (.cons s (.cons (Cd.qenc t) .nil)) ≤ xS
  sitesFin : ∀ k s (b : aOut.denote), k ≤ q → Reach k s →
    SitesOK A (fun e ρ => K.Pe e ρ) R.finish (.cons s (.cons b .nil))
  dynFin : ∀ k s (b : aOut.denote), k ≤ q → Reach k s →
    dynX A K.W R.finish (.cons s (.cons b .nil)) ≤ xF

/-- **`HioD` gives the fuel holes** of `CodecHolesRB`. -/
theorem HioD.holesX {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I} {K : DynKit w M enc A E EC}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {Q_in : G.Domain → Prop}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {q xI xS xF : Nat}
    (h : HioD K R Q_in Reach x q xI xS xF) (HB Δ : Nat) :
    (∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ xI) ∧
    (∃ X, CompXB A E EC R.handle X ∧
      ∀ n t snap s, n < q → Q_in t → InvN w enc HB Δ q R.σ (n + 1) snap s → Reach (n + 1) s →
        X (.cons s (.cons (Cd.qenc t) .nil)) ≤ xS) ∧
    (∃ X, CompXB A E EC R.finish X ∧
      ∀ n snap s b, n ≤ q → InvN w enc HB Δ q R.σ n snap s → Reach n s →
        X (.cons s (.cons b .nil)) ≤ xF) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hb⟩ := K.xVD R.init
    exact ⟨X, hX, (hb _ h.sitesInit).trans h.dynInit⟩
  · obtain ⟨X, hX, hb⟩ := K.xVD R.handle
    exact ⟨X, hX, fun n t _ s hn ht _ hR =>
      (hb _ (h.sitesStep n t s hn ht hR)).trans (h.dynStep n t s hn ht hR)⟩
  · obtain ⟨X, hX, hb⟩ := K.xVD R.finish
    exact ⟨X, hX, fun n _ s b hn _ hR =>
      (hb _ (h.sitesFin n s b hn hR)).trans (h.dynFin n s b hn hR)⟩

/-! ## 3. Time -/

/-- **hio′, numeric part** at codec constants `(cC, cC0)`: the fuel sum plus the codec term fits
the trusted `ramTime c q n` after the compiler's `35 · c` part. -/
@[expose] def HioB (cC cC0 c q n xI xS xF : Nat) : Prop :=
  xI + q * xS + xF + (2 * cC + 2 * cC0 + 18) * ((q + 1) * (n + 1)) ≤
    65501 * c + 1024 * ((q + 1) * (n + 1)) + 1009

section Resid

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Residual holes for the run-local route**: the fields of `CodecHolesRB 35` other than
`extOK` / `gen` (kit and `RedGenOK1`) and `xInit / xStep / xFin` (from `HioD`). -/
structure ResidD (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat) : Prop where
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layStep : LayoutOK FB HB dst (compReq E EC R.handle)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  width : WidthOK w HB Δ qFuel cc.tS
  ΔInit : cc.tD + (35 * R.init.cost + xI) ≤ Δ
  ΔStep : cc.tD + (35 * R.handle.cost + xS) ≤ Δ
  ΔFin : cc.tD + (35 * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD ∧
    InD (ws.cIn.encode x) x ∧ InOK w HB (ws.cIn.encode x)
  desStep : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD ∧
    ∀ q, Q_in q → InD (ws.game.encQ q) (Cd.qenc q) ∧ InOK w HB (ws.game.encQ q)
  desFin : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB
      (Hmax HB Δ qFuel) cc.tS aIn Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  serStep : ∀ n q s, n < qFuel → Q_in q → Reach (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))), P_out v.1) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle)
        (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) HB
        (Hmax HB Δ qFuel) cc.tS Cd.R P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))) →
        Out bs v.1 → ws.game.decR q bs = Cd.rdec q v.1
  serFin : ∀ n s b, n ≤ qFuel → Reach n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish)
        (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
        (Hmax HB Δ qFuel) cc.tS out P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
        Out bs v → ws.cOut.decodeOut bs = v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

/-- **Assemble `CodecHolesR35`** from the kit (ext), a `RedGenOK1 35` fact (gen), `HioD`
(fuels) and the residuals. -/
theorem ResidD.toHoles {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (K : DynKit w M enc A E EC) {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hgen : RedGenOK1 35 w M enc A E EC R) {cc : CodecCode S} {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {q : Nat}
    (hD : HioD K R Q_in Reach x q xI xS xF)
    (r : ResidD w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x q) :
    CodecHolesR35 w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x q := by
  obtain ⟨hXI, hXS, hXF⟩ := hD.holesX HB Δ
  exact
  { r with
    extOK := K.extOK
    gen := fun _ _ => hgen
    xInit := hXI
    xStep := hXS
    xFin := hXF }

end Resid

end Computational.Proofs.WordRAM.Session.AtomicT1
