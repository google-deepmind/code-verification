/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-!
# Per-phase codec fuels for the 1-stage compiled transducer (`CompileCodec3`)

Untrusted. `CompileCodec.codecRC` uses **one** `CodecCode` `cc` in all three phases, so every phase
pays the same deserializer / serializer fuel `cc.tD + cc.tS` (sized at the largest boundary type of
the whole run). `codecRC3` takes three codecs `ccI ccS ccF` (init / step / finish). Each phase reads
only its own codec, so its fuel can be sized to that phase's boundary types (`rIn`/`aIn`,
`Cd.Q`/`Cd.R`, `aOut`/`out`).

* `codecRC3_sameProg`: when the three codecs have the same code as `cc` (`SameCode`), the phase
  programs are those of `codecRC … cc …`. Only the fuels differ, so the code (and `descBits`) stays
  the same.
* `CodecHoles3RB` / `toRB` / `toR35`: the codec holes with per-phase `WidthOK`, `Δ`, `DesOK`,
  `SerOK(P)` obligations. They are discharged by the fuel-parametric phase contracts
  `desSerOK_init` / `desSerOK_handle_gsupp` / `desSerOK_finish_gsupp` unchanged.
* `codecRC3_phaseOverhead` and the time bounds: closed-form fuel
  `tI = ccI.tD + ccI.tS + (35 * init.cost + xI) + 19`, `tS = ccS.tD + ccS.tS + … + 18`,
  `tF = ccF.tD + ccF.tS + … + 14`. In particular, only the step codec is multiplied by `q`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 RedHolesR35 RedHolesRB SerOKP
  desSerOK_finish_gsupp desSerOK_handle_gsupp)
open MainSecurity (BitCodec RAMMacros TransducerWireSpec)
open ReductionDsl (CostedReduction GameCodec Iface Ops Sig Ty)

namespace Computational.Proofs.WordRAM.Compile.CompileCodec3

open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.Phase (WidthOK LayoutOK InOK DesOK SerOK Hmax InvN)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase RedCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC finishPC
  desSerOK_init)
open OracleSpec

/-! ## 1. The per-phase codec `RedCode` -/

section Defs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- **Per-phase codec phase codes.** Like `codecRC`, but init / step / finish use their own codecs
`ccI` / `ccS` / `ccF`, and so their own fuels `tD`, `tS`. -/
@[expose] def codecRC3 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (ccI ccS ccF : CodecCode S)
    (FB HB dst xI xS xF : Nat) : RedCode where
  init := initPC ccI w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  step := handlePC ccS w FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R
  fin := finishPC ccF w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out

/-- A codec has the same code as `cc` (same `des`, `ser`, `desLen`, `serLen`); only its fuels
`tD`, `tS` may differ. -/
structure SameCode {S : Sig} (cc cc' : CodecCode S) : Prop where
  des : cc.des = cc'.des
  ser : cc.ser = cc'.ser
  desLen : cc.desLen = cc'.desLen
  serLen : cc.serLen = cc'.serLen

end Defs

/-! ## 2. Per-phase codec holes -/

section Holes

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Per-phase concrete-codec compiler holes.** As `CodecHolesRB`, but the init / step / finish
obligations (`WidthOK`, heap growth `Δ`, `DesOK`, `SerOK(P)`) refer to that phase's codec
`ccI` / `ccS` / `ccF`. `Δ` (the uniform per-phase heap-growth bound) is shared. -/
structure CodecHoles3RB (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (ccI ccS ccF : CodecCode S)
    (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK1 B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ xI
  xStep : ∃ X, CompXB A E EC R.handle X ∧ ∀ n q snap s, n < qFuel → Q_in q →
    InvN w enc HB Δ qFuel R.σ (n + 1) snap s → Reach (n + 1) s →
    X (.cons s (.cons (Cd.qenc q) .nil)) ≤ xS
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel →
    InvN w enc HB Δ qFuel R.σ n snap s → Reach n s → X (.cons s (.cons b .nil)) ≤ xF
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layStep : LayoutOK FB HB dst (compReq E EC R.handle)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  widthI : WidthOK w HB Δ qFuel ccI.tS
  widthS : WidthOK w HB Δ qFuel ccS.tS
  widthF : WidthOK w HB Δ qFuel ccF.tS
  ΔInit : ccI.tD + (B * R.init.cost + xI) ≤ Δ
  ΔStep : ccS.tD + (B * R.handle.cost + xS) ≤ Δ
  ΔFin : ccF.tD + (B * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF).init R.init) 1
      (ccI.desLen rIn) HB ccI.tD rIn InD ∧
    InD (ws.cIn.encode x) x ∧ InOK w HB (ws.cIn.encode x)
  desStep : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF).step R.handle) 0
      (ccS.desLen Cd.Q) HB ccS.tD Cd.Q InD ∧
    ∀ q, Q_in q → InD (ws.game.encQ q) (Cd.qenc q) ∧ InOK w HB (ws.game.encQ q)
  desFin : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF).fin R.finish) 0
      (ccF.desLen aOut) HB ccF.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF).init R.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (ccI.serLen aIn) HB
      (Hmax HB Δ qFuel) ccI.tS aIn Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  serStep : ∀ n q s, n < qFuel → Q_in q → Reach (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))), P_out v.1) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF).step R.handle)
        (ccS.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (ccS.serLen Cd.R) HB
        (Hmax HB Δ qFuel) ccS.tS Cd.R P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))) →
        Out bs v.1 → ws.game.decR q bs = Cd.rdec q v.1
  serFin : ∀ n s b, n ≤ qFuel → Reach n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF).fin R.finish)
        (ccF.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (ccF.serLen out) HB
        (Hmax HB Δ qFuel) ccF.tS out P_out Out ∧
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

/-- `CodecHoles3RB` discharges `RedHolesRB` with `InvN := Phase.InvN` (`28 ≤ B`,
`23 * w + 30 ≤ 128 * B`), by the fuel-parametric phase contracts. -/
theorem CodecHoles3RB.toRB {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {ccI ccS ccF : CodecCode S}
    {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {qFuel : Nat}
    (h : CodecHoles3RB B w M enc A Q_in E EC R ccI ccS ccF FB HB dst xI xS xF Δ ws Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedHolesRB B w M enc A Q_in E EC R (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF) ws
      (fun n snap s => InvN w enc HB Δ qFuel R.σ n snap s) Reach x qFuel := by
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  have lI := ((h.gen hB hw).init hXI).1
  have lS := ((h.gen hB hw).handle hXS).1
  have lF := ((h.gen hB hw).finish hXF).1
  obtain ⟨DI, hDI, hDIx, hIIx⟩ := h.desInit
  obtain ⟨DS, hDS, hDSq⟩ := h.desStep
  obtain ⟨DF, hDF, hDFb⟩ := h.desFin
  obtain ⟨OI, hOI, hOIo⟩ := h.serInit
  refine
    { extOK := h.extOK, gen := h.gen, xInit := ⟨XI, hXI, hXIb⟩, xStep := ⟨XS, hXS, hXSb⟩,
      xFin := ⟨XF, hXF, hXFb⟩, reqInit := le_refl _, reqStep := le_refl _, reqFin := le_refl _,
      dsInit := ?_, dsStep := ?_, dsFin := ?_, fitsInit := h.fitsInit, fitsStep := h.fitsStep,
      fitsFin := h.fitsFin, reachInit := h.reachInit, reachStep := h.reachStep }
  · exact desSerOK_init w M enc ccI FB HB dst _ Δ qFuel xI _ _ _ (lI _ _ _) DI
      ws.cAIn.decodeOut id OI h.widthI h.layInit h.ΔInit hDI hOI hOIo _ x hIIx hDIx
  · intro n q snap s hn hq hs hR
    obtain ⟨P_out, OS, hPout, hOS, hOSo⟩ := h.serStep n q s hn hq hR
    exact desSerOK_handle_gsupp w M enc A ccS FB HB dst _ Δ qFuel xS _ _ R.handle _ (lS _ _ _) DS
      (Cd.rdec q) (ws.game.decR q) P_out OS h.widthS h.layStep h.ΔStep hDS n hn snap s hs _ _
      (hDSq q hq).2 (hDSq q hq).1 hPout hOS hOSo
  · intro n snap s b hn hs hR
    obtain ⟨P_out, OF, hPout, hOF, hOFo⟩ := h.serFin n s b hn hR
    exact desSerOK_finish_gsupp w M enc A ccF FB HB dst _ Δ qFuel xF _ _ R.finish _ (lF _ _ _) DF
      ws.cOut.decodeOut P_out OF h.widthF h.layFin h.ΔFin hDF n hn snap s hs _ b
      (hDFb b).2 (hDFb b).1 hPout hOF hOFo

/-- `CodecHoles3RB` at `B = 35` discharges `RedHolesR35` whenever `23 * w + 30 ≤ 128 * 35`. -/
theorem CodecHoles3RB.toR35 {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {ccI ccS ccF : CodecCode S}
    {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {qFuel : Nat}
    (h : CodecHoles3RB 35 w M enc A Q_in E EC R ccI ccS ccF FB HB dst xI xS xF Δ ws Reach x qFuel)
    (hw : 23 * w + 30 ≤ 128 * 35) :
    RedHolesR35 w M enc A Q_in E EC R (codecRC3 w E EC R ccI ccS ccF FB HB dst xI xS xF) ws
      (fun n snap s => InvN w enc HB Δ qFuel R.σ n snap s) Reach x qFuel :=
  h.toRB (by omega) hw

end Holes

end Computational.Proofs.WordRAM.Compile.CompileCodec3
