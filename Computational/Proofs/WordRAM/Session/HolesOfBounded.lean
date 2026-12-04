/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AtomicT1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordCodecIface  -- proof-setup: allow-public-import

/-!
# Generic per-reduction compiler holes and halting from bounds (`HolesOfBounded`)

Untrusted. A `Sig` / `Ops` / `ExtCode` / `CodecCode`-generic port of the Form-1
`PqResid1W.toPqResidD` route. Nothing here fixes the base code `E`, the control-hole code `EC`,
the macro set `M` (`RAMMacros.none` under option C) or the codec code `cc`. The per-instance work
is split in three:

* `CodecKit w M enc I cc`: abstract deserializer / serializer contracts of `cc` (at any program
  position where the code block sits, `BlockAt`), with input relation `InD t`, serializer guard
  `SerG t` and output relation `Out t`, uniform over all types `t`.
* `WireKit K ws HB Q_in`: the compatibility of the kit with the trusted wire codecs of `ws`
  (inputs related by `InD`, `Out` decodes back with `decode = some`).
* `BoundedResid`: the per-reduction residual (layout, compiled lengths, width, `Δ`, the input
  guard, serializer guards on reachable outputs and `compFitsW`), with the reachability
  predicate fixed to the size-based `MacroReach.FitsReach R B qFuel`.

From those:

* `BoundedResid.toResidD` builds `AtomicT1.ResidD` (all codec, layout and reach fields; the reach
  fields from `OpsSizeHonest` / `SampSizeHonest`, answers fitting `B`, queries fitting `B` and the
  input fitting `B`);
* `BoundedResid.toHoles35` / `BoundedResid.toRB` build `CodecHolesR35` / `RedHolesRB 35` (the
  inputs of SC2's `LiftCompile` and of `compileRedB_eval_eqR_*`);
* `halts_ramTime` gives G4 restricted chain halting within `ramTime c q n + n + 2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.HolesOfBounded

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram TransducerWireSpec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction OpsSizeHonest
  SampSizeHonest)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (SerOK Hmax InvN WidthOK LayoutOK InOK DesOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq compLen compileComp)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP CodecHolesR35 RedHolesRB RedGenOK1)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.MacroReach (FitsReach reachInit_fits reachStep_fits)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (blockAt_init_des blockAt_step_des
  blockAt_fin_des blockAt_init_ser blockAt_step_ser blockAt_fin_ser)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD HioB ResidD)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (ChainHaltsWithinWhere)
open OracleSpec OracleComp

/-! ## 1. The codec kit -/

section Kit

variable {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Abstract codec kit** for a codec code `cc`: at every position `o` of every program `p` where
the deserializer (resp. serializer) block of type `t` sits, it decodes inputs related by `InD t`
(resp. serializes every value satisfying `SerG t` into bits related by `Out t`). -/
structure CodecKit (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) where
  /-- Deserializer input relation. -/
  InD : (t : Ty S) → List Bool → t.denote → Prop
  /-- Deserializer contract. -/
  des : ∀ (t : Ty S) (p : RAMProgram numRegs) (o HB : Nat), BlockAt p o (cc.des t o) →
    DesOK (spec := wireSpec I) w M enc p o (cc.desLen t) HB cc.tD t (InD t)
  /-- Serializer guard. -/
  SerG : (t : Ty S) → t.denote → Prop
  /-- Serializer output relation. -/
  Out : (t : Ty S) → List Bool → t.denote → Prop
  /-- Serializer contract. -/
  ser : ∀ (t : Ty S) (p : RAMProgram numRegs) (o HB Hm : Nat), BlockAt p o (cc.ser t o) →
    SerOKP (spec := wireSpec I) w M enc p o (cc.serLen t) HB Hm cc.tS t (SerG t) (Out t)

end Kit

/-- `SerOK` from `SerOKP` under a guard that holds everywhere (generic). -/
theorem serOK_of_serOKP {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len HB Hm tS : Nat}
    {t : Ty S} {P : t.denote → Prop} {Out : List Bool → t.denote → Prop} (hP : ∀ v, P v)
    (h : SerOKP (spec := spec) w M enc p o len HB Hm tS t P Out) :
    SerOK (spec := spec) w M enc p o len HB Hm tS t Out :=
  let ⟨a, c, h1, h2⟩ := h
  ⟨a, c, h1, fun v => h2 v (hP v)⟩

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

section Resid

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-! ## 2. Wire compatibility -/

/-- **Wire compatibility** of a codec kit with the trusted wire codecs of `ws`: guarded queries and
every adversary output are deserializer inputs (`InD`, `InOK`); every adversary input passes the
serializer guard; serializer outputs decode back (and the trusted `decode` succeeds). -/
structure WireKit {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {cc : CodecCode S} (K : CodecKit I w M enc cc)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Cd : GameCodec S G) (HB : Nat) (Q_in : G.Domain → Prop) : Prop where
  q : ∀ t, Q_in t → K.InD Cd.Q (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  aOut : ∀ b, K.InD aOut (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  aInG : ∀ v, K.SerG aIn v
  decAIn : ∀ bs r, K.Out aIn bs r → ws.cAIn.decodeOut bs = r ∧ (ws.cAIn.decode bs).isSome = true
  decR : ∀ t bs v, K.Out Cd.R bs v → ws.game.decR t bs = Cd.rdec t v
  decOut : ∀ bs v, K.Out out bs v → ws.cOut.decodeOut bs = v ∧ (ws.cOut.decode bs).isSome = true

/-! ## 3. The bounded residual -/

/-- **Per-reduction residual** at reach predicate `FitsReach R B qFuel`: layout, compiled lengths,
width, `Δ`, the input guard on `x`, the serializer guards on reachable handle answers and finish
outputs, and `compFitsW` at every reachable phase environment. -/
structure BoundedResid {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {cc : CodecCode S} (K : CodecKit I w M enc cc) (A : AnsPred I) (Q_in : G.Domain → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (FB HB dst xI xS xF Δ B : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (x : rIn.denote) (qFuel : Nat) : Prop where
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layStep : LayoutOK FB HB dst (compReq E EC R.handle)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  lenInit : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length =
    compLen E EC R.init
  lenStep : (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)).length =
    compLen E EC R.handle
  lenFin : (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)).length =
    compLen E EC R.finish
  width : WidthOK w HB Δ qFuel cc.tS
  ΔInit : cc.tD + (35 * R.init.cost + xI) ≤ Δ
  ΔStep : cc.tD + (35 * R.handle.cost + xS) ≤ Δ
  ΔFin : cc.tD + (35 * R.finish.cost + xF) ≤ Δ
  inX : K.InD rIn (ws.cIn.encode x) x ∧ InOK w HB (ws.cIn.encode x)
  respG : ∀ n q s, n < qFuel → Q_in q → FitsReach R B qFuel (n + 1) s →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))), K.SerG Cd.R v.1
  outG : ∀ n s b, n ≤ qFuel → FitsReach R B qFuel n s →
    ∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), K.SerG out v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    FitsReach R B qFuel (n + 1) s → compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s →
    FitsReach R B qFuel n s → compFitsW w enc A R.finish (.cons s (.cons b .nil))

/-- **Size side** of the reach fields: operators and samplers size-honest, guarded answers,
guarded queries and the input fit `B`. -/
structure SizeSide (A : AnsPred I) (Q_in : G.Domain → Prop) (B : Nat) (x : rIn.denote) : Prop where
  ops : OpsSizeHonest O
  smp : SampSizeHonest I.smp
  ans : ∀ g x y, A g x y → (I.cod g).Fits B y
  qry : ∀ t, Q_in t → Cd.Q.Fits B (Cd.qenc t)
  inp : rIn.Fits B x

/-- **`ResidD` from the bounded residual**, the kit, the wire compatibility and the size side. -/
theorem BoundedResid.toResidD {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {cc : CodecCode S} {K : CodecKit I w M enc cc} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I} {R : CostedReduction O I G Cd rIn aIn aOut out}
    {FB HB dst xI xS xF Δ B : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {x : rIn.denote} {qFuel : Nat}
    (r : BoundedResid K A Q_in E EC R FB HB dst xI xS xF Δ B ws x qFuel)
    (Wk : WireKit K ws Cd HB Q_in) (hz : SizeSide (O := O) (Cd := Cd) A Q_in B x) :
    ResidD w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws (FitsReach R B qFuel) x qFuel where
  layInit := r.layInit
  layStep := r.layStep
  layFin := r.layFin
  width := r.width
  ΔInit := r.ΔInit
  ΔStep := r.ΔStep
  ΔFin := r.ΔFin
  desInit := ⟨K.InD rIn, K.des rIn _ 1 HB (blockAt_init_des w E EC R cc FB HB dst xI xS xF),
    r.inX.1, r.inX.2⟩
  desStep := ⟨K.InD Cd.Q, K.des Cd.Q _ 0 HB (blockAt_step_des w E EC R cc FB HB dst xI xS xF),
    fun q hq => Wk.q q hq⟩
  desFin := ⟨K.InD aOut, K.des aOut _ 0 HB (blockAt_fin_des w E EC R cc FB HB dst xI xS xF),
    fun b => Wk.aOut b⟩
  serInit := ⟨K.Out aIn, serOK_of_serOKP Wk.aInG
      (K.ser aIn _ _ HB _ (blockAt_init_ser w E EC R cc FB HB dst xI xS xF r.lenInit)),
    fun bs v h => (Wk.decAIn bs v h).1⟩
  serStep := fun n q s hn hq hR => ⟨K.SerG Cd.R, K.Out Cd.R, r.respG n q s hn hq hR,
    K.ser Cd.R _ _ HB _ (blockAt_step_ser w E EC R cc FB HB dst xI xS xF r.lenStep),
    fun bs v _ h => Wk.decR q bs v.1 h⟩
  serFin := fun n s b hn hR => ⟨K.SerG out, K.Out out, r.outG n s b hn hR,
    K.ser out _ _ HB _ (blockAt_fin_ser w E EC R cc FB HB dst xI xS xF r.lenFin),
    fun bs v _ h => (Wk.decOut bs v h).1⟩
  fitsInit := r.fitsInit
  fitsStep := r.fitsStep
  fitsFin := r.fitsFin
  reachInit := reachInit_fits hz.ops hz.smp A B hz.ans R qFuel x hz.inp
  reachStep := reachStep_fits hz.ops hz.smp A B hz.ans R qFuel Q_in hz.qry

/-- **`CodecHolesR35` from bounds** (`ResidD.toHoles` after `toResidD`). -/
theorem BoundedResid.toHoles35 {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {cc : CodecCode S} {K : CodecKit I w M enc cc}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {FB HB dst xI xS xF Δ B : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {x : rIn.denote} {qFuel : Nat}
    (r : BoundedResid K A Q_in E EC R FB HB dst xI xS xF Δ B ws x qFuel)
    (Wk : WireKit K ws Cd HB Q_in) (hz : SizeSide (O := O) (Cd := Cd) A Q_in B x)
    (DK : DynKit w M enc A E EC) (hgen : RedGenOK1 35 w M enc A E EC R)
    (hD : HioD DK R Q_in (FitsReach R B qFuel) x qFuel xI xS xF) :
    CodecHolesR35 w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws (FitsReach R B qFuel) x
      qFuel :=
  ResidD.toHoles DK hgen hD (r.toResidD Wk hz)

/-- **`RedHolesRB 35` from bounds**, at the codec phase code `codecRC` and
`InvN := Phase.InvN` (the shape consumed by `LiftCompile` / `compileRedB_*`). -/
theorem BoundedResid.toRB {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {cc : CodecCode S} {K : CodecKit I w M enc cc}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {FB HB dst xI xS xF Δ B : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {x : rIn.denote} {qFuel : Nat}
    (r : BoundedResid K A Q_in E EC R FB HB dst xI xS xF Δ B ws x qFuel)
    (Wk : WireKit K ws Cd HB Q_in) (hz : SizeSide (O := O) (Cd := Cd) A Q_in B x)
    (DK : DynKit w M enc A E EC) (hgen : RedGenOK1 35 w M enc A E EC R)
    (hD : HioD DK R Q_in (FitsReach R B qFuel) x qFuel xI xS xF) (hw : 23 * w + 30 ≤ 128 * 35) :
    RedHolesRB 35 w M enc A Q_in E EC R (codecRC w E EC R cc FB HB dst xI xS xF) ws
      (fun n snap s => InvN w enc HB Δ qFuel R.σ n snap s) (FitsReach R B qFuel) x qFuel :=
  (r.toHoles35 Wk hz DK hgen hD).toRB (by omega) hw

/-! ## 4. Halting -/

end Resid

end Computational.Proofs.WordRAM.Session.HolesOfBounded
