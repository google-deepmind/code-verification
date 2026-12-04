/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec3  -- proof-setup: allow-public-import

/-!
# Per-phase codec fuels for the 2-stage compiled transducer (`CompileCodec2PP`)

Untrusted. The 2-stage analogue of `CompileCodec3`. `CompileCodec2.codecRC2` uses one `CodecCode`
`cc` in all six phases. `codecRC2PP` takes six codecs `ccI ccP ccC ccR ccO ccF` (init / handlePre /
chDone / resume / handlePost / finish). Each phase reads only its own codec's fuels `tD`, `tS`.

* `codecRC2PP_sameProg`: when the six codecs share `des`, `ser`, `desLen`, `serLen` with `cc`, the
  phase programs are those of `codecRC2 … cc …`. Only the fuels differ, so the code (and
  `descBits`) stays the same.
* `CodecHoles2PPNYB` / `toRYB` / `toRY35`: the codec holes with per-phase `WidthOK`, `Δ`, `DesOK`,
  `SerOK(P)` obligations. They are discharged by the fuel-parametric phase contracts unchanged.
* `codecRC2PP_phaseOverhead` and the time bounds: only the `handlePre` / `handlePost` codecs are
  multiplied by `q`. The init / chDone / resume / finish codecs are paid once.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompileSim2 (CodecHoles2NYB ReachOK2QY RedGenOK
  RedHoles2NYB compileRed235 compileRed2B compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit
  compileRed2B_tPost compileRed2B_tPre compileRed2B_tRes phaseOverhead)
open MainSecurity (BitCodec RAMMacros TwoStageWireSpec wordBits)
open ReductionDsl (GameCodec Iface Ops Sig TwoStageCostedReduction Ty)

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2PP

open OracleSpec
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq CompXB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax WidthOK LayoutOK InOK DesOK SerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (withFuels2 compilePhase_eq_of_sameProg
  RedCode2SameProg)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdPC resPC fin2PC prePC codecRC2 Inv1N
  Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)

/-! ## 1. The per-phase codec `RedCode2` -/

section Defs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **Per-phase codec phase codes** of a two-stage reduction. Like `codecRC2`, but each of the six
phases uses its own codec, and so its own fuels `tD`, `tS`. -/
@[expose] def codecRC2PP (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) : RedCode2 where
  init := initPC ccI w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePC ccP w FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) Cd.Q Cd.R ch
  cd := cdPC ccC w FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPC ccR w FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R
  post := handlePC ccO w FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
    Cd.Q Cd.R
  fin := fin2PC ccF w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

/-- **Same code.** If the six phase codecs have the same code as `cc`, then `codecRC2PP` and
`codecRC2 … cc …` generate the same six phase programs. The time caps are arbitrary. -/
theorem codecRC2PP_sameProg (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀ xI xP xC xR xO xF : Nat) :
    RedCode2SameProg (codecRC2 w E EC R cc FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀)
      (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF) := by
  obtain ⟨hdI, hsI, hlI, -⟩ := hI
  obtain ⟨hdP, hsP, hlP, hLP⟩ := hP
  obtain ⟨hdC, hsC, hlC, -⟩ := hC
  obtain ⟨hdR, hsR, hlR, -⟩ := hR
  obtain ⟨hdO, hsO, hlO, -⟩ := hO
  obtain ⟨hdF, hsF, hlF, -⟩ := hF
  refine ⟨⟨?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩,
    ⟨?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩,
    ⟨?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩⟩ <;>
    simp [codecRC2, codecRC2PP, initPC, prePC, cdPC, resPC, handlePC, fin2PC, ← hdI, ← hsI, ← hlI,
      ← hdP, ← hsP, ← hlP, ← hLP, ← hdC, ← hsC, ← hlC, ← hdR, ← hsR, ← hlR, ← hdO, ← hsO, ← hlO,
      ← hdF, ← hsF, ← hlF]

/-- **Same compiled program up to fuels.** Overwriting the fuels of the uniform-codec transducer
with those of the per-phase one gives the per-phase transducer, and the `descBits` agree. -/
theorem compileRed2B_codecRC2PP_with_fuels (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀ xI xP xC xR xO xF : Nat) :
    let P := compileRed2B B w E EC R
      (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)
    withFuels2 (compileRed2B B w E EC R (codecRC2 w E EC R cc FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀))
      ⟨P.tInit, P.tPre, P.tCD, P.tRes, P.tPost, P.tFin⟩ = P := by
  have hsame := codecRC2PP_sameProg w E EC R hI hP hC hR hO hF FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀
    xI xP xC xR xO xF
  simp only [withFuels2, compileRed2B, mkTwoStage,
    compilePhase_eq_of_sameProg w E EC hsame.init,
    compilePhase_eq_of_sameProg w E EC hsame.pre,
    compilePhase_eq_of_sameProg w E EC hsame.cd,
    compilePhase_eq_of_sameProg w E EC hsame.res,
    compilePhase_eq_of_sameProg w E EC hsame.post,
    compilePhase_eq_of_sameProg w E EC hsame.fin]

theorem compileRed2B_codecRC2PP_descBits_eq (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀ xI xP xC xR xO xF : Nat) :
    (compileRed2B B w E EC R (codecRC2 w E EC R cc FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀)).descBits =
      (compileRed2B B w E EC R
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).descBits := by
  rw [← compileRed2B_codecRC2PP_with_fuels B w E EC R hI hP hC hR hO hF FB HB dst xI₀ xP₀ xC₀
    xR₀ xO₀ xF₀ xI xP xC xR xO xF]
  rfl

end Defs

/-! ## 2. Per-phase codec holes -/

section HolesB35

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Per-phase two-stage codec holes.** As `CodecHoles2NYB`, but each phase's `WidthOK`, heap
growth `Δ`, `DesOK` and `SerOK(P)` obligations refer to that phase's codec. -/
structure CodecHoles2PPNYB (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (ccI ccP ccC ccR ccO ccF :
      CodecCode S)
    (FB HB dst xI xP xC xR xO xF Δ : Nat)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ xI
  xPre : ∃ X, CompXB A E EC R.handlePre X ∧ ∀ n t snap s, Q_in t → n < q₁ →
    Inv1N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s → Reach1 (n + 1) s →
    X (.cons s (.cons (Cd.qenc t) .nil)) ≤ xP
  xCD : ∃ X, CompXB A E EC R.chDone X ∧ ∀ n snap s b, n ≤ q₁ →
    Inv1N w enc HB Δ q₁ q₂ R.σ n snap s → Reach1 n s → X (.cons s (.cons b .nil)) ≤ xC
  xRes : ∃ X, CompXB A E EC R.resume X ∧ ∀ snap pv s y, YOK y →
    InvPN w enc HB Δ q₁ q₂ R.π R.σ snap pv s → ReachP pv s →
    X (.cons s (.cons pv (.cons y .nil))) ≤ xR
  xPost : ∃ X, CompXB A E EC R.handlePost X ∧ ∀ n t snap s, Q_in t → n < q₂ →
    Inv2N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s → Reach2 (n + 1) s →
    X (.cons s (.cons (Cd.qenc t) .nil)) ≤ xO
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b y, YOK y → n ≤ q₂ →
    Inv2N w enc HB Δ q₁ q₂ R.σ n snap s → Reach2 n s →
    X (.cons s (.cons b (.cons y .nil))) ≤ xF
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layPre : LayoutOK FB HB dst (compReq E EC R.handlePre)
  layCD : LayoutOK FB HB dst (compReq E EC R.chDone)
  layRes : LayoutOK FB HB dst (compReq E EC R.resume)
  layPost : LayoutOK FB HB dst (compReq E EC R.handlePost)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  hdst : 2 < dst
  widthI : WidthOK w HB Δ (q₁ + q₂ + 1) ccI.tS
  widthP : WidthOK w HB Δ (q₁ + q₂ + 1) ccP.tS
  widthC : WidthOK w HB Δ (q₁ + q₂ + 1) ccC.tS
  widthR : WidthOK w HB Δ (q₁ + q₂ + 1) ccR.tS
  widthO : WidthOK w HB Δ (q₁ + q₂ + 1) ccO.tS
  widthF : WidthOK w HB Δ (q₁ + q₂ + 1) ccF.tS
  ΔInit : ccI.tD + (B * R.init.cost + xI) ≤ Δ
  ΔPre : ccP.tD + (B * R.handlePre.cost + xP) + 2 ≤ Δ
  ΔCD : ccC.tD + (B * R.chDone.cost + xC) ≤ Δ
  ΔRes : ccR.tD + (B * R.resume.cost + xR) ≤ Δ
  ΔPost : ccO.tD + (B * R.handlePost.cost + xO) ≤ Δ
  ΔFin : ccF.tD + (B * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init) 1
      (ccI.desLen rIn) HB ccI.tD rIn InD ∧
    InD (ws.cIn₁.encode x) x ∧ InOK w HB (ws.cIn₁.encode x)
  desPre : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre) 0
      (ccP.desLen Cd.Q) HB ccP.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desCD : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone) 0
      (ccC.desLen aOut) HB ccC.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  desRes : ∃ InD : List Bool → rIn2.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume) 0
      (ccR.desLen rIn2) HB ccR.tD rIn2 InD ∧
    ∀ y, YOK y → InD (ws.cIn₂.encode y) y ∧ InOK w HB (ws.cIn₂.encode y)
  desPost : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post
          R.handlePost) 0
      (ccO.desLen Cd.Q) HB ccO.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desFin : ∃ InD : List Bool → (ReductionDsl.Ty.prod aOut rIn2).denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish) 0
      (ccF.desLen (.prod aOut rIn2)) HB ccF.tD (.prod aOut rIn2) InD ∧
    ∀ b y, YOK y → InD (ws.cAOut.encode b ++ ws.cIn₂.encode y) (b, y) ∧
      InOK w HB (ws.cAOut.encode b ++ ws.cIn₂.encode y)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (ccI.serLen aIn) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) ccI.tS aIn Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  /-- `gsupp`-guarded serialize obligation of `handlePre` (`SerOKP` on a `P_out` covering the
  reachable outputs; avoids `qFuel`-quadratic unguarded `SerOK`). -/
  serPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∃ (P_out : (ReductionDsl.Ty.sum Cd.R ch).denote → Prop) (Out : List Bool → (ReductionDsl.Ty.sum Cd.R ch).denote → Prop),
      (∀ r s', Sum.inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))
        → P_out (.inl r)) ∧
      (∀ c pv s', Sum.inr (c, pv, s') ∈
          gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → P_out (.inr c)) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre)
        (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2) (ccP.serLen (.sum Cd.R ch)) HB
        (Hmax HB Δ (q₁ + q₂ + 1)) ccP.tS (.sum Cd.R ch) P_out Out ∧
      (∀ bs r s', Sum.inl (r, s') ∈
          gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs (.inl r) →
        ∃ resp, bs = wordBits w 0 ++ resp ∧
          ws.game.decR t (resp ++ List.replicate (w - 1) false) = Cd.rdec t r) ∧
      (∀ bs c pv s', Sum.inr (c, pv, s') ∈
          gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs (.inr c) →
        ∃ chBits, bs = wordBits w 1 ++ chBits ∧
          ws.cCh.decodeOut (chBits ++ List.replicate (w - 1) false) = c)
  /-- `gsupp`-guarded serialize obligation of `chDone`. -/
  serCD : ∀ n s b, n ≤ q₁ → Reach1 n s →
    ∃ (P_out : ch.denote → Prop) (Out : List Bool → ch.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))), P_out v) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone)
        (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2) (ccC.serLen ch) HB
        (Hmax HB Δ (q₁ + q₂ + 1)) ccC.tS ch P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))) →
        Out bs v → ws.cCh.decodeOut bs = v
  /-- `gsupp`-guarded serialize obligation of `resume`. -/
  serRes : ∀ pv s t y, Q_in t → YOK y → ReachP pv s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), P_out v.1) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume)
        (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2) (ccR.serLen Cd.R) HB
        (Hmax HB Δ (q₁ + q₂ + 1)) ccR.tS Cd.R P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) →
        Out bs v.1 → ws.game.decR t bs = Cd.rdec t v.1
  /-- `gsupp`-guarded serialize obligation of `handlePost`. -/
  serPost : ∀ n t s, Q_in t → n < q₂ → Reach2 (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), P_out v.1) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post
            R.handlePost)
        (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2) (ccO.serLen Cd.R) HB
        (Hmax HB Δ (q₁ + q₂ + 1)) ccO.tS Cd.R P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs v.1 → ws.game.decR t bs = Cd.rdec t v.1
  /-- `gsupp`-guarded serialize obligation of `finish`. -/
  serFin : ∀ n s b y, YOK y → n ≤ q₂ → Reach2 n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))), P_out v) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish)
        (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) (ccF.serLen out) HB
        (Hmax HB Δ (q₁ + q₂ + 1)) ccF.tS out P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))) →
        Out bs v → ws.cOut.decodeOut bs = v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach1 (n + 1) s → compFitsW w enc A R.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  fitsCD : ∀ n snap s b, n ≤ q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ n snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ snap pv s y, YOK y → InvPN w enc HB Δ q₁ q₂ R.π R.σ snap pv s → ReachP pv s →
    compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach2 (n + 1) s → compFitsW w enc A R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2N w enc HB Δ q₁ q₂ R.σ n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x

end HolesB35

end Computational.Proofs.WordRAM.Compile.CompileCodec2PP
