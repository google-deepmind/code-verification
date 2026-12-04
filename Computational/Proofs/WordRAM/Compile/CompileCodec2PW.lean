/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec2PP  -- proof-setup: allow-public-import

/-!
# Word-bounded handle-pre shift fuel (`CompileCodec2PW`)

Untrusted. `CompileCodec2.prePC` charges the `shift1Code` pack loop of the handle-pre suffix at
`11 * cc.tS` (the loop is bounded by the serializer's buffer bound), so its suffix fuel is
`15 + (12 * cc.tS + 6)`. `prePCw … Kw` is the same code with suffix fuel
`15 + (cc.tS + 11 * Kw + 6)`, where `Kw` bounds the number of words the serializer produces on the
guarded values (`hK : ∀ v ws, P_out v → Out (ws.flatMap (wordBits w)) v → ws.length ≤ Kw`).

* `serShift1Halt_spec_serOKPW`, `desSerOK_glue_shift1VW`, `desSerOK_preVW`: the run lemmas of
  `CompileCodec2` reproved with the shift charged at `11 * Kw`.
* `codecRC2PW`: `CompileCodec2PP.codecRC2PP` with `prePCw` for `handlePre`. Same six phase
  programs (`codecRC2PW_sameProg`), so the same code and `descBits`.
* `CodecHoles2PWNYB` / `toRYB` / `toRY35`: the per-phase holes of `CompileCodec2PP` with the extra
  word bound `Kw ≤ ccP.tS` and the `P_out` word-count hook in `serPre`.
* Time: `phaseOverhead rc.pre = ccP.tD + (ccP.tS + 11 * Kw) + 27 + xP`, i.e. handle-pre pays
  `tS + 11 * Kw` for serialize + pack instead of `12 * tS`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV Shift1Out
  desSerOK_preV_gen preLoadCode serShift1Halt_spec_serOKP_gen shift1Code)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY RedGenOK
  compileRed235 compileRed2B compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit
  compileRed2B_tPost compileRed2B_tPre compileRed2B_tRes phaseOverhead)
open Computational.Proofs.WordRAM.Compile.Phase (SerHaltPost SerHaltPre regLen regOut
  serPostCode serPreCode)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open MainSecurity (BitCodec RAMCfg RAMMacros RAMProgram RAMSnapshot TwoStageWireSpec wordBits)
open ReductionDsl (Env GameCodec Iface Ops Sig TwoStageCostedReduction Ty)

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2PW

open OracleSpec
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK SerOK stStoreCode InvN Hmax WidthOK
  LayoutOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq CompXB)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (ramTime withFuels2
  compilePhase_eq_of_sameProg RedCode2SameProg)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdPC resPC fin2PC Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (compileRed235_time_le_budget)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (codecRC2PP)

/-! ## 1. Word-bounded shift and the `prePCw` phase -/

section Low

section Shift

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Serialize, 1-bit shift, and halt suffix (`SerOKP`-guarded).**
`serPreCode ++ ser ++ shift1Code w _ ++ serPostCode w`
halts in time `tS + 11 * Kw + 6`, where `Kw` bounds the serialized word count of every `P`-value
(`hK`). The shift loop is charged per produced word instead of `11 * tS`. -/
theorem serShift1Halt_spec_serOKPW {S : Sig} (w : Nat) (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs) (o lS HB Hmax tS : Nat)
    (t : Ty S) (P : t.denote → Prop) (Out : List Bool → t.denote → Prop)
    (hpre : BlockAt p o serPreCode)
    (hser : SerOKP (spec := spec) w M enc p (o + 2) lS HB Hmax tS t P Out)
    (hsh : BlockAt p (o + (2 + lS)) (shift1Code w (o + 2 + lS)))
    (hpost : BlockAt p (o + (2 + lS + 21)) (serPostCode w))
    (Kw : Nat) (hKw : Kw ≤ tS)
    (hK : ∀ v ws, P v → Out ((ws : List Nat).flatMap (wordBits w)) v → ws.length ≤ Kw) :
    ∃ (tSH hw' : Nat) (g : RAMCfg numRegs → RAMCfg numRegs),
      tSH + hw' ≤ tS + 11 * Kw + 6 ∧
      BlockSpec (spec := spec) w M p o (2 + lS + 21 + 3)
        (fun c => ∃ v, P v ∧ SerHaltPre w enc HB Hmax tS t v c)
        (fun c c' => ∀ v, P v → SerHaltPre w enc HB Hmax tS t v c →
          SerHaltPost w hw' (Shift1Out w Out) v c c') tSH
        (fun c => pure (some (g c))) :=
  serShift1Halt_spec_serOKP_gen w hw M enc p o lS HB Hmax tS (tS + 11 * Kw + 6) t P Out
    (fun _ => Kw) hpre hser hsh hpost (fun _ _ h => by omega) (fun _ _ => hKw) (fun _ v ws hv _ hO => hK v ws hv hO)

end Shift

section Codes

variable {S : Sig}

/-- **Word-bounded handle-pre phase code.** The same code as `prePC`; the suffix fuel charges the
`shift1Code` pack loop at `11 * Kw` (`Kw` = bound on the serialized word count) instead of
`11 * cc.tS`. -/
@[expose] def prePCw (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Qt Rt Ct : Ty S) (Kw : Nat) :
    PhaseCode where
  pre := cc.des Qt 0 ++ stStoreCode FB
  suf := preLoadCode dst ++ (serPreCode ++
    ((cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2) ++
      shift1Code w (cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct))) ++
     serPostCode w))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 15 + (cc.tS + 11 * Kw + 6)
  xMax := xMax

end Codes

section Phases

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- `desSerOK_preVW` with an arbitrary challenge-output relation `RelC` in place of
`decCh · = c` (used by the form-1 route to record decode success). -/
theorem desSerOK_preVWR (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB Kw : Nat) {σ π Qt Rt Ct : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Qt.denote → Prop) {β : Type} (rd : Rt.denote → β) (decR : List Bool → β)
    (RelC : List Bool → Ct.denote → Prop) (Out : List Bool → (ReductionDsl.Ty.sum Rt Ct).denote → Prop)
    (Pser : (ReductionDsl.Ty.sum Rt Ct).denote → Prop)
    (G : (ReductionDsl.Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → Prop)
    (hPGL : ∀ r s', G (.inl (r, s')) → Pser (.inl r))
    (hPGR : ∀ c pv s', G (.inr (c, pv, s')) → Pser (.inr c))
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB + 2 ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (prePCw cc w FB dst room xMax lB Qt Rt Ct Kw) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    (hser : SerOKP (spec := wireSpec I) w M enc
      (phaseProg (prePCw cc w FB dst room xMax lB Qt Rt Ct Kw) body)
      (cc.desLen Qt + 5 + lB + 15 + 2) (cc.serLen (.sum Rt Ct)) HB (Hmax HB Δ Q) cc.tS (.sum Rt Ct)
      Pser Out)
    (hKw : Kw ≤ cc.tS)
    (hK : ∀ v ws, Pser v → Out ((ws : List Nat).flatMap (wordBits w)) v → ws.length ≤ Kw)
    (hOutL : ∀ bs r s', G (.inl (r, s')) → Out bs (.inl r) →
      ∃ resp, bs = wordBits w 0 ++ resp ∧ decR (resp ++ List.replicate (w - 1) false) = rd r)
    (hOutR : ∀ bs c pv s', G (.inr (c, pv, s')) → Out bs (.inr c) →
      ∃ chBits, bs = wordBits w 1 ++ chBits ∧ RelC (chBits ++ List.replicate (w - 1) false) c)
    (k k₁ k₂ : Nat) (hk₁ : k₁ < k) (hk₂ : k₂ < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q) :
    DesSerOKV I w M enc (prePCw cc w FB dst room xMax lB Qt Rt Ct Kw)
      (phaseProg (prePCw cc w FB dst room xMax lB Qt Rt Ct Kw) body) lB tB snap bs
      (.sum (.prod Rt σ) (.prod Ct (.prod π σ)))
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : (Rt.denote × σ.denote) ⊕ (Ct.denote × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧ decR resp = rd v ∧ InvN w enc HB Δ Q σ k₁ p.2 s'
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ RelC chBits c ∧
              InvN w enc HB Δ Q (.prod π σ) k₂ p.2 (pv, s')) G :=
  desSerOK_preV_gen w M enc cc FB HB dst room Δ Q lB tB (cc.tS + 11 * Kw + 6)
    (prePCw cc w FB dst room xMax lB Qt Rt Ct Kw) body (fun _ => Kw) hlB rfl rfl rfl rfl rfl rfl rfl
    le_rfl le_rfl InD rd decR RelC Out Pser G hPGL hPGR hW hL hΔ hDes hser
    (fun _ _ h => by omega) (fun _ _ => hKw) (fun _ v ws hv _ hO => hK v ws hv hO) hOutL hOutR k k₁ k₂ hk₁ hk₂ hkQ
    snap s hinv bs q hin hq

end Phases

end Low

/-! ## High-level: `codecRC2PW` -/

section High

/-! ## 2. The word-bounded per-phase codec `RedCode2` -/

section Defs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **Word-bounded per-phase codec phase codes.** `codecRC2PP` with `prePCw … Kw` for
`handlePre`: the pack loop is charged at `11 * Kw` instead of `11 * ccP.tS`. -/
@[expose] def codecRC2PW (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) : RedCode2 where
  init := initPC ccI w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePCw ccP w FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) Cd.Q Cd.R ch
    Kw
  cd := cdPC ccC w FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPC ccR w FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R
  post := handlePC ccO w FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
    Cd.Q Cd.R
  fin := fin2PC ccF w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

/-- **Same code.** `codecRC2PW` and `codecRC2PP` generate the same six phase programs. -/
theorem codecRC2PW_sameProg (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    RedCode2SameProg (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **Same compiled program up to fuels.** Overwriting the fuels of the `codecRC2PP` transducer
with those of the `codecRC2PW` one gives the `codecRC2PW` transducer. -/
theorem compileRed2B_codecRC2PW_with_fuels (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    let P := compileRed2B B w E EC R
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)
    withFuels2 (compileRed2B B w E EC R
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF))
      ⟨P.tInit, P.tPre, P.tCD, P.tRes, P.tPost, P.tFin⟩ = P := by
  have hsame := codecRC2PW_sameProg w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw
  simp only [withFuels2, compileRed2B, mkTwoStage,
    compilePhase_eq_of_sameProg w E EC hsame.init,
    compilePhase_eq_of_sameProg w E EC hsame.pre,
    compilePhase_eq_of_sameProg w E EC hsame.cd,
    compilePhase_eq_of_sameProg w E EC hsame.res,
    compilePhase_eq_of_sameProg w E EC hsame.post,
    compilePhase_eq_of_sameProg w E EC hsame.fin]

theorem compileRed2B_codecRC2PW_descBits_eq (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    (compileRed2B B w E EC R
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).descBits =
      (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).descBits := by
  rw [← compileRed2B_codecRC2PW_with_fuels B w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC
    xR xO xF Kw]
  rfl

end Defs

/-! ## 3. Word-bounded per-phase codec holes -/

section HolesB35

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Word-bounded per-phase two-stage codec holes.** As `CodecHoles2PPNYB` for `codecRC2PW`,
plus `hKw : Kw ≤ ccP.tS` and, in `serPre`, the `P_out` hook bounding the serialized word count of
every guarded value by `Kw`. -/
structure CodecHoles2PWNYB (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (ccI ccP ccC ccR ccO ccF :
      CodecCode S)
    (FB HB dst xI xP xC xR xO xF Δ Kw : Nat)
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
  hKw : Kw ≤ ccP.tS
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
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).init R.init) 1
      (ccI.desLen rIn) HB ccI.tD rIn InD ∧
    InD (ws.cIn₁.encode x) x ∧ InOK w HB (ws.cIn₁.encode x)
  desPre : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).pre R.handlePre) 0
      (ccP.desLen Cd.Q) HB ccP.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desCD : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).cd R.chDone) 0
      (ccC.desLen aOut) HB ccC.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  desRes : ∃ InD : List Bool → rIn2.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).res R.resume) 0
      (ccR.desLen rIn2) HB ccR.tD rIn2 InD ∧
    ∀ y, YOK y → InD (ws.cIn₂.encode y) y ∧ InOK w HB (ws.cIn₂.encode y)
  desPost : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).post
          R.handlePost) 0
      (ccO.desLen Cd.Q) HB ccO.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desFin : ∃ InD : List Bool → (ReductionDsl.Ty.prod aOut rIn2).denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).fin R.finish) 0
      (ccF.desLen (.prod aOut rIn2)) HB ccF.tD (.prod aOut rIn2) InD ∧
    ∀ b y, YOK y → InD (ws.cAOut.encode b ++ ws.cIn₂.encode y) (b, y) ∧
      InOK w HB (ws.cAOut.encode b ++ ws.cIn₂.encode y)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).init R.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (ccI.serLen aIn) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) ccI.tS aIn Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  /-- `gsupp`-guarded serialize obligation of `handlePre` (`SerOKP` on a `P_out` covering the
  reachable outputs), with the word-count hook: every `P_out` value serializes to at most `Kw`
  words. -/
  serPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∃ (P_out : (ReductionDsl.Ty.sum Cd.R ch).denote → Prop) (Out : List Bool → (ReductionDsl.Ty.sum Cd.R ch).denote → Prop),
      (∀ r s', Sum.inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))
        → P_out (.inl r)) ∧
      (∀ c pv s', Sum.inr (c, pv, s') ∈
          gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → P_out (.inr c)) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).pre R.handlePre)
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
          ws.cCh.decodeOut (chBits ++ List.replicate (w - 1) false) = c) ∧
      (∀ v (us : List Nat), P_out v → Out (us.flatMap (wordBits w)) v → us.length ≤ Kw)
  /-- `gsupp`-guarded serialize obligation of `chDone`. -/
  serCD : ∀ n s b, n ≤ q₁ → Reach1 n s →
    ∃ (P_out : ch.denote → Prop) (Out : List Bool → ch.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))), P_out v) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).cd R.chDone)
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
          (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).res R.resume)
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
          (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).post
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
          (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).fin R.finish)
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

/-! ## 4. Time -/

section Time

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- Closed-form per-phase fuels at multiplier `B`. -/
theorem compileRed2B_codecRC2PW_fuels (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    let P := compileRed2B B w E EC R
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)
    P.tInit = ccI.tD + (B * R.init.cost + xI) + ccI.tS + 19 ∧
    P.tPre = ccP.tD + (B * R.handlePre.cost + xP) + (ccP.tS + 11 * Kw) + 27 ∧
    P.tCD = ccC.tD + (B * R.chDone.cost + xC) + ccC.tS + 15 ∧
    P.tRes = ccR.tD + (B * R.resume.cost + xR) + ccR.tS + 24 ∧
    P.tPost = ccO.tD + (B * R.handlePost.cost + xO) + ccO.tS + 18 ∧
    P.tFin = ccF.tD + (B * R.finish.cost + xF) + ccF.tS + 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [compileRed2B_tInit, compileRed2B_tPre, compileRed2B_tCD, compileRed2B_tRes,
      compileRed2B_tPost, compileRed2B_tFin, codecRC2PW, initPC, prePCw, cdPC, resPC, handlePC,
      fin2PC] <;> omega

/-- Exact `phaseOverhead` values of `codecRC2PW`. -/
theorem codecRC2PW_phaseOverhead (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    let rc := codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw
    phaseOverhead rc.init = ccI.tD + ccI.tS + 19 + xI ∧
    phaseOverhead rc.pre = ccP.tD + (ccP.tS + 11 * Kw) + 27 + xP ∧
    phaseOverhead rc.cd = ccC.tD + ccC.tS + 15 + xC ∧
    phaseOverhead rc.res = ccR.tD + ccR.tS + 24 + xR ∧
    phaseOverhead rc.post = ccO.tD + ccO.tS + 18 + xO ∧
    phaseOverhead rc.fin = ccF.tD + ccF.tS + 20 + xF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [codecRC2PW, phaseOverhead, initPC, prePCw, cdPC, resPC, handlePC, fin2PC] <;> omega

/-- **Per-phase `hover` discharge.** If the once-paid codecs (init, chDone, resume, finish) are
bounded by `cE * (q + 1) * (n + 1) + cE0` and the per-query codecs (handlePre with its `11 * Kw`
shift, handlePost) by `cS * (n + 1) + cS0`, then the `max`-combined phase overhead is at most
`costBudget + (cE + cS + cE0 + cS0 + 63) * (q + 1) * (n + 1)`. Only the per-query codecs are
multiplied by `q`. -/
theorem codecRC2PW_phaseOverhead_le_budget (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat)
    {costBudget q n cE cE0 cS cS0 : Nat}
    (hE : (ccI.tD + ccI.tS) + (ccC.tD + ccC.tS) + (ccR.tD + ccR.tS) + (ccF.tD + ccF.tS) ≤
      cE * (q + 1) * (n + 1) + cE0)
    (hS : (ccP.tD + (ccP.tS + 11 * Kw)) + (ccO.tD + ccO.tS) ≤ cS * (n + 1) + cS0)
    (hx : xI + q * max xP xO + max xC xR + xF ≤ costBudget) :
    let rc := codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw
    phaseOverhead rc.init + q * max (phaseOverhead rc.pre) (phaseOverhead rc.post) +
        max (phaseOverhead rc.cd) (phaseOverhead rc.res) + phaseOverhead rc.fin ≤
      1 * costBudget + (cE + cS + cE0 + cS0 + 63) * (q + 1) * (n + 1) + 0 := by
  obtain ⟨hI, hP, hC, hR, hO, hF⟩ :=
    codecRC2PW_phaseOverhead w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw
  dsimp only at hI hP hC hR hO hF ⊢
  rw [hI, hP, hC, hR, hO, hF]
  have hqS : q * max (ccP.tD + (ccP.tS + 11 * Kw) + 27 + xP) (ccO.tD + ccO.tS + 18 + xO) ≤
      q * (cS * (n + 1) + cS0 + 27 + max xP xO) :=
    Nat.mul_le_mul_left q (by omega)
  have hmM : max (ccC.tD + ccC.tS + 15 + xC) (ccR.tD + ccR.tS + 24 + xR) ≤
      (ccC.tD + ccC.tS) + (ccR.tD + ccR.tS) + 24 + max xC xR := by omega
  nlinarith [Nat.zero_le (cS * n), Nat.zero_le (cE0 * q), Nat.zero_le ((cE0 + cS0) * (q + 1) * n),
    Nat.zero_le (q * n)]

/-- **Per-phase two-stage time bound** (`B = 35`). Under the hypotheses of
`codecRC2PW_phaseOverhead_le_budget` and `R.totalCost q ≤ costBudget`, the `max`-combined total
fuel is at most `36 * costBudget + (cE + cS + cE0 + cS0 + 63) * (q + 1) * (n + 1)`, and at most
`ramTime costBudget q n` when `cE + cS + cE0 + cS0 + 63 ≤ 1024`. -/
theorem compileRed235_codecRC2PW_time_le (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat)
    {costBudget q n cE cE0 cS cS0 : Nat}
    (hE : (ccI.tD + ccI.tS) + (ccC.tD + ccC.tS) + (ccR.tD + ccR.tS) + (ccF.tD + ccF.tS) ≤
      cE * (q + 1) * (n + 1) + cE0)
    (hS : (ccP.tD + (ccP.tS + 11 * Kw)) + (ccO.tD + ccO.tS) ≤ cS * (n + 1) + cS0)
    (hx : xI + q * max xP xO + max xC xR + xF ≤ costBudget)
    (hcost : R.totalCost q ≤ costBudget) :
    let P := compileRed235 w E EC R
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)
    P.tInit + q * max P.tPre P.tPost + max P.tCD P.tRes + P.tFin ≤
        36 * costBudget + (cE + cS + cE0 + cS0 + 63) * (q + 1) * (n + 1) ∧
      (cE + cS + cE0 + cS0 + 63 ≤ 1024 →
        P.tInit + q * max P.tPre P.tPost + max P.tCD P.tRes + P.tFin ≤
          ramTime costBudget q n) := by
  have h := compileRed235_time_le_budget w E EC R _
    (codecRC2PW_phaseOverhead_le_budget w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO
      xF Kw hE hS hx) hcost
  dsimp only at h ⊢
  refine ⟨by simpa only [Nat.add_zero] using h, fun hc => ?_⟩
  unfold ramTime; nlinarith [Nat.zero_le ((q + 1) * (n + 1))]

end Time

end High

end Computational.Proofs.WordRAM.Compile.CompileCodec2PW
